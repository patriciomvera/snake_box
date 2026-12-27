import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31335 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 7231970454783723536440) (lf 57349)) (node (lf 31338833174537) (lf 1144014370574942262) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412161093) (lf 1008906380411404342) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 96766553096206) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454789) (lf 3539325) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055082509) (lf 918817895189413912) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 14161526796) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 127554758180906) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013707411) (lf 11543085091) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 113260972589096) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008921229322190992) (lf 6493893499862860808200) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023607) (lf 8781397866791225835556) (lf 2023607) (lf 2023607))) (node (node (lf 12550627467) (lf 1144021520219095098) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 1008922871206674478) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 680011) (lf 12616957964) (lf 680011) (lf 680011)) (node (lf 3260675) (lf 7674728331454972461094) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3359055) (lf 1071961177536184380) (lf 1597579)) (node (lf 92919941079177) (lf 6862900447727854010392) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 7527172407557188288576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 7231916388498450808846) (lf 16443580645) (lf 16443580645))) (node (node (lf 1812045835) (lf 1179715) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511141) (lf 837756396002197534) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 1004393987374891044) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 114361155321906) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 548910) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 1008898683830009896) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406084) (lf 8560027915313891016712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 15638143161) (lf 8707655926492527198244) (lf 15638143161) (lf 15638143161))) (node (node (lf 999886538786652302) (lf 1008922877850550356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559213) (lf 109963645616186) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 1044925280483049484) (lf 1663131) (lf 1663131)) (node (lf 3424531) (lf 855785095679115306) (lf 3424531) (lf 3424531)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 140753327603820) (lf 11074084997)) (node (lf 8560118009301034123428) (lf 10200924184) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877828) (lf 1144019866925105216) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 129752305074196) (lf 15638257831) (lf 15638257831))) (node (node (lf 1207006484530044932) (lf 878307490654584856) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 25841409253391) (lf 819742001921966110) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967751) (lf 950362887279837232) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449747505) (lf 130854501072956) (lf 7449747505) (lf 7449747505))) (node (node (lf 31337759285257) (lf 13087752250) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 7600959372857044434988) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827033) (lf 7674638242969750470664) (lf 1827033) (lf 1827033)) (node (lf 16846250171) (lf 7674728330355460833316) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274378863047984037892) (lf 10604380190) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1144019871287656606) (lf 116561655005256) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 794719) (lf 1044928579017981964) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 7674647272159237783600) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 1153052362329145452) (lf 11208417415)) (node (lf 1053944578930204834) (lf 819738703387082776) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107668971721) (lf 1144027563506499662) (lf 128107668971721) (lf 128107668971721)) (node (lf 1049465172316979368) (lf 101166210285606) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 927828394321764490) (lf 89620801880094) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362477609) (lf 954849990743326750) (lf 4362477609) (lf 4362477609)) (node (lf 53331750395977) (lf 17181597886) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 134154378182736) (lf 2007157) (lf 2007157))) (node (node (lf 7969822186296669536392) (lf 15033983072) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1531963) (lf 17046683694) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 8560226073697495678984) (lf 6510288969) (lf 6510288969)) (node (lf 141304358887615) (lf 8560081975002093977638) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 100616656707719) (lf 102264245534766) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115557171377) (lf 15033401440) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564942040) (lf 1062952873400696844) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309875) (lf 8707746005082144538672) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 140750240546872) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 1144016569598197818) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115941660810297348) (lf 7600923351756606799930) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 114358739402766) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001391241) (lf 3441023) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926672416781) (lf 1008889887736987672) (lf 59926672416781) (lf 59926672416781)) (node (lf 42336231399437) (lf 14161362986) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 17181261866) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 878301994438541356) (lf 1220629) (lf 1220629)) (node (lf 1089973376418857106) (lf 139649252048936) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1745107) (lf 101164197019656) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 6936741473815424745508) (lf 16577781943) (lf 16577781943))) (node (node (lf 14765211796) (lf 1008913531800387648) (lf 14765211796) (lf 14765211796)) (node (lf 9224218816401005428890) (lf 1144037459110920238) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 614427) (lf 15570108428) (lf 614427) (lf 614427)) (node (lf 3178761) (lf 8707908129171172032550) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3490127) (lf 1153029269363392572) (lf 1089541)) (node (lf 101716168335497) (lf 711652312329994264) (lf 101716168335497) (lf 101716168335497)) (node (lf 6912860231) (lf 7600977398250670227520) (lf 6912860231) (lf 6912860231)) (node (lf 15906676933) (lf 855785093800067086) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403045515) (lf 107214867136570) (lf 10403045515) (lf 10403045515)) (node (lf 846773498580123812) (lf 105563719991326) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1062963875027697860) (lf 1044957720103157796) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203773452495) (lf 103366441533496) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3691241495) (lf 107214866432046) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 102266124582956) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 6494001586253917896712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1108019664322756792) (lf 7674674287159932289060) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 8191210140077751713934) (lf 1144037463741677664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117051) (lf 123157785346106) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321749) (lf 792724797103849484) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 8707709972986590625834) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 1153049061109858372) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 100065759117336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455614661) (lf 8265069196502723313736) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 93469494558756) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789794823) (lf 1144021517937393688) (lf 43432789794823) (lf 43432789794823)) (node (lf 11142049619144025096206) (lf 7379562407478526738462) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 8781650092566125297862) (lf 1062965522348212272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7047094321) (lf 13960200272) (lf 7047094321) (lf 7047094321))) (node (node (lf 84628054252196339615170568) (lf 13423370312) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1405154423445192728) (lf 9371864818334892130348) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1728711) (lf 7674674271766769500168) (lf 1728711) (lf 1728711)) (node (lf 14020088513050675347548) (lf 8707800041680603316260) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125905692598437) (lf 11275468840) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187618913452080) (lf 113263388508236) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843423) (lf 828759092217905164) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 8560118009296671146032) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926082057) (lf 3178869) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 7379562404179991855128) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 1004392885984198664) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 114360350015526) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697059465) (lf 11275624488) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751766673) (lf 11274666024) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858317001) (lf 140751650029648) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662549) (lf 17181769832) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080595987) (lf 17047249022) (lf 2080595987) (lf 2080595987)) (node (lf 11585104750433446215706) (lf 1008908577555300398) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 14564368585) (lf 8781713103371979554824) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099197104318) (lf 6936804525309719674918) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1035927981128999074) (lf 12483428410) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 869299194305118384) (lf 7822257256844736544822) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942115) (lf 129755123646476) (lf 942115) (lf 942115)) (node (lf 3522871) (lf 8781587024572645507120) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 8560226100085774745656) (lf 1335429)) (node (lf 57727112224777) (lf 1008918476381487180) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 900822188377571386) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 855774098683625486) (lf 7047258149) (lf 7047258149))) (node (node (lf 6198790635083801870468) (lf 13086605347) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59927477723149) (lf 7084306415907579953182) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132458639373) (lf 14966784056) (lf 51132458639373) (lf 51132458639373)) (node (lf 1067481769849749676) (lf 12752126000) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268876947) (lf 927836092177694764) (lf 10268876947) (lf 10268876947)) (node (lf 11437233557518980268054) (lf 7600923341861002149928) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1744981) (lf 129751499767816) (lf 1744981) (lf 1744981)) (node (lf 17249001657) (lf 8707628904894762926116) (lf 17249001657) (lf 17249001657))) (node (node (lf 14765490324) (lf 954873085252239432) (lf 14765490324) (lf 14765490324)) (node (lf 68723839311931) (lf 109963377180726) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810643) (lf 747687700647411724) (lf 1810643) (lf 1810643)) (node (lf 3326217) (lf 1153051258119880742) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 1153049060572987452) (lf 4630585349)) (node (lf 128104984289445) (lf 7084306412609045069848) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893165191) (lf 7822347334334842257472) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 8781496933888400261134) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 13087408252) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763674276) (lf 116558836432926) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1695823) (lf 116011228774438) (lf 1695823) (lf 1695823)) (node (lf 139654017663182) (lf 129754720993336) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 12282175639) (lf 10939760686) (lf 12282175639) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 116559775957036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974931) (lf 8707610875103090622472) (lf 974931) (lf 974931)) (node (lf 8523849851) (lf 855787294299750436) (lf 8523849851) (lf 8523849851))) (node (node (lf 417827) (lf 10201727000) (lf 417827) (lf 417827)) (node (lf 105015911309471) (lf 112163071557696) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389369941) (lf 1044926379994693644) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 140750240432170) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 1153049061915164752) (lf 2617368583)) (node (lf 58827831894059) (lf 112160387203096) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455614601) (lf 8265069198701746569292) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258185) (lf 107763145932836) (lf 7047258185) (lf 7047258185))) (node (node (lf 113809185431691) (lf 13087522846) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941189365801) (lf 8265006123018195828766) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781650092016033906830) (lf 1004410481660166204) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657385142991847472) (lf 114362363281476) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 101715094462613) (lf 13826023502) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107875993) (lf 12482723886) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023623) (lf 855787292420702216) (lf 2023623) (lf 2023623)) (node (lf 14020088509751603462204) (lf 1153049058962374692) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1026913085091496068) (lf 94567664042028) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 175926222979120) (lf 139651667968076) (lf 175926222979120) (lf 175926222979120)) (node (lf 1843297) (lf 1071953475719790604) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 8781496952580097933360) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205152083657170948) (lf 3187075) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59926672416811) (lf 8265006119719660945432) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443753096) (lf 1044957718224109576) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 17181229094) (lf 15906726059) (lf 15906726059))) (node (node (lf 114358941237384) (lf 927833893154439208) (lf 114358941237384) (lf 114358941237384)) (node (lf 105564995944592) (lf 954855485616799784) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912858284177) (lf 140753462091886) (lf 114912858284177) (lf 114912858284177)) (node (lf 8523800691) (lf 17181868148) (lf 8523800691) (lf 8523800691))) (node (node (lf 1302683) (lf 954870335600754742) (lf 1302683) (lf 1302683)) (node (lf 103916399648939) (lf 954868679756480558) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843417) (lf 738668406630367244) (lf 1843417) (lf 1843417)) (node (lf 17249067201) (lf 8707691956389057855526) (lf 17249067201) (lf 17249067201))) (node (node (lf 1384489) (lf 13825605710) (lf 1384489) (lf 1384489)) (node (lf 1153027620231119024) (lf 7822284278442500816950) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990885) (lf 140751447654412) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 8781713125362212110384) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3490121) (lf 882809993186279484) (lf 1335431)) (node (lf 57728185999369) (lf 6198817661073102192664) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377247941) (lf 954865383906115642) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 6936723447322287325198) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793767399558) (lf 107213927612460) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304007577771) (lf 7379472335485979164702) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939107644646129676) (lf 15839420524) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 129754184122416) (lf 1957999) (lf 1957999))) (node (node (lf 14295441557) (lf 107213927448620) (lf 14295441557) (lf 14295441557)) (node (lf 101717107957927) (lf 9371810772940340330536) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 6493992579054663139336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443449529) (lf 6936768495413189017636) (lf 16443449529) (lf 16443449529))) (node (node (lf 1288081172555055118) (lf 1008918479804039244) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1423205656064114732) (lf 123157516910646) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1826971) (lf 846766893925957644) (lf 1826971) (lf 1826971)) (node (lf 3293453) (lf 7231916403891613597738) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 1062977068159828072) (lf 2483200005)) (node (lf 101716705222793) (lf 6862963498122637312024) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729796874309) (lf 8265096213702441074752) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1153029266276384782) (lf 7449927719) (lf 7449927719))) (node (node (lf 1207006482449645572) (lf 107212584632344) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 61026184060971) (lf 7379517371482252951582) (lf 61026184060971) (lf 61026184060971)) (node (lf 100948774286038799349235726) (lf 1004406082405629994) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976913) (lf 107764756545596) (lf 7449976913) (lf 7449976913))) (node (node (lf 12282224791) (lf 12215148598) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 9371765739143089799212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 581655) (lf 6789194527430081380360) (lf 581655) (lf 581655)) (node (lf 17114816755) (lf 8781496945983028166692) (lf 17114816755) (lf 17114816755))) (node (node (lf 1466531) (lf 1008889889079164952) (lf 1466531) (lf 1466531)) (node (lf 864796144299327646) (lf 12885917760) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843421) (lf 828755793682972684) (lf 1843421) (lf 1843421)) (node (lf 3178789) (lf 1153049059365027882) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 1153055658985029712) (lf 13355786375)) (node (lf 102815948431499) (lf 10201563160) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455598217) (lf 954876379022393422) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257833) (lf 130852890460196) (lf 15638257833) (lf 15638257833))) (node (node (lf 113810124955787) (lf 900827138461597726) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288719401) (lf 918821193724297246) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 1044957721713770556) (lf 5436465229) (lf 5436465229)) (node (lf 16443662515) (lf 17181474884) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007061) (lf 14228676692) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526441) (lf 13825065006) (lf 12953526441) (lf 12953526441)) (node (lf 1777753) (lf 1153024867827154952) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640414) (lf 6789194543922755797030) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 30239724199943) (lf 927836090902626348) (lf 30239724199943) (lf 30239724199943)) (node (lf 141300197744829) (lf 139651802185806) (lf 141300197744829) (lf 141300197744829)) (node (lf 1585320401457348688) (lf 104466221596684) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457327) (lf 1071961176730878000) (lf 3457327) (lf 3457327)))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538124898317) (lf 7822320290746845429784) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893214411) (lf 116010288283660) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 103365502009386) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422724115) (lf 92369916493864) (lf 3422724115) (lf 3422724115)) (node (lf 32439284424723) (lf 102265856147496) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709085556881) (lf 882780298318807048) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 6936723459416915230756) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671579283) (lf 878307492936286266) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276699) (lf 109959484866606) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777817) (lf 11140382732) (lf 1777817) (lf 1777817)) (node (lf 3162371) (lf 1153024869840420902) (lf 3162371) (lf 3162371))) (node (node (lf 57727112241189) (lf 17046831230) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 918834387863830582) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 140753461166092) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 855785096215986226) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 7674692312553558081592) (lf 90117)) (node (lf 57728185999399) (lf 900822189719748666) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734143692805) (lf 1144014369366966326) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925283) (lf 103363622961166) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499205) (lf 3359103) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416805) (lf 8265069170114444247064) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772246155) (lf 14966833164) (lf 15772246155) (lf 15772246155)) (node (lf 7315497005) (lf 129753781469226) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 11544059948) (lf 12013723795) (lf 12013723795)) (node (lf 837769598262853778) (lf 116559507521576) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008921229187940496) (lf 90169080578056) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114783987) (lf 1153012775078117412) (lf 17114783987) (lf 17114783987))) (node (node (lf 12684845205) (lf 900827140743299136) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150620029098) (lf 116556554731566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007699) (lf 1556492) (lf 1007699) (lf 1007699)) (node (lf 3293443) (lf 8707745999584586399782) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3408207) (lf 7674728343549600366652) (lf 1335443)) (node (lf 128104447402149) (lf 7084261376612771282968) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 8265042170506912530496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 8707655914397899292686) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885787659) (lf 1597584) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577765) (lf 86869740470302) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960662733) (lf 950356289404665892) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449731119) (lf 129754318340146) (lf 7449731119) (lf 7449731119))) (node (node (lf 2080579607) (lf 1597486) (lf 2080579607) (lf 2080579607)) (node (lf 135802505339063) (lf 1144006672785571880) (lf 135802505339063) (lf 135802505339063)) (node (lf 8117540287063797563540) (lf 8707601867903835865096) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153056760913527000) (lf 1153018272636338212) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 999903581552459926) (lf 116561319788628) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105565801365676) (lf 112162668904506) (lf 105565801365676) (lf 105565801365676)) (node (lf 2056347) (lf 1062939679260966924) (lf 2056347) (lf 2056347)) (node (lf 3178773) (lf 855787294702403626) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 140753461821550) (lf 13221568645)) (node (lf 8560081976655523119240) (lf 864774695634190360) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135164195684672269221896) (lf 7600977402648716738632) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 7674638249566820237332) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 918841536568459288) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 7084387480700872769566) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858267791) (lf 1004406082808283184) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315726417) (lf 134153036005436) (lf 7315726417) (lf 7315726417))) (node (node (lf 10330428896601853558792) (lf 12886237248) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 900814491796176940) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777863) (lf 8560081958509419560968) (lf 1777863) (lf 1777863)) (node (lf 1144052310303654074) (lf 8707745998485074772004) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10773348921001831055364) (lf 819742003264143390) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1144019321196298398) (lf 123158724870216) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 778319) (lf 1062942977795899404) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 855785096081768496) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 1053936882281627786) (lf 7379535382582227583000) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311039013001) (lf 1008922873085821012) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 103365233573926) (lf 1925227) (lf 1925227))) (node (node (lf 927828394321764486) (lf 107212987924510) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11215908654132681343016) (lf 1008893186271871006) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5436448841) (lf 17181696190) (lf 5436448841) (lf 5436448841)) (node (lf 68727329415253) (lf 17181573200) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 972878684850667656) (lf 1335420) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 33539064487979) (lf 954863182198259758) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288921) (lf 1153035862943596552) (lf 6510288921) (lf 6510288921)) (node (lf 140204578824383) (lf 8707655927592038826022) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 127005875314855) (lf 109960827043886) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197728441) (lf 139653010145376) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942032) (lf 1071960072789655564) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359031) (lf 1153029268558086192) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 7674728341350577111096) (lf 1106053)) (node (lf 57727649128485) (lf 918844284810657864) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943859833552900) (lf 7822284280641524072506) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 129751902421006) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 3473791) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538124849165) (lf 1143997876692549656) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162629) (lf 14161412144) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 97868346441776) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46730922074131) (lf 900814494413422636) (lf 46730922074131) (lf 46730922074131)) (node (lf 8929061901273685835922) (lf 819747499480105000) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 103363220307976) (lf 1728707) (lf 1728707)) (node (lf 17249001717) (lf 855777398694952996) (lf 17249001717) (lf 17249001717))) (node (node (lf 120958896783508) (lf 107215269625920) (lf 120958896783508) (lf 120958896783508)) (node (lf 9224227823600260169882) (lf 139646433460270) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007643) (lf 15838576652) (lf 1007643) (lf 1007643)) (node (lf 3211529) (lf 8781695105466144456742) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3375445) (lf 8560226102284798001212) (lf 872488965)) (node (lf 128104447402121) (lf 9371657641756916432920) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893181639) (lf 8265060184905422045248) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 1153022669206519822) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 107215269789760) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 109961766567966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472298815690) (lf 1062965521542905892) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1144045712696983758) (lf 12752191544) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10268893331) (lf 107215269134382) (lf 10268893331) (lf 10268893331)) (node (lf 100617327796375) (lf 105564659515436) (lf 100617327796375) (lf 100617327796375)) (node (lf 729159) (lf 6789149491433807593480) (lf 729159) (lf 729159)) (node (lf 1153056760108089528) (lf 8560118002699601379364) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 303139) (lf 139648916504700) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 12483264570) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 828753594659684364) (lf 6510321741) (lf 6510321741)) (node (lf 3522841) (lf 8781496949281563050026) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3514795) (lf 8781713136357328388164) (lf 1105927)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 927851482723237960) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 96768029491236) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863667727) (lf 878296495940796446) (lf 43433863667727) (lf 43433863667727)) (node (lf 11142328842871013457934) (lf 7527136360068471586846) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8191291231262545068174) (lf 1071972721602969648) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657385143260479568) (lf 15839248492) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10330573028832560988168) (lf 13691543628) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288719529) (lf 9371900847131911159852) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023635) (lf 8560117987306438590472) (lf 2023635) (lf 2023635)) (node (lf 14020088513050675347516) (lf 8781587017975575740452) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 774711505958748292) (lf 837761899331797032) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1441187618913452080) (lf 116561923440716) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1827023) (lf 846773490995822604) (lf 1827023) (lf 1827023)) (node (lf 3424553) (lf 1153022671488221232) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740205152082650513412) (lf 3228021) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055131685) (lf 7527136356769936703512) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 1004393985495842824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 127554489745446) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559503) (lf 13087604776) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751733905) (lf 837761893560336424) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085573325) (lf 140753059340392) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443547861) (lf 130857722298476) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080595979) (lf 878304194132918326) (lf 2080595979) (lf 2080595979)) (node (lf 105016045559987) (lf 102262903357486) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777877) (lf 1153051256106614792) (lf 1777877) (lf 1777877)) (node (lf 9445881518900173848766) (lf 7231952430489609371686) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1035920284480454790) (lf 12886081600) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 9445602264933595545776) (lf 837769594571014198) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 106994141370981130044981282) (lf 17181425676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178809) (lf 9002947953457562779696) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 8781587028970692018232) (lf 1597573)) (node (lf 31339370061833) (lf 112159850725452) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377215173) (lf 8265060181606887161914) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 8707601871202370748430) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379382255801213173892) (lf 89620399390744) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90673421238059478307602444) (lf 8264898036627138740254) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 1728702) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833036972) (lf 107763951239216) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 117108257235091) (lf 927848737165393964) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512781245968695334) (lf 7822284270745919422504) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 64327135043605) (lf 17180983304) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985321) (lf 8781415881189735350308) (lf 17248985321) (lf 17248985321))) (node (node (lf 1302559) (lf 1008916280780783688) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 112162400469046) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810635) (lf 765702099425329164) (lf 1810635) (lf 1810635)) (node (lf 3178765) (lf 1153052357631524902) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 8781713131959281877052) (lf 1409392645)) (node (lf 101716168319113) (lf 8264898033328603856920) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503777927) (lf 8265069192104676802624) (lf 15503777927) (lf 15503777927)) (node (lf 9003074085041038983332) (lf 1071961174449176590) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 909820593553129611) (lf 139651064135806) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1062952877965025444) (lf 123155906297886) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 61028331806735) (lf 122608298541094) (lf 61028331806735) (lf 61028331806735)) (node (lf 139654017630414) (lf 130854232637496) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10671546515) (lf 13087244334) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925158) (lf 123156845821996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679959) (lf 8781397851398063046664) (lf 679959) (lf 679959)) (node (lf 8389615731) (lf 7674692301558441803812) (lf 8389615731) (lf 8389615731))) (node (node (lf 1351843) (lf 819738704729260056) (lf 1351843) (lf 1351843)) (node (lf 140200551866551) (lf 113262583201856) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369933) (lf 1062940778772611084) (lf 8389369933) (lf 8389369933)) (node (lf 3473695) (lf 8781532978078582079530) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 8781713142954398154832) (lf 9597689991)) (node (lf 90068884532267570048622626) (lf 113259898847256) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128106595147913) (lf 927853681746493516) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047028777) (lf 114360215797796) (lf 7047028777) (lf 7047028777))) (node (node (lf 87420906365063) (lf 878304192522305566) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622125) (lf 864777998195752990) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 950373883201585212) (lf 1712209) (lf 1712209)) (node (lf 1657384043480219696) (lf 127556503011396) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 101715094462601) (lf 14227767331) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639145) (lf 12885426222) (lf 12416639145) (lf 12416639145)) (node (lf 1630359) (lf 7231970428395444469768) (lf 1630359) (lf 1630359)) (node (lf 2089087) (lf 8781713118765142343716) (lf 2089087) (lf 2089087))) (node (node (lf 1026915284114751620) (lf 11543904300) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187618913452080) (lf 116562057658446) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 12986944728738600517712) (lf 140749299908620) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309867) (lf 1153024870511509552) (lf 3309867) (lf 3309867)))) (node (node (node (lf 84122371432583) (lf 3219847) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538124898341) (lf 864774699660869656) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 140751649439752) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 96768432144426) (lf 16846282987) (lf 16846282987))) (node (node (lf 936845489248256136) (lf 1008898681950502947) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105564995911824) (lf 1008898681950552104) (lf 105564995911824) (lf 105564995911824)) (node (lf 123709085573265) (lf 9126903816) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986896951) (lf 6272640672762163413028) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269907) (lf 1008913531129298998) (lf 1269907) (lf 1269907)) (node (lf 138001394393267) (lf 1008911876090232878) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272217) (lf 846754799297871884) (lf 15101272217) (lf 15101272217)) (node (lf 141304358772929) (lf 8781478932684030279718) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 26940786663461) (lf 14228258900) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620096901296) (lf 8265006136212335362102) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876163) (lf 140753058463756) (lf 1876163) (lf 1876163)) (node (lf 3522875) (lf 1153051258790969392) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 936853188714823740) (lf 1597575)) (node (lf 89462576903014139050622984) (lf 711652307095502872) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 117111747289221) (lf 1008908579434659898) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 855775198195269646) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793767399556) (lf 13087408174) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103915460059301) (lf 9371720695450234617886) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323595) (lf 15973638254) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960495) (lf 130853695766576) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108257235077) (lf 1144021519279570988) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 8265069178910537269288) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307415701) (lf 6789140484234552836104) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248887001) (lf 855780697229885476) (lf 17248887001) (lf 17248887001))) (node (node (lf 1288081172555022350) (lf 112163273277516) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 106115557187757) (lf 12214829110) (lf 106115557187757) (lf 106115557187757)) (node (lf 1728715) (lf 104464610787340) (lf 1728715) (lf 1728715)) (node (lf 3211535) (lf 8560081977201117233194) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 1071984267414585448) (lf 4630683653)) (node (lf 128104984289417) (lf 7379472332187444281368) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120437257) (lf 954868682440998976) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 8781713106670514438158) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121270128132100) (lf 10939990040) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941189316623) (lf 7527091324072197799966) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 140752455024682) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976881) (lf 114361826410556) (lf 7449976881) (lf 7449976881))) (node (node (lf 12282159239) (lf 12214362166) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 7379535393577343860780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 6936768480020026228744) (lf 974871) (lf 974871)) (node (lf 17114816747) (lf 1153024869706203172) (lf 17114816747) (lf 17114816747))) (node (node (lf 1351717) (lf 83572548403224) (lf 1351717) (lf 1351717)) (node (lf 1144019871287689398) (lf 139650862661696) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 14832804045) (lf 846770192460890124) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 8781713122063677227050) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3309933) (lf 1153051262549065832) (lf 10134610055)) (node (lf 129205167038635) (lf 139648178307096) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906181) (lf 9371900865823608832078) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 17181212708) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124955783) (lf 918841536971112478) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477615) (lf 9371864810638310735902) (lf 4362477615) (lf 4362477615)) (node (lf 53331750412361) (lf 129756533604460) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 127557308317776) (lf 16577880243) (lf 16577880243))) (node (node (lf 828746454143238280) (lf 15033172003) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 14227767342) (lf 12953526425) (lf 12953526425)) (node (lf 6510288981) (lf 1071961174046523400) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902529118) (lf 6936768496512700645414) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 56628540203047) (lf 94567664681004) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691389105) (lf 123159530176596) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457315920) (lf 882808885621522444) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211569) (lf 140750240481328) (lf 3211569) (lf 3211569)))) (node (node (node (lf 110511187370119) (lf 3441021) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477723179) (lf 8265042148516679974936) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772262603) (lf 122607358050316) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 12752076842) (lf 15772246187) (lf 15772246187))) (node (node (lf 82814444134824463330082835) (lf 107213659013160) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11289920813158002606098) (lf 105564391079976) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709085524113) (lf 1062924286097981448) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023667) (lf 7674593222366639472676) (lf 2023667) (lf 2023667))) (node (node (lf 10671579275) (lf 918841538850160698) (lf 10671579275) (lf 10671579275)) (node (lf 105015911211163) (lf 954876376337989678) (lf 105015911211163) (lf 105015911211163)) (node (lf 761931) (lf 11408850956) (lf 761931) (lf 761931)) (node (lf 3195139) (lf 1062953976805031974) (lf 3195139) (lf 3195139))) (node (node (lf 31339370061863) (lf 900819990696493110) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630403) (lf 927841587118587958) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 140753863868428) (lf 1892547) (lf 1892547)) (node (lf 3375425) (lf 1071961176865095730) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 1062953978012991544) (lf 90119)) (node (lf 57727112241161) (lf 1008908580776837178) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412128261) (lf 7379562422871689527354) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 12751847438) (lf 1990851) (lf 1990851))) (node (node (lf 92919001325701) (lf 3383707) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538393350157) (lf 8265096191712208519192) (lf 33538393350157) (lf 33538393350157)) (node (lf 8634004080183119200394) (lf 129756532932620) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792233005) (lf 130853293113386) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013756563) (lf 11543273516) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376620322978) (lf 123156577386536) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 696403) (lf 93467615510536) (lf 696403) (lf 696403)) (node (lf 17114783975) (lf 6494019616045590200356) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832607381) (lf 918841539252813888) (lf 14832607381) (lf 14832607381)) (node (lf 9224227824150620029082) (lf 1144030862041055278) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 679963) (lf 13153894412) (lf 679963) (lf 679963)) (node (lf 3514795) (lf 8560226090190170095654) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3440975) (lf 8560172059089269456956) (lf 1597587)) (node (lf 97318121824393) (lf 7526983234382605828120) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172895966150788) (lf 900825486912454720) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 1153018271159943182) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885804043) (lf 100066498052150) (lf 2885804043) (lf 2885804043)) (node (lf 130304812916909) (lf 100066161770526) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960629957) (lf 950362886474530852) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438094895) (lf 130853829984306) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3691192343) (lf 107214597963822) (lf 3691192343) (lf 3691192343)) (node (lf 101717107859607) (lf 11543101484) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406036) (lf 8781388844198808289288) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153056760913526968) (lf 6936804524210208047140) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 999903581552459918) (lf 1144030866671910996) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691405495) (lf 113262180548666) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 1071946878649925644) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277077) (lf 7674692304856976687146) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 8781587035567761784900) (lf 11074183301)) (node (lf 8560118005452542083208) (lf 954846689523777560) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877768) (lf 8265060189303468556360) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 1153018271562596372) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789794827) (lf 1008913529116033048) (lf 43432789794827) (lf 43432789794827)) (node (lf 61026049810447) (lf 8264979101420431556638) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967695) (lf 116011228856368) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315726385) (lf 17181409340) (lf 7315726385) (lf 7315726385))) (node (node (lf 10330573011789929414664) (lf 13087801408) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953443865) (lf 9371846803936382615596) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023641) (lf 1153018270757289992) (lf 2023641) (lf 2023641)) (node (lf 68727732084797) (lf 8781532974780047196196) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10773348923200854310916) (lf 900806796556959774) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 13422788680) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 1071950177184858124) (lf 1040479) (lf 1040479)) (node (lf 3211559) (lf 7231952435987167510576) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913990596238000266) (lf 8264979098121896673304) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035209) (lf 1144030862041382996) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 12752044070) (lf 7449976939) (lf 7449976939))) (node (node (lf 927828394254614662) (lf 1144021518340046878) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106114751766697) (lf 1144001175227432990) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223437) (lf 1071972722945146948) (lf 6510223437) (lf 6510223437)) (node (lf 68727329300565) (lf 129757942218856) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 972878684850651272) (lf 1597564) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 67624059232307) (lf 1008906378532012078) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973286937) (lf 8781695088973470040072) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099734106334) (lf 1153018272770555942) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 127005875298439) (lf 9664692270) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197728433) (lf 17046683772) (lf 141300197728433) (lf 141300197728433)) (node (lf 1153045214564909264) (lf 140750105313292) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3424567) (lf 8560226095687728234544) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 8707746009480191049784) (lf 1138821)) (node (lf 31338833158153) (lf 109960827469896) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 864793391358541882) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 130851414065166) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261177481) (lf 3506559) (lf 110512261177481) (lf 110512261177481)) (node (lf 59927477723173) (lf 756691601904173086) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535388872717) (lf 14966718512) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833233612) (lf 101166881374256) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 46730922074117) (lf 900827139401121836) (lf 46730922074117) (lf 46730922074117)) (node (lf 1499191) (lf 7084387486198430908456) (lf 1499191) (lf 1499191)) (node (lf 1990867) (lf 114358336749576) (lf 1990867) (lf 1990867)) (node (lf 16577896633) (lf 7674611236765148987428) (lf 16577896633) (lf 16577896633))) (node (node (lf 14765490330) (lf 1144021520621748288) (lf 14765490330) (lf 14765490330)) (node (lf 1548349) (lf 102266795671606) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 15972810764) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227913) (lf 1153049059096592422) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 8781587031169715273788) (lf 1409359877)) (node (lf 101716705222821) (lf 756688303369289752) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503794375) (lf 918839885421969472) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 7231970431693979353102) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 112163273441356) (lf 13624270987) (lf 13624270987)) (node (lf 1062946280693907620) (lf 112160789856286) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062970472097464516) (lf 140752454975524) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139654017663206) (lf 114361557975096) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10671562903) (lf 112163272884270) (lf 10671562903) (lf 10671562903)) (node (lf 105015642742935) (lf 112161729380396) (lf 105015642742935) (lf 105015642742935)) (node (lf 974937) (lf 6936723444023752441864) (lf 974937) (lf 974937)) (node (lf 1153055660596461752) (lf 8707691955289546227748) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 319523) (lf 139651063988348) (lf 319523) (lf 319523)) (node (lf 140200686117047) (lf 139650460008506) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389402717) (lf 846767993437601804) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 1153024870108856362) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1153051260133146692) (lf 1006706695)) (node (lf 32438747504683) (lf 105563317338136) (lf 32438747504683) (lf 32438747504683)) (node (lf 110514274869385) (lf 1008916276016054344) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 101166076067876) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105863866925062) (lf 107212987285534) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11142328842871013425166) (lf 7600923336363444011038) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8781650092566125297806) (lf 140752455073840) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1657385143260479536) (lf 15973466222) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10330573028832560971784) (lf 13691805772) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719513) (lf 9371954890327439704108) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728663) (lf 8707691939896383438856) (lf 1728663) (lf 1728663)) (node (lf 14020088513050675216444) (lf 1153035864822644772) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1026915284316102818) (lf 918826692624613416) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 175926223011896) (lf 123158993305676) (lf 175926223011896) (lf 175926223011896)) (node (lf 2089183) (lf 104465416192012) (lf 2089183) (lf 2089183)) (node (lf 3162411) (lf 7674692308155511570480) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605869319544422404) (lf 3252619) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538393350187) (lf 7600923333064909127704) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262138234951729288) (lf 950362884595482632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 129753513033766) (lf 16846266603) (lf 16846266603))) (node (node (lf 114910844559497) (lf 878304193193394216) (lf 114910844559497) (lf 114910844559497)) (node (lf 105564995944616) (lf 864783491727212584) (lf 105564995944616) (lf 105564995944616)) (node (lf 114912858316945) (lf 140753059438696) (lf 114912858316945) (lf 114912858316945)) (node (lf 134706416615636) (lf 17181802604) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3959676955) (lf 878307492667850806) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559979) (lf 918839882200645678) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368537) (lf 1153052355618258952) (lf 14564368537) (lf 14564368537)) (node (lf 9408965512754617893054) (lf 7674674288259443916838) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486322021408760414342) (lf 13422952520) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620231151800) (lf 7379562420672666271798) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 1062957271447273484) (lf 1892581) (lf 1892581)) (node (lf 3211577) (lf 1153035865627951152) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 1153049060304551992) (lf 1138823)) (node (lf 57728186064937) (lf 1008919575893114958) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111478853765) (lf 918836586887086138) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 8781388847497343172622) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454313395251101828) (lf 107212585435160) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318390292645) (lf 756691607138664478) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 14161674320) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 114361021104176) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14295408787) (lf 1008900885470511148) (lf 14295408787) (lf 14295408787)) (node (lf 11437512781245968597014) (lf 8265006128515753967656) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 102762974726248130400632900) (lf 6125057697579801018376) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248985273) (lf 1153014974101405732) (lf 17248985273) (lf 17248985273))) (node (node (lf 10551960965571011592206) (lf 109964250021960) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 68723839311917) (lf 113261912113206) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056413) (lf 792723697592205324) (lf 2056413) (lf 2056413)) (node (lf 3195149) (lf 6936768498711723900970) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 1153051259596275772) (lf 2483134469)) (node (lf 128105521160357) (lf 756688308603781144) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486430125394151096454) (lf 927847084676726848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 140750240202766) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217674763) (lf 878288798956634136) (lf 42334217674763) (lf 42334217674763)) (node (lf 26941189349415) (lf 10604216350) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197556239) (lf 1044957720237375526) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144045712696983758) (lf 17181376568) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12282159251) (lf 139651063988270) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 11543740460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778263) (lf 1153012773199069192) (lf 778263) (lf 778263)) (node (lf 8389615675) (lf 8560136017098110894116) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368227) (lf 900803498022076440) (lf 1368227) (lf 1368227)) (node (lf 140200551866527) (lf 116561118134336) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305045) (lf 140748628738060) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 1153029268155433002) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3228009) (lf 1153051260938453072) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 116558433779736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013061) (lf 1008918475039309900) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282128667113555558440) (lf 127554355527716) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113809185431687) (lf 864780749256523806) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288719405) (lf 9371810767442782191646) (lf 3288719405) (lf 3288719405)) (node (lf 44535523156041) (lf 1004417078730031164) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 129755526299716) (lf 7852679219) (lf 7852679219))) (node (node (lf 101715094446217) (lf 14228414548) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 13422362670) (lf 12416639129) (lf 12416639129)) (node (lf 2023575) (lf 7674692286165279014920) (lf 2023575) (lf 2023575)) (node (lf 1720444884832141406) (lf 1153051257985663012) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1368103) (lf 900814493138354220) (lf 1368103) (lf 1368103)) (node (lf 106115691421881) (lf 123159127523406) (lf 106115691421881) (lf 106115691421881)) (node (lf 12986944728738600517712) (lf 1044936275599491084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 1044939578966605872) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92918464454791) (lf 3375485) (lf 92918464454791) (lf 92918464454791)) (node (lf 24741897609229) (lf 9371810764144247308312) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 116009482878988) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 97867943788586) (lf 16040943819) (lf 16040943819))) (node (node (lf 114361021636750) (lf 1008898686447255592) (lf 114361021636750) (lf 114361021636750)) (node (lf 864788446778294416) (lf 92367298609192) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085556937) (lf 738665108095467528) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800679) (lf 6494001601647080685604) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269899) (lf 107214598537270) (lf 1269899) (lf 1269899)) (node (lf 103916399583387) (lf 105561438289966) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777865) (lf 9932275724) (lf 1777865) (lf 1777865)) (node (lf 17248821441) (lf 1153022670817132582) (lf 17248821441) (lf 17248821441))) (node (node (lf 31338833174565) (lf 15033565280) (lf 31338833174565) (lf 31338833174565)) (node (lf 1597507) (lf 864791192335286326) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 1071986461069115404) (lf 1876131) (lf 1876131)) (node (lf 3277117) (lf 1153052358302613552) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1044939579771912252) (lf 1204363)) (node (lf 97318121824421) (lf 86871619387416) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 9371954898024021098554) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 6936741461720796839950) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 1179683) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 10603577374) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 2097235) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927727) (lf 17181311024) (lf 7449927727) (lf 7449927727))) (node (node (lf 14295408773) (lf 376867) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669491) (lf 8265096200508301541416) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 6936714436824497684488) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248886969) (lf 7674638258362913259556) (lf 17248886969) (lf 17248886969))) (node (node (lf 105014032031887) (lf 1144026468625399884) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953559227) (lf 139650191573046) (lf 12953559227) (lf 12953559227)) (node (lf 1728667) (lf 882795691481792524) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 8707655929791062081578) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 140753059168360) (lf 4630814725)) (node (lf 128105521160329) (lf 7527046284777389129752) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 9371900858127027437632) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 93468420816916) (lf 16577798375) (lf 16577798375))) (node (node (lf 1207006484530044938) (lf 13087473688) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 61026184060967) (lf 7822239229252087496734) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929432590) (lf 950357389721616432) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449944145) (lf 127555966140476) (lf 7449944145) (lf 7449944145))) (node (node (lf 6715326495144419672198) (lf 13087719478) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515577) (lf 9371783753541599313964) (lf 1515577) (lf 1515577)) (node (lf 103367511432038938879508502) (lf 855780695350837256) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816699) (lf 1062953976670814244) (lf 17114816699) (lf 17114816699))) (node (node (lf 10773096719422698307588) (lf 1143997877900525592) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9371810785588751548574) (lf 112163608428616) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810645) (lf 104465013489676) (lf 1810645) (lf 1810645)) (node (lf 3260709) (lf 1153051258388316202) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 1153052362060709992) (lf 11208351879)) (node (lf 129204227498123) (lf 7084369463003828371480) (lf 129204227498123) (lf 129204227498123)) (node (lf 119310502109321) (lf 1008919574550937678) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241449) (lf 93469628776486) (lf 15638241449) (lf 15638241449))) (node (node (lf 711647915559436422) (lf 954870333990141982) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3288703017) (lf 8265069173412979130398) (lf 3288703017) (lf 3288703017)) (node (lf 5436465225) (lf 130856045232238) (lf 5436465225) (lf 5436465225)) (node (lf 16846315699) (lf 129756331606096) (lf 16846315699) (lf 16846315699))) (node (node (lf 972861642219094152) (lf 15033720928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416524441) (lf 15033172014) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 140750240153608) (lf 5973385289) (lf 5973385289)) (node (lf 141304358985919) (lf 855780697364103206) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 88859811084653856798556166) (lf 1179694) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197744825) (lf 14228095060) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345474257) (lf 936852081955274764) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162419) (lf 7674728336952530599984) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110512261111943) (lf 3473789) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403964941) (lf 900803496679899160) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980235) (lf 116011093688332) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 107763548586026) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 1144021519011135528) (lf 10134659219) (lf 10134659219)) (node (lf 11289920815357025861650) (lf 109962437656616) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1008921229322191048) (lf 140746615259144) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2089207) (lf 8560036937906308562980) (lf 2089207) (lf 2089207))) (node (node (lf 12550660251) (lf 1008913531397734458) (lf 12550660251) (lf 12550660251)) (node (lf 138001528610987) (lf 1008919572671741998) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007709) (lf 11811553292) (lf 1007709) (lf 1007709)) (node (lf 3227907) (lf 1071961176059789350) (lf 3227907) (lf 3227907))) (node (node (lf 26940786663433) (lf 918834389206007862) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663171) (lf 8265096208204882935862) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 90169483231246) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 1153035865762168882) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155659) (lf 3547567) (lf 1071961177267748920) (lf 155659)) (node (lf 31339370061861) (lf 102264246075450) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681079912863791333380) (lf 7527136375461634375738) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 107761669537806) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370117) (lf 3408255) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477755949) (lf 954846692208443416) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679437) (lf 17181696012) (lf 1679437) (lf 1679437)) (node (lf 110016824868412175078228012) (lf 134151828045866) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7748434236364146507923) (lf 13087637548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089971177395601554) (lf 11275305000) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 679955) (lf 96766150443016) (lf 679955) (lf 679955)) (node (lf 17114783927) (lf 6789167521225479897124) (lf 17114783927) (lf 17114783927))) (node (node (lf 12617728148) (lf 954870336271843392) (lf 12617728148) (lf 12617728148)) (node (lf 9224227824150619963546) (lf 123153624596526) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007691) (lf 13959299084) (lf 1007691) (lf 1007691)) (node (lf 3547567) (lf 1153035864956862502) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 8781532987974186729532) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 7822131139562495524888) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302198343) (lf 9371846814931498893376) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 855781795265134606) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033517067) (lf 107214598701110) (lf 5033517067) (lf 5033517067)) (node (lf 130304812884133) (lf 102265185058846) (lf 130304812884133) (lf 130304812884133)) (node (lf 990906280989769924) (lf 116011228758052) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203773485263) (lf 17181327410) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080563219) (lf 102259078152238) (lf 2080563219) (lf 2080563219)) (node (lf 135802102669479) (lf 100067101294636) (lf 135802102669479) (lf 135802102669479)) (node (lf 9002984002601856041108) (lf 1153011673687425032) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153056760913395896) (lf 855785095276462116) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 999903581552427150) (lf 123158389555296) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691405471) (lf 116560715481146) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 140748494503948) (lf 1810525) (lf 1810525)) (node (lf 3375385) (lf 8560136020396645777450) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 1153035866970128452) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 83571205586968) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485861384) (lf 918844283468480584) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 91270471270436) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750407) (lf 107212585271320) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049777679) (lf 837756400431480862) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532684431) (lf 1062946276331118640) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315529777) (lf 13154893892) (lf 7315529777) (lf 7315529777))) (node (node (lf 10330573028832560988180) (lf 13423108168) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1405158271937331240) (lf 7600977387255553949740) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1777815) (lf 6936804508817045258248) (lf 1777815) (lf 1777815)) (node (lf 68727329366077) (lf 8560226089090658467876) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 95119098552453) (lf 86871083286558) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738222010417) (lf 139651399532616) (lf 35738222010417) (lf 35738222010417)) (node (lf 778271) (lf 140748897206284) (lf 778271) (lf 778271)) (node (lf 3227943) (lf 7674674293757002055728) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 1053944578863022218) (lf 837753101896597528) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262142083443769540) (lf 1144037459111149664) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 107763280150566) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316511015049) (lf 92363473403944) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318390276241) (lf 94569274638376) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510223433) (lf 140751649931332) (lf 6510223433) (lf 6510223433)) (node (lf 1675403390463279188) (lf 130857453863016) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1269787) (lf 17046986878) (lf 1269787) (lf 1269787)) (node (lf 11585104750433446281242) (lf 954865381221548078) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15101272277) (lf 1153049057083326472) (lf 15101272277) (lf 15101272277)) (node (lf 9445881521099733975230) (lf 1153019372282200102) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 819747502366670982) (lf 12214992950) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 141300197695665) (lf 7084387493895012302902) (lf 141300197695665) (lf 141300197695665)) (node (lf 876647) (lf 114361960628236) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 8707800048277673082928) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1153029269094957112) (lf 1204357)) (node (lf 57728185999397) (lf 927853683088670796) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840344261) (lf 9371810782835944980538) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 17181032462) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261243017) (lf 3539327) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403915789) (lf 92369580261406) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 14161477688) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233580) (lf 103365904662576) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1243039678052057092) (lf 918841537910636588) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 31339772796967) (lf 8264979106917989695528) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728659) (lf 127552476479496) (lf 1728659) (lf 1728659)) (node (lf 17249001705) (lf 8560054952304818077732) (lf 17249001705) (lf 17249001705))) (node (node (lf 120958896783508) (lf 918844288233209928) (lf 120958896783508) (lf 120958896783508)) (node (lf 35738222026797) (lf 105565330604086) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827037) (lf 2097164) (lf 1827037) (lf 1827037)) (node (lf 3293449) (lf 8781713119864653971494) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 1153035866433257532) (lf 2483101701)) (node (lf 97318121808009) (lf 92369177608216) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512007) (lf 9371864829330008408128) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 8560136005003482988558) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 10939924604) (lf 11476885643) (lf 11476885643)) (node (lf 1062952877965025450) (lf 113260301500446) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1062970472298815684) (lf 950356289538883622) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 131407344877774) (lf 127555697705016) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268893319) (lf 123158389325870) (lf 10268893319) (lf 10268893319)) (node (lf 135802505322663) (lf 113261241024556) (lf 135802505322663) (lf 135802505322663)) (node (lf 729111) (lf 8560036922513145774088) (lf 729111) (lf 729111)) (node (lf 2056315) (lf 1153022670682914852) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 83572547764248) (lf 352291) (lf 352291)) (node (lf 140200686117023) (lf 109964048269376) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820749) (lf 936839987327189004) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 1062953977073467434) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 1153052359644790852) (lf 2617319431)) (node (lf 32438747488267) (lf 109961363914776) (lf 32438747488267) (lf 32438747488267)) (node (lf 128107132035271) (lf 1144024264971616328) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274569) (lf 103365099356196) (lf 7047274569) (lf 7047274569))) (node (node (lf 87420906365067) (lf 10940039198) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 7822284265248361283614) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 950367286131720252) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1657385143260282928) (lf 2097342) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 84122774184073) (lf 13825761358) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526455) (lf 12214255662) (lf 12953526455) (lf 12953526455)) (node (lf 1826967) (lf 1153022668803866632) (lf 1826967) (lf 1826967)) (node (lf 14020088513050138345532) (lf 8781695104366632828964) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8412490009117514285188) (lf 92368641425448) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223011888) (lf 13691224140) (lf 175926223011888) (lf 175926223011888)) (node (lf 1826975) (lf 1062946276330831884) (lf 1826975) (lf 1826975)) (node (lf 3195179) (lf 8707709976285125509168) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205152083657170950) (lf 3449251) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 26941055131661) (lf 7822284261949826400280) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769480) (lf 1004406080123928584) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 130853024677926) (lf 15906726091) (lf 15906726091))) (node (node (lf 96766755192968) (lf 918841537642201128) (lf 96766755192968) (lf 96766755192968)) (node (lf 97318323159184) (lf 900812289283047464) (lf 97318323159184) (lf 97318323159184)) (node (lf 123709085573321) (lf 140753326932051) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023543) (lf 17181818990) (lf 2023543) (lf 2023543))) (node (node (lf 3959644179) (lf 918841538581725238) (lf 3959644179) (lf 3959644179)) (node (lf 138001528627387) (lf 927847081589604398) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101272265) (lf 1153055654153191432) (lf 15101272265) (lf 15101272265)) (node (lf 17249067233) (lf 8560118003799113007142) (lf 17249067233) (lf 17249067233))) (node (node (lf 1035927981061849222) (lf 13691387980) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027620231151792) (lf 7527136373262611120182) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925349) (lf 140750642249740) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 1153049059767681072) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 1153051259327840312) (lf 1204359)) (node (lf 57727649128457) (lf 139647641436284) (lf 57727649128457) (lf 57727649128457)) (node (lf 125907571875973) (lf 927843786141843514) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 1153011674090078222) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793297612932) (lf 107212988088350) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915728511147) (lf 94568603549726) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947084) (lf 14966980688) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307430383788) (lf 127555160834096) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10268876933) (lf 1008913530458210348) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091763) (lf 864783495753891880) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762089264516544363790356) (lf 6272631650169745866760) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443580601) (lf 6789194542823244169252) (lf 16443580601) (lf 16443580601))) (node (node (lf 1288081172555055126) (lf 1144024269602144328) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1423172670715281452) (lf 116560447045686) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1810587) (lf 828752495148040204) (lf 1810587) (lf 1810587)) (node (lf 3244301) (lf 855780697632538666) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 1153052359107919932) (lf 4630618117)) (node (lf 128104447385737) (lf 94568200896536) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 9371873836529263165504) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 8707745986390446866446) (lf 7047274535) (lf 7047274535))) (node (node (lf 1206988890263601156) (lf 878296495538143256) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 26941189349391) (lf 139648580960286) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465414) (lf 1004399485335765034) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976937) (lf 12752224316) (lf 7449976937) (lf 7449976937))) (node (node (lf 10671546503) (lf 12214255651) (lf 10671546503) (lf 10671546503)) (node (lf 9076626847213796245654) (lf 139649520484396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974919) (lf 6494019600652427411464) (lf 974919) (lf 974919)) (node (lf 8523833403) (lf 8707709969688055742500) (lf 8523833403) (lf 8523833403))) (node (node (lf 1400995) (lf 918817896531591192) (lf 1400995) (lf 1400995)) (node (lf 140200551833759) (lf 123158187999296) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305037) (lf 792726996127137804) (lf 15101305037) (lf 15101305037)) (node (lf 3522847) (lf 1153035865225297962) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 1153052360450097232) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 123155503644696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035269) (lf 1144026463994871884) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 129753378816036) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124972175) (lf 878307491057238046) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416622121) (lf 900806795214782494) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412365) (lf 1044951124644003900) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846332147) (lf 130855037943876) (lf 16846332147) (lf 16846332147))) (node (node (lf 119307280490633) (lf 14227767363) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288604825) (lf 13690830894) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798002143725928598) (lf 8560136001704948105224) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1720444884832075870) (lf 1153014974235623462) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 30239724216359) (lf 918828891647868972) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691421873) (lf 13825441870) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457348696) (lf 140749836845068) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359023) (lf 1062953977476120624) (lf 3359023) (lf 3359023)))) (node (node (node (lf 110510650499207) (lf 3391869) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403964965) (lf 7527172385566955733016) (lf 59926403964965) (lf 59926403964965)) (node (lf 7181279307) (lf 122606955347980) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 101166478721066) (lf 16040943787) (lf 16040943787))) (node (node (lf 114361021636744) (lf 1008898681950724136) (lf 114361021636744) (lf 114361021636744)) (node (lf 1466419) (lf 100066832859176) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 765686706262343688) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800631) (lf 6789149506826970382372) (lf 8523800631) (lf 8523800631))) (node (node (lf 1532059) (lf 1144021519950659638) (lf 1532059) (lf 1532059)) (node (lf 138001394393259) (lf 1144019866924613678) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564270233) (lf 11006148620) (lf 14564270233) (lf 14564270233)) (node (lf 141304291655872) (lf 7674692302657953431590) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 22542605918217) (lf 1179772) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 900819989354315830) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 140753326931980) (lf 1925351) (lf 1925351)) (node (lf 3309885) (lf 1153055656837546032) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 1062953978281427004) (lf 1335435)) (node (lf 101716168335525) (lf 6715326495137909162008) (lf 101716168335525) (lf 101716168335525)) (node (lf 7822338331541218279556) (lf 1144016568390221882) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 855777397218557966) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 1335440) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884139) (lf 819741997224280094) (lf 130304812884139) (lf 130304812884139)) (node (lf 121510062301381) (lf 2097375) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735119) (lf 12752142386) (lf 8523735119) (lf 8523735119))) (node (node (lf 954846693886673028) (lf 1335342) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091751) (lf 954855488301465640) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 7231862342004387381256) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248755897) (lf 8560081973902582349860) (lf 17248755897) (lf 17248755897))) (node (node (lf 105014031999119) (lf 1008919579315667022) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685107373) (lf 105565599039546) (lf 12685107373) (lf 12685107373)) (node (lf 2056395) (lf 936838887815544844) (lf 2056395) (lf 2056395)) (node (lf 3293455) (lf 1153018273038991402) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 1071986466437841004) (lf 10000343173)) (node (lf 6789194545579406164104) (lf 7600833261072361553944) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874249) (lf 1008911877969543232) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 114359142055956) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121270128132100) (lf 878304192119652376) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026184060943) (lf 8264961087021922041886) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644899552838074382) (lf 950360688256548912) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449944113) (lf 129754989428796) (lf 7449944113) (lf 7449944113))) (node (node (lf 1253401) (lf 12483584058) (lf 1253401) (lf 1253401)) (node (lf 35737953558569) (lf 7527172396562072010796) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777875) (lf 7231916385199915925512) (lf 1777875) (lf 1777875)) (node (lf 16846315707) (lf 140750240383012) (lf 16846315707) (lf 16846315707))) (node (node (lf 10773348923201055662114) (lf 86871082647582) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1144019871287689374) (lf 113263120072776) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1810637) (lf 936842186350477324) (lf 1810637) (lf 1810637)) (node (lf 3309861) (lf 1153052357899960362) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 1153055660595642472) (lf 13355835527)) (node (lf 837764100167843978) (lf 7822239225953552613400) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128106595131529) (lf 9371954909019137376334) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638012073) (lf 96768163708966) (lf 15638012073) (lf 15638012073))) (node (node (lf 927820697673220230) (lf 1008913529518686238) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4362477613) (lf 927828392979054622) (lf 4362477613) (lf 4362477613)) (node (lf 6510223439) (lf 130856850538606) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 130855843250256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972878684850667668) (lf 15033172035) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495894168) (lf 1015854) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973385241) (lf 8707745983091911983112) (lf 5973385241) (lf 5973385241)) (node (lf 141304358953199) (lf 7674638259462424887334) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88859811120682653817520134) (lf 100065222246446) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197744817) (lf 139652204838996) (lf 141300197744817) (lf 141300197744817)) (node (lf 1013431976714764496) (lf 1044938474622779404) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227955) (lf 8560172052492199690288) (lf 3227955) (lf 3227955)))) (node (node (node (lf 84122371432581) (lf 3506557) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538393350181) (lf 8265060162915189489688) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772278987) (lf 122608163454988) (lf 15772278987) (lf 15772278987)) (node (lf 8389501005) (lf 114360618450986) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403094675) (lf 94568939110444) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 112161460944936) (lf 102816619585683) (lf 102816619585683)) (node (lf 941365585509941392) (lf 6051171642093026263048) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023655) (lf 8707610890496253411364) (lf 2023655) (lf 2023655))) (node (node (lf 12550627475) (lf 107214866972730) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 113258019799086) (lf 102816351084699) (lf 102816351084699)) (node (lf 761883) (lf 12348489740) (lf 761883) (lf 761883)) (node (lf 3252619) (lf 140750240399398) (lf 3252619) (lf 3252619))) (node (node (lf 57727649128487) (lf 100065222819894) (lf 57727649128487) (lf 57727649128487)) (node (lf 1613893) (lf 954863184882860086) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 91268994875406) (lf 1990891) (lf 1990891)) (node (lf 3440961) (lf 855787295641927736) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p31335 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45968c291648f6f201c3db51c78b6e13e42ef47e590de1f928e2c845238721bc3d451c18dfe1bec30451bf8b72149289fd13f032d21de43c88770e9d46f63fd8803110a212c3d68849032e15fc2eb5163a2c645a289dd13b110521ae436886aa37717341d781a30b461d9a8dcc125236546de2e0816d0baa46164208885024646128dac5cd075e41b28c3d1870f5946ce2b185c102da41fc0cb51b1898a1aba8d7c73b0e7218228b9c50d0e721b7a3dac7b522e60f3a8d6c5cd0e7a0ed43b651ab81ae132a292c5090a4914862068520a35316fc2768479094d469e74d8e730586397a8d2c12922ad468e2d685c10ff6210443a83cf0bb21b1c3a751a18c3e1a3a8cfceab078e3a428cec13920d9466e2848520a333212c424519782020c0a83fd07f028d026e091915681330264005809aa32b1cf41d1519386820f428c8c52f0bad463e16d83d0a31b1cd41c8874ca31715e40af51898d421d5a8a3c5c5228d461e4428840a30b1eb40cb51838b9e0eac8c0c1390345451e2eb8841110a1eb44419146a2ff01cc8bec07f2125450e2bc9142a29717148a550a1826e42828bdc17b019e06823f4c8070fd145e68379177879a45d642491739096200a8aac5c90ae245528b8c84122df2214441516d82fa173c8398385026604e4183516b8232062a8b4c5c50dee1d528b3c3b1027241ca8b2c5630bad458e44188850ff60f328a5c5ad226e452c43b852d10f2210c2eb51618dee452a8afc1170222009a8aec5c90b7217828add0890e99456643c8876a2af171c0b68196a2ab16e43ba85e0905b111c416915390f220528a8d08920dd20be437882ea29f14142ad8519229b423c837514b8b8a1cc489b8755229321dc43c8886a28f065c29d875487531cf437e85cd0ee20ea43b35145825a057a844d08910ed450e098815ea283212c3da513f879a44f63d6913b910a1fea89cc1310e0e0cd289bc7310e991a5e2e48696a26b15ac39341c1807a0702899c5690b7a148a898c5bb081a148a3e1c06b0f8621c43c4512f8cee1ab288ac73d0e0e1d9a324c1b5225e0c9c2ab8649222944be0da81e9212f1bfc84b41058bfe180c0828308a1e71904879512d815e1692895c5750aad44a63388260a24f0f941d151258af21bf439450db8372436a891c66b0561448633482c5014a095288fc641044e438288ec05b0aad1fd642e87f4a23718ec3565119814a0b0412a51178aea197c394511580c607aa889c11f222316f40c6510f8156098a886c7cd0f71442e0dc86d9060d44260dc86dd060d441e3e387b8838b06ac0e25105837217c418351038c6e1952880c3db05e543fe2178026817f028c05f50fd87ee144c20450fb8356186c0df50f9813e02da87bc5690aad425e32485568e5b011c84b47258e4a1514396485590da215287ac66b0d1d05fe0c0817f004d43ce02e81ee8f2b21cc3ca50f1873e0eea877c5ff0d591de63bc80088ef71dec00450ed8c561a3a875c6790b49419e0d990668fbb129424e85a48f5721c43ee478782961e1c3d550e98b3e12aa3efc7df10da1f420e8c1b30c4a0742873c62b21cb06cc0e8442587f21092871c0630aad438602e81eaa1bf079c0f480150bee099a86ec62f039b06cc0e650db820242da3e3c8710f851dfe0d980490c620742321c77f0f8d131e1fd805f098e190c21a50d98d1a435e336866f0b4943560c285a4a1a7182401381e50c12009c38490d182760ce20e9c1b30c5e1b640e9800f060d1f163e287cf90e61f3a42dc21d036643440e785ed0bde216a868c00b001a07ac2fb8262a19f19c413150cd836600340e950cb82ee0e12864c1b303a51fae3ee88710fd5431e3e68792a18b0fe402486310841430e1fc80490c62108a860c1b30c4a07323e6c8710f9942fe338869090b707ac00a8262895f151c19c44a9895e164c254418fa126063a343c687017e216c3ccc83f0f3142f62b490bb8b7a149285cc797101b21b440650b78db20c220e5c1b3039542d60d980490c62073a3ddc86d0f7542ce33d80b104c942c633b82628d2f16d42b385de8d271a4c2f78696a15f06bc02882c103b9038e44287ac81c3038400a80e2a15b06e40b98177061142ae027863703b942a605885a4a14f02b42d250a5815619c413350a38b9215bc27d85dea143034c267509f8b9214242b38556a13b07fc0f98d20899f05c40d0445b8b96133a225c45b0896155a641c6770d5d32066408c830aad426e33c82628e830e2439fc7410e7e182284cc17b004d11c6216842f03dd11ae238854308d5425e1fc851f0c5a109284ac1b30c62074a339c6750ce6169223fc47f0b4a19cc268509382e605d401350918aee058a847c843211b21e4416508b82f602ca844c879108520a624084d08f0b1e1441445358a7614d43aa50878b9610ac23c84e90995133e21584cea10b1cf43b450838e7a1b7418450819a5234e41018d428d6719dc13346b18d6617dc358507f8f5a22143d3507d8e0e0efa83dc35520f315e40b150778eaa41d63da884b11190e0e12f826302ee19e40b2c67b0b49056e0b2854702b50dd61ba80af04c90e061c185a3070141ce0be81a2a0e30fdc27384e5080d41be2e0855b0b52175a836c171034541ae0948196a0d3180c2f79067808a074a832c101060d418e0d581c09b3b367401a802f19f136766ce802b1a3d) (ReplayFast.packedGroup 6 0x454e22091530929497e07f81a0a4bb16e48eb525b8266009a92cc7310ea9495e0d0817d077549562b185daa4a715d432f9127a24e11b23f6c7950fd9494629e88890eb5493e3268728a49b18b4210524b88f21322924c6a30979491e2b892458b72177a921c475097149063089062a47f17548478518a47b04cc083523b8c8a07ba8f9c6730d5d20de3c18836a37b1c1c3b350d183c243428dbc67f0d9542560249094a29f038c42085daa25311d425b51278aa21ca288cc0470841437e23c84caa1571a843ac509d8d3e12da442c731231121e63be879690e71c043944871807e010c291486f80b2155a20cc4192335149e084852690db04d401348658ad61c4c22f919a90bb136433f8495096e208440d41138ada044a42cc5c123791eb62e087ac870706dc1c148518dee47ca427c563236d212e2d4914e88ff172c23f41c18c3a070241fc1b721bd20f60db9128907706b488c42a5854a449a41cc1fd2139201e10290aa8333171c0cc45db8b82176a17dc1b105f50bf60d882fc83bb06b40ee4255835e095212bc1af04ad094e0d78252880f0fdc203440987ee1022205c3f7081506fe0d581be8973170c25c45198a0a146228ac5050a2917662e085d88eab17143aa41958b8e06520cdc5c703351d5e2e287568eb717143ad44bf8b8612fa25ec5c3097912de2e184b68977170c25d41c38356070a0dec1ab03791fce40387f2906b212c41a4819909620623bec86d0ef91e36436878c8ef721cc3bd480b90e6202a40fc865103d14f6437853c81f721bc07d47cb90de1f2a3c0c8790f01207643c881c8fab21e43ea47a1910a1e823f7c8850fdd1f5e44287d68ff31fe442c48118ff220423cfc83f0f3d1e3e41f878e8f4b21743d245eb90e217aa3bcc8710ef117ae42785ea906f21442f5458d9076163241ac83d0b191e8641b858c8f0320e42c6453d906a14f207dc7a101f500263c080088efb1df400452398e6e05b483b41df835a077a2e9c5c10ba5065e2e381968bab17042ea5237803a0c22290c5690b76148290cc171025a068a3acc5c50eb1471e2e491c6a41315dc904514386aa450a8cbc1b9232d44ce2849132a1e706d48795121835e4482887c1b7221d43860da90e0a143173c85044cf8b9e133a852c1b7214942de0dc90b688e306d423851eb8c8a320a84dc1b7213542162e690849053172c41450838372420a359c1b70d6510761fc841c88470fe421146df8a1a1b7a1bac1b706e9041e2878106839f06cc0e741ed836a07b20f7c1b503dd097e0db825e8bc717242f145e18b9217822efc5c90bbd07ae0da81ea83d306d40f441e7836a079a294c5090a51148e28485228a4f1424293448587fa121220fc3f9083d10861fc84208997172c26545e58b92179221ac3fb0869099e0db826684c306dc1304265836e0992131c1b704c513362e584cc8993172c26444d18b9613423b6c5cd0ed91d962e687648ed317343b4430983720c22185c1b906150c1e0dc8306860706e4181430583720c12832c1b920c941ee098907a834f173c0d341a18b9e06820d1c5cf034506962e781a48ecf17343b3476b8b9a1daa8b9c56f24310ec61d891ea8e071c0c8b9511f836a447a859c1b72165216e14a885aa46b009c8af812b02b948ce02184a6a4630e340c6522f821206220d4c5cf035141b62e7906ca45b16fc0c4522b89ca19fc82a5229885613c4237522788ea1252912c03f012e488e00b811ea443158c3c3906ea43f11e425547878f0e21328d9c123236546762e683b7233948762de811d0311486e2e5842b0aad044e0af8163022647528bdc5cf22f5114e2298556a43317242db84f50bbd454e8a9881ca42f189433040d3819e034c0135215825a41ca2ebc5c10bad484e2e38123032d484626d9202a41f44ec1e8520da2760f2a905c7fb079d205e4378816828747140a147a98f5221bc3ff83cca41304b4045815c910722142e288830ea9481e39b9168a28f451c902c52f0a5a41da8d5c5cf085613c48d545178a0a145a8efc5c723bd480e2138444a4030cfc17083d0a3ff1bf43934783801220fc3c151658b8e4592858c1b7216147f60918146a22b173488a51fb8432349a835c5c720d5433e6b28d2503f234ca410c885104105360db90ce8287053429781428a43142429051318a1244c28fcc84d100a0f4a431c86510c547de2a385550e4d47d616b83d0a1033d8410c9080a3e7075c18a51f1859a47be44587d990ca1f6289fc5c7227d44f609183cd227a455a8f6d1590ff941de2e29076a3d7173c09c817d035147a623c85a4a3cf11442ab51c98b8216b439891c886671a7c7604331866215541995077a0ee065a8f2c119026215b40af51e38b2a165c1c251678b9e459a8f0c391079944561d99114a3bf065c8eed13d07a1476e89d83cea303165c2c79180a3b3022c84851d7a12606228eac07f00e6009a8e9c5cf02e2068485080cf01d2457c0ae50bd8a1242f23f8c8790fe11f8e44287e2a2d716f48b5517fa2fe056a419c885106614f28e8c7030e0a18228e7d17507a142ee28490baa39b162c8b44805900e20128e5c88b104f219441351c98eaa45c42eb50738b9e0ed483951898b8a46228c8c3a5073a0fa28c1c1712305174e2b084e70ba5461639891689093173c1d390728f5b1fec401888510961eb44249191032d)) (q (ReplayFast.packedGroup 6 0x82c0ff82171a29346668c821103f234a29edd3f127e63f4a68cd3db1a314fce791828b1ba54fc69f88f3b050237929f8c27f050a369a9f7cd0f1cd607dc72a53e9807e025a786cf0d1e2a371c1458fac9e1b3c3413c82731b4d3c369f48f3a9b3f367c79982751bb9367e13c82731b3d36fe7d28dbf05163c329f6cd8f0516396a784d3ed1e1236ec13b8d989e1309f478453ed9bc23cdc13a8fa8a7d74fac13c828b1e214fae6e182731b45267e4cf84e709ca263a4cfc99309ba267a91fc55b247d4fa66f282751f594f9e6bd82731aed3c261478f08a7cb3c8c6d382891ea94f8e1268e88a7c33ec47ed826f1bd54f7e5ae824d17514f7633b8260a7b7081477a53d9845e072a9ebc62b20cd4f5631581cca7a716d42b385e0a7a313944db53cf897615ec2ea47058ed21dac38291aea79b16ac2ea53cb8b5613942ea53c981b6036401353c7836a06cc12153c5808a14a29e1c0450092148a9e0c5fb0c021aba9dfc5ef0d5d4ef60f787050c8a1db29ddc5bd23354c5698a85d6a77316b42d58bcea5f34ee434092f8a7732f3c3418b34a6834d0442153b78b5a17529dac7a5021d4ece0bb818ca763161c25b53af9116209c62d53ad860a1b7436d8766a75716542cb8386a753425c0f751318ad244c29b4c5bd26d14e9e15b82bf1d094e9615d8e6e832316f408e8190a7471a942138475252d4e860b8818c81a74ddc069539f8c3e090a888d0932221034e0699099a6ee069c0d2813721314e762de939b82e206229ccc17502e64e5e0408075004d061e0c3859703214e5639a874ca72705c40c3539189ee03da9c7c5630bad4e361ce83eea717035c07a53898ff21f029c3c5bf03154e1626f8882a7071cdc441538182fa06929bfc5470aa611b28c3d18720d54df61418f0aa6f71bdc8e452f5a5ea101a91ec17924794de60998848a6ef04cc836537582e2062a9b9c4c50a014dc623a84baa4b71a7c3ac509d826e496a62dc4e308ea109c84e45e38b6e178a3b9c77326e12e1662d86a317094dc694785e1237715142a391baa51f165c2ca83af251e4dbe1d78766a6db15bc27d85e48bc713e42f1536b8cfe1cd43a75317a62e06529b4c177073a062a41ac83510fd4d9e07284f301b94d961268fb0a6c71cec3b653618f761e5a9afc6850e9d4d7615490a505654d6e9ad935f26ba3e541458db6a6bf09ac140827f1b754d7613982751b954d6e9ad8f191b2a09e4782535ba6b6364c1428f08a6b709bc1368d98a6b303f409e52238016488a9abc04526ab18bc8645353801a007408f53518186065283fc12320fe484a9a7c047084949462139250a69b15f42eb534b8dee4d263ac91710ba911862d78518889f118422785568c7f18fc31e8556a68f16a428c534589c620b29a1c55b0abe157453d5341903a125a99fcbc7258e2f4299ec4e511054cee37b88839106175299cc5cf0b9a0f0a99bc125028d4cd6080811ea667100428b5331a3321752997c6db20c94cb636c9064a1370e1484d8380a6570034131532984b618223f4c7e9111d1f6e21e8ed88f9f1f3c3ed5327871a062a992c12910b20f32899c17725fd105620a811d2265220e4418840a64719040f75321a2b21eba98fc00d0125207e2ae881ea63b45643a6531b8156009a98cc4e7168943b633890eca62f4a0c25e5315a4f22102989c3fd0b494c461ff84a6a61f16a42ea5187a30e41ba986d0750eb14c2e31d91aea61346bc3b2530782da2104071906aa60b19ec0588262a60705b40cc51cd8fce1f948a0888923994c060b68737228d47fe3b891fea5ff1cf41c2482b905645bc44252fda172101a97dc2091f954be633f8b2ca5ef101c0e292f590221f02979c6a90d4e1822978c17b01b20682977c69f0e624bb68b78756a5d710d42ab5239825248e2974c7350f41220609491850dee14f444447f38fe62202973c47d09594b968cc85d6a5c704bc04a52e18e7a1db20b0c10902c14b7e0988162a5bb10ac26452db825e057296cc87f25af46642ec52d58116056a969c4750f414b4637d86dea59f15142aa815ca59b15540af52cb8b4212aa964c42722514b1e2d4855b09c2100493052c581aa009a961c5bf235211e4960c4230c5212aa95fc35d257b02240ad52bb825a45ec850915ea5731bf43b252b78112058a95ac65d0c114ace3188424a5633b6c73481f91ca54abe2aa8162a55b209c42352ab825a058a954c4d722514a9e0979234a54b1a7c3ad85370979474e09691d2a54719ac34852a1876e068a94fc82711161d6294ec63b0d5d20b620085af105a145a94dd08d245e145a94cc5c5024a1bdc9285297896e4a568e5875aa527036c26752918b720632947c5550345110e40b8442a51b167c25644138ad21bac209919aa517197c32e8420a5130ed4943c73d0ecd4a16288840124de4132941c8270f654a06398875a902745bc409527f88f6182293ec5870eb549ee2c58754a4f3038c8b791cda39a41aa93bc17d035149d601f8092a16302ac858526ba4d645a2939c42b099549c623e84a6a4df010c20f526d8c4e1a3a436c13b10d949ae4469269a282066a933c0e31082175a847d08f0a29475e2df91d6a45302349145265a2e2175a914c5750cbe48a2418c517211a210c2eb481f8802145c24a881f1061498e25e91cb0ead498628b908d108617523c2c78510cd) (ReplayFast.packedGroup 6 0x1a8ca7c87850d9d53e63519370a9ef47b41e751dda3ba066aa7ac2e105be2b9aa79c115023a009aa78c67f0e9553be0db925ca9db05d40c654eb87f6142c2ab54e98d061b3aa73d3f30ada4934a6752a78a8e4a9aa72c43109f9538e80790170926375a083c12b020d4b362a292cca9c304bc03254df8b2a168c0c454dd9aba40f41088f3ea9b705d424080b2a9b306e40da8336a9af152c2868309066d3ff623784690c4610927dbcfb71ffa0d8c8174a1589ca136450a40718a0a16bc3c0406f80de000403851cb8d3e1d648e59370a5d305b49745401a7e6533ca00924ca9ab04c4044835102c5534e097807b02b9534603f807324b9533e08c90baa4e713c493954cd8ade13bc2ef54cb8d3e1364367548589e6177c2a18547099616840d053338b5e4cca9b5c5b326d54d162ae9344a4d704a4935482d8aba20b2a10c671290948fe1379420988b137c62250ab8dee42aa283c5a9247d03ee28380faa97b1734a5e52b58c5a4ad2a0bc061282d4d6602a9358a7b301049ec54c98156097a938c5bf24e14a8609c92a0838306ac0e054c78db617fc2fc86af0dba1db2930c55b0b524982424c12d109153162dc90a2a8fb159ca3e53b18d3e4ec43ab54c38ba6139c42394c190c61b4a87bc50921ed1e8626d8427096d14ce07185c70e6a455c0b685330f41217623a85b310b952fe096816322f64752a5ec50b07f615e437e8556a9770e449b554b781ea03bc04684fca95f158c2af89a0a94f529c0bb839d297252bc1fc93f30c0a17cc37694a522aa52daa5cc5bf031952de00985f321ca180434694b7120e25644b2894d11d625a44b093b90ab6139416e85d5108e218ca1586a1124552de17482b2a95f0e740bb83f927e618142f986ed22aa022495e9253021206342df8959129a25849638948a92b0e84a4a4919a95e2464341899aa96b022433054a18c0217cc34794a0a94f529c13483f927e625044ac896507261cd44b285b10c0217cc8aa868f12c2528497c855b129a1d3c2729331a66221faa53c9070c0217cca5a868d05d20e841fc85bf23524e84a5354b58c020084a59c2e90742099c15754b18ad64eeaa57c67f0d02243aa50c5bf2941527e8ac8748a7e716f49f950cf8ace16d48cd491b87fa18041fd85fb09e6527a489c9130d3e246a7a7cf4f219e08141088f00a95b0d6c37e8771062552ae27c84a6a9531d0c2d254a78026180401085f30036099c07282a901de022487254a586b615e48ff54a38e6e1cc44bf54a187f20ff4256549f8d5a1322a4ec4f7094d526e35684d0a92308bc0e74f8b8d461a7c49a4f4f9aca3e2c0fb8f4e90733464a4888391dfa08246974dbfa6fe42426cfcd9f1b7d52663aa94978a76065aa4ac2e907e5524e0dd8f09051a4faa1bdc37b0b490aae9fc82aaa9131c1ca4453f38ada4fcaa48cd191a863c7c0fb8f60a91f15ac2de8522a91b15ac291548b8af2142c1fd8701291304c42ab548786b6462aa42c2990d21520e86482e521c9261e4c28401130d52064ce899708022692a3fd4150d1a19b43b2547d8b6a148a95ac51f08451d4632c92b48e971d2c2be8750a8571a0436749d98b7250aa4e8c9d901962742a3bc57d0b16459265ac7b7111e1d5a654c00b001a0392498c93112661822650c25f04c20034a3b4c718846129a635c1b9036e0e22403c1ad100d31a66358ca1195208146344c6b996a31ac0fc8c70996b07dc1088cb4a8f721641e854798b564c02a3bc5ef039d47e68fc906e997732ec13a8c86a8eb19040f45465806a5192a39c01504c551c631282370082073aa2fc22b28bd51be035946d8f1e1efaa35c5f70d2151a62e685c90eed501623a87312809519e01a809f28cb51240e25463806e43e2a30c6d501f20beaa2fc64100ae07b2a2ec66704a9516e34f8b7ea8b319140f4545780ba079aa2ac03f0129514e02b81eaa8a3015c0f3544f8c8207aa91cc6f72471513621b84fca20f441ca1b544b8b5a4c02a24c7bf0f3202daa23c3bf066950d60279434a88b17bc1335443844a015ca20c64503d550fe2e685cf077d50f602781dea877014c07254398cd20952a1bc051058e50d631c81dca8671a24304530f81561aca3e7c55b261d0b8e05282b70f9e0b8aa18c5cb0b9a1ac2a17c64521c106f601a81bca85b02ac02e80e4a85715cc2f043138af21caa188c3130a760c42a14c5750af2025a9acc14f26b102e601b8407217202e2a13c02f20c550963388299221d46c633586452361508e01a90628f9f1f3c12a542181460ad412a541f8ae6471aa0ec6a50ead506e21384db0971506635184df0975505e2aa87650ece191419681ee988713946214c4589b213746224c4389be139c62154158cd61a32a09c055029e4fa2a08c45f0c46010c21151278aea449aa07c61f0c4e1c8aa06c56109b61752054c0ff0152009aa05c561276d50262b085daa80f1cdc8c4540589be1a7ca01875b0a5a14dc2ea92ad096d500e445888d104e466425b852b0ba94a7e34f8c5b0dee4a7aa00c56d00fe046c0ae53ff82324ff62de8188a7f7158427388829e33372c78c828f1f9d4fe61598260a7ef010c311845f08414fd6338862b053a1a42773ceeb1d361b1477353f38232148a9f8c267055134869f88f2b1dfa080469053f1a7e207d41068d2ea7e3352c0fb8f6e9a53218c4234d199a32))) (q (q (ReplayFast.packedGroup 6 0x404aa356498ea20922b23c62520cd59168e28144ac87189c37650d38602434ab20c7310e9d581e1ca9606ac7f0cfc1e8563d8196066ab1ad1992b6149a6934941ca64b158c1a09324a4d3223406592688f4f1e9c8e180e3108a58d225cd2ad097158ee1a18850ac731a84a3b8757111a58de8cc91412c6b4e3c2bf9212a0ef158c09186f7262a51dc2bf9076ac671bdc83b55038ac6540ab18c84122de221452052d7a5ae2232b17c123033558b62b195b0ac5716a45e55629a6022f92b13c47d01654c4e2859312ac4b16b43a75623a126169289bc5ad226d56560bb9594ac431cd4b0fc5ad2b62203e844874e8f4b1e9440745158b521452ae7c7350d02573a8f4c5cb23d1106e20d8522ac3b40bc3a39054ac3715440325311a622145ab0cc80b10a5585e12682d51f3d58563a4867f13dd584e2df868b056618c425644e988f213a496e56118afe17529e7c707075a1daa7a3c7b301c6209c42093ce8887136c221940c9ac335847a381f71f091e1626e8784ac1f030caed55318b5654c2957c545255d209604682e72721160e2718c5b0d3e11d42138825252e160c29e478585aa1e12b06c17718d5582ea62960aabfb57f475a4a8588022a12b05c4f92972168496052b5808e4ad2b04c1e100c9581e16f83ceac0b0a3c74c560390064664a0455f989ce57e2b00c7ad079d57fe27385daabfb3a741e38ec4abf72f449638bdeabf32104a04524da0fe47f42bf9500906f148c92685248807100c41b55f7884e502442092a990424aa2972d2e5100557d602281caa58713b496155f39a26396c0fb8e70abe303bc07b84f101c947d640291f4abdf04a40cd55ed95fa0b5c5aa55eb880a20daaf4cd290da1579e77187611d91467e8cf8eb6abcb06e40db8380abc70114a8555e18c52189c8cd55df89ba1e1621380cb0d461e1298bc4dd084e032c98b55dd8c521a3a86fc4ed21bd576e17380eea2ff17dc3474c718b7e48b40ad917f0b4201fc2fa8c708fe705b439a87f2abb305dcaec517fa2fe48b21bac67106e957661ce94b8abaf4be477652338b7e16849199092abab16840c647f3849a0e4c34083690fe61d3aae9c6030d1d4c5e3519316aba31dfc2565249884e4922ae7c3930e9d447602f911cab9b21fc8cc85d2a2cb16b48b255038b5a540aae5c12302522982ae4c59507114b0696084a6ab8f0b6c4f2532381120b9c0b18249047e04bc99151df8252477a434c4f90d2d17ae2f58868ab8b17cc01355c388f213b4255557d8b6619fcabe55c18c3a0712adfc2df07a556f624a95850e911ed63da8196a593135496455bb85b626ba96dd3ff0ada04649f9817502e6106c01391d525b543fe206856921fe01dc234518d8b624632adcc7ad2b6f0b6c1e755b589d6177a221c443108956ce0bb94b8ab6316b42eb47858da21e1425e55af85b6477aad6c2df285556ae2d9874f0b0e1252263c4c70aad56a617083d2ab4f4acc236524389ae490aad2d3f329ce0464021815aab470e444f455a18e0e0ecc970559b8aee046420a94d327e60fe4acd559f83ae2e1a8f6d1ed079556761cf81869ffb10ac2788ffcab37424c9ff535f8b660e549af51efa3de0b2aaccc6430f2d565e16f94e8890b19ec24251dd8252030c8ee5595873e062aac9c5b929f9564618d855693b719fc34189daa37f159c8df50ff87f643faac7c2f11d3156363ca878aa93f0b6c1e891df0ffa162ca4f558baa6a0acaac4c7070ec9561e3c087aeab0b0ffc37090cea1531cc439a8c0e870742a41c1513f825244faac1c47500e1547e2d9951e900f201c02787c2ab030b6c1708af2aaff16cc1ca86852afb0f3489f88778ffa162c43b557b89e2116aabcc2db16b955de26c80cb29f155d635995592ae705d42d2557185ce0aa2ab7c0f7098a03baab6c2670559552e2f6954aa953181430083fd295155ae1fe848122bd43ce11f90f30491526e2fd83fb0c020ff4a4d5569a5f23b92959c0492565163629e858caacf011487255658bde17c43a1556382020c22809cfc720221afc80955618862155aaafc1e703d2018484b555d8ace46fc926947caab711644388420aab302c413350f7885e43daaabc67104c955560d981b70551434e0dc82ff21a553061d0869290fb530443e5445a88a4392aa9c101066955460bb873d070d553e314866f0d195536338868caa9717dc34655498ce2099aaa3c045023d55163a3905aaa8715142a38334aa8317fc133553f80a60242a9ec3ad237954ee7588e4102823442a9cc2a30d2504d61988339026a0c22a9bc2412a1a09222a0c5410b4914a631386290a5154d62f885ff0d1954ce16a8b5ca5d3171c974553188ea135c352952fa8061d62a96c4d7279954ae31590c8a58b0344962552984b20e1aa85c62f21c942f685e950aaa4f10c426855258b7a1692a91c4e1136954861d08186aa3f1cd4a8f44af8a8a12ba004d3b50011547e1c9935eaa3b030c939551ba5764822a8cc0d7099d545e3988882aa2b18a49a7508f89c2100484785d4899b1334268842b0a05544e3139511a82a4d8c346550f8b9a1cf48548386aa1b015c0f7550ba18a14a2a67c56d299d54261268368aa0f16ac9c7434b86960bac8c855058ac616aca81d1fd2a0347149c754ff90e205724e7c2e1139d53f60bb839f031944f61c8913c8e970f2c8f6874aa9f7) (ReplayFast.packedGroup 6 0x175ab98c019003e037ab97cab507222a9ab96c50d06115cae1c88ba68883125435b8440ae5304b4267545582620ce40b1815f00ae5152b93c12d03415c962cd80b2ae473f547ec86b71fad5c7646788d12e3952262e6948891ab05c446b88d521255c86097886eae3f5c7c7254f0584fa3c128bfc5ed22fd5c7e73982751af95c76097925cae3704c409683b8ae335a349ee8764889718f431f844b2e2f15ac211512b8cc21c04895525f825a058ca5f80e724bd5c5608c8186aa8b551482f4ef9841a080477c52f7807a4bdab89c23121815c460809065074a0c22a94c02702fe54a2841c3ad0e0e44e484187668fd759dc31094a482a701cc045815325d50d261a487eb05f55866b0c86548473055411c438382ee0ddc1c1553f85424f6211cc03f0472039ca9f46498c92557ab87c617051e508ab32c82122de5994894570d869e1c0419a570b82620cd2adac5b72b695c261a69190ae0f13942ec57058bda1904b81c6ed0e5158d6b1a887eae03089ca2747f1910e1fc480456ff8ac21384a8f96fda1124f32b7dd637111a501aa84c16d22c93386670955f1efd402639a83932a113f0e7e1900907ae0f547e550099f8640241f08fda9f870f8c1ec83e51f855be6352847528065072b7bd2e5079d17ae2f586e6adeb45d48c756f38a6e12fab78d4970ff55bbe03181eaaddb15c48ae51e18b5a158c97291e0add70d7488b56e9a34a1cd41c896e781c6468ab72c76f13b14d362b99244a4f71fec9a687ad22de14b493d56e387764862848c13920d901ee097807b2121458e1a09162adc344ec9035205a40a598442056dfa92e482ab6ed1592c81110e2b08427088520de4388836aabb16d4438955cadb7187c392409980ae119404c9455231604c4a2f56d98dfa1daab6bc7610d614fae3118422a76b122c21d8406a74b187c92bc2690d1d441e13486908c930c943244f098bee19826ffc3631cf5102e1f18e9c8387441c0e142bfa4ae0f020d5c1ab1d364e9470641ab83560afc1638e5e8357380415e8dfe816b3c249f5829104f6364a004c513035618641fb93b5038a002405a840b021d4ed628993b50f790bee36a82faa8db00c4a36806a814b029489080cd0f3e1f4ab6ac1dd000a0952b69cec51d9e0f5c74e51e18682478299bc341266d5b4606595eea26303dc07a818d030e020c03b80a8a1ff13dc20a9131081a49c408a90ff29e5582e1d093a090d321a4b0556cf90825b368b79406ad9719fc16d94faad6f4234b5b56c9825a058ca5f80e92ab705e40d0548589e65212971c15f25c6056a316d4cf27e618b408c85bd0ada056caad8696a6d315b4acd92db2801472e08c93688f4b13648e5440b8f4a102ab63cd59087a40a2b62c6bf0d8a4182b60c00d2d815b0e34f927cad8302acb28546da8da07029a0c47509ae19fc9a085d883530ed40be9287210a155485881a8ad7f008400f80152221439e87382af03955af616c8f5cad7704b48da55c58366571487256b997322d74a7fc1d716093fb695e808920ce08fa360c6c11fde1af47f646c18d821afc828411b8ada046ca7f46d98db20c12b5bd22f26655ad60b6812903295aceaec85bd0a12173c0b890a1274248b4a7983a1019e11f4845968d0b495ac602696af805601aab56d35d008a439c87282af0bde3c6605582669b333c646cc44458a5e14e422256ab877641b2b11c15b02c6045c2a6854f025e588ab54c5cf02e24c4ab53c117030d49f6410916f24f95a96398875720ea484ab51c34d23c95a8690c937507aa4512b4fc1d705995a762b885e4ad3715e43935699a91a1bb2b4bc04103a100ce01980b6ad2b014415d81dcad27015c11080969e2f3c5c79581ff1ded3cde0b881a49e333cdc78c827f0502378278ccf371b9e0a2c78c4f37851a0a3c1418dca9b333cdc6cc8d9505223c626ccc2871b313cde7908da3050a3cdab48d09725d55a3e37b8314ad1b19e413046d78dae559437644b790be219c41091990bb2176c2bd852b096d5a2e284850d0dd95a26383876ca4fb12f425d853724f95a1e17f8319004e071c1215685a22a1c1c13386790ec9521606b94850b26165c265855303414a561a691d88a77066c0cc85390a7616242c59295097d5a0e39e8764acf70c7cb3d568182ee444a306c02b0c1a124cb3fc43d080d59f614e952aacf7087c0f35679a5ae42aab3bc35b062559d68ed91848bc315c43b785e0ace719c4887567180ae08940f5566f826259b6380835529b159ae32d8657235d48160b68737240a176ab2bd16f01c6595ab34c69f181d58460cd81990a5e58427a3c7b31e8e209c29584bcaccf16b42ec55598b5a573a20cc6eb0ad610628a7d14f013553e626c94f8a68f156c9a345158ab61452aa7c49d2a9d4cce2ae9332a9a715dca69467b8cf6556294dc5af25354a1621b9284a7471bdc9d1511183224442440c5c5110145b6af2916ca97716cca5d55ddabba129ab32c5370eb5598e36c86ecacc305b48b780e30e6e5262b2fc69f292d597619e83d0acb719148975633825258cab27d2792c9d5966a088043084618b439456578332066c2c58534acab05dc1cf9386a63b162c98e87fca92f038c8b787570eb2162ca4b534d8ff6200c42c916f23324d3429a56538ca6530ab28c2af21ce0aa26ccc2891b31593e42085d8ac9b0094009811eac97)) (q (ReplayFast.packedGroup 6 0x24f217bc561020e04640a9940d108642348ac812d099e030c4208821084e136c25e941b0b0e086c08487a5098e1b8428c82f717b91e9609684cf020e158426d811902a6030ca0688411042506c2c38427097a086c8b791670f4a2f9499d8b9a8f4b459c08387a5257627e43e5d185283a2d3a3d2c967230a24e2263c1d524320eec2bc83550e021ddc393421b84361a8c48f421b825a52f408392bb04350bde28c874d2e562ed210dc6a313b9041e0969487020d054e2d48cae820f075408387d913e9041e096918b067a021c0b88189030e16f41c6810717a645e45d94107825a133c2bc815d00a6021c0838187071a05c40c485bd23160d7406f80ab22860bdc19e84c713ee054c8bc8bde82a70e340339215074616b417989dd05b60f2c3fe89e722b2054c0dd82ad0cfa1d3c39a89e882a70b6c1e587ff0f9627240eb821a820f0bdc096918b06ba15e40ae9143010e133c90c81710b9e48b48bd80e700fe06240c38591020e485437e83a302a617b42fb954b21ca55b2083c96912ce0eec8ea836b020d131e096918b06ba450c26794570af22e3c5a98afb03ae27ac096815d099e05c4916920901d250045d88baf24de2ed426b87a485ef04b48c5835d067a450c04384c71f020bdc4a18945171e2d4c37b953117625d0c4f542f7a432021c8a1812d23160cf41ae84c70ea60eec7c084cf018605c485b922d05ed42de90c9143025a133c2bc815d00a6462c1ae833d02e2173c916920922f601fc9dc8187071a0dac08390b724b61bbc37b94eb1272009a85bc88d111e4664402940d2bda0f2a7c0cbb3172a2c045ac91f517ad131e096918b06ba450c04381d5099e2f545db8b05098e030c5cc86f716ba5ae45f086a523e249623ecc1d5010e2f544ae8961025a462c1ae857902ba450c2678171245a48248e993ff179a2f0c93794572d722f6c20084d51f01131e16b8b5c810f075490c812d099e4a4c06c80870ea6131c3ec896112ba2e648af86f717c21cc492c888722b257241dd8bb7216e2f349af959d1665572609681d50fb2133c06c929312c225748af94868fb3131c0438753025a133c06b80c3243205c4b01918b067a0d6c1ae83bb216e0bde17b86f713cd0bde4f589e713ba27244fb89ef05ae075c3989259110e2224445888f22b21f943ec880526be0c4416483cb13a60bdc125838d2b9256528fac6f723ea4962b01c5792c06131c043812d099e036494985cf0dde1bdca75893922bd580e08c8087025a133c06c92932c06457c4aa855b2392258ab01c9590ab647244b250b782e248b2657c5ad17b914362de81190ada5a82263c12d2cda04b426780d92526173c8a1948b22bd021e263842b0aee04b4267850d01b24a4c90c81710b9e32bc8af914502ba021c04780270a1e041c2ab8649062e1bf43888b6116122e740eb8e70995f04b426780d7113d131e09684cf01ae143444f84c68a1b04b4a5e8968898f04b426780d9252605c48af850d0af2462c263815d0e2a0d74a6781890b7e04b426780d703aa140c949809500864674a2b89f313ea279c4f689dd139227bc0eb84e70f4b10047c0462dac060f42263c12d099e05c42e785790dfa537c0c492b90b22131a286c12d099e035c4fc41d5adca07545f281d5269a134c2dc812d099e030c4b189650a1a2f143168bd70d3e109c25e882711161d5c3ac87370dee2eac8b38b9a8c5b16e409684cf02e24a4c06c915f031114368b994cd179e2f5c23a869f0f4a12ec37b88271736222c8b387570e6e2eaa0ead6e513b2064c0ea89672e3a2554a6787150c5907568aa934d09a65b942b9812d099e030c2868355228641ec8b3811101d227ac4ee82db13f21c0444286a111161f6443182cd0da207543268337216e1ca2286d155269a134c2dc96e502e214345ce8b4f171e5d3444286a111160634431839f2b5a2c9a286c12d099e15ccbab816300a64d340749145032618b48aa85b92dca48640b885cf031a5d64ba6915f06de0dac1cf80ad05e216942a5850d2eb632bc4f582df197b0b6c5924caf997e32f41878caeaeb75c140f7575982e2173c28596a906de52a2babd155269a16e4b7289d90ae604b4267921902e2173c388871d06ba53ac8e9974d22025cf4a2b939b022e05540c6839f039620e457d8b0915d253d43508e9aa73716e49cd571da69a15cc09684cf018659b449c971d02120574074889eaeab1c0419b571d89a61bdc8c2888711164234413971d129e1e9434f894b097a45cc2138946ae3b13ac277894b2666251a316c1190b7215cc316815f228a106cb8e52878dfa4a1aba9c2e907d15d4639187270ea20d7a2f2c5710eea1792944c6fd0ede4a22a5fc35b0af252faba7c04102b547d68fa888eae9b16e42f096e2ae9714bcad857498bda18ec3768722a43715d490d56f98b56135cb7c4fad9f2a0f7c7d6560b8b7e582aba3c3d907ae3e7aba2d2a702c55d0e2df817125760622ba0d2db2b36539ab9fc6a50e6e1d6ab9ec4c50d615cee2df94fcadab16fcaea84aca7574eac9d9567f837206d419850af8c1e59fa41dc17d0e7a0ed41c346398c7219a416196d48bcf1f1c3e690af0bce20ea6b0d73b1df608146b0573b837608446b057399ada417421e904e9b3b00c46ce56f18d425bc48c757378c3e1a32b9ac3912b6d5cce3bb9134a52704bc94941438286) (q (ReplayFast.packedGroup 6 0x7d47e444c189821ac273ec34d25bd2d0e09491cd2d1d21e643c80b6968315ac85d49d7811e0bda0eac9d703a92cfe8aa8b2a93b7136433f87312c821a7c4ead66510e920d641a936a83ab27544ed8b432dca2d14398934d09a64554595941f09e62cfc5a0867f0d3e1d5cb32888b10be209c3679371059e53d406181d493b7275c4ed89d4967716dc2f04a998e620e4473c49db93ae276c59f8a3b8ae2471a4edc9d722aa2cac5a1867f1cfa28ec54c94851682136459286a305b6276c367885f10c220848b79159225252ec29b8b3b25024e041da8b44947739f44eb8b430cfe16cc243869314763bb43b78b45248e13cc2ee8b410d3e597cb52887502ce48c4b204e7d93ae27524edc4d9018653ec59249d7a2aa53148b9869313ae2cac65e89db2b1d39e68ed87569cef19fc8304e75a7864d52735c1b503660902724d0e32d213906380855682cb05941c54e3d9cd6083c7234dbf9b7e3f1c7b681f31e5136fe6df8f1d03f63bea6dfc1f5040e3d7a6c2c1252c7535ee084818686130c2419a413d8036009409e94ea9af31bf42ba966b0e5535d67b7820b1eb134b677c8d2c9a0b13dc2554cf38dfa5b64985876690a716740c6480b807e047a404c047083d18360ac81510aad069e0d381a50aaa168c9b7452183d2515c0f385fb001642621e4c109266d06be1e491750f9d01b68e29336805301b4014827d035e35da18cc5710bbd06be0d7802904fa25546c241af805209f40368d77035e00a413e8d89005209f433e82692e2640220d7c06d0052148418c843d035e00a413e82711afa54fc6794319805209f41388d7d063206bc014827d04d2360c1eb82ec863300a413e806d063200c46bb860d04fa08bc679460d84fa09c46be431980da00a4138827d063235f46bb8637043a35e2290c27d1aed0c660f8802904fa09c4036831919e635f41178d7686330c64429880b0d0642ba18cc6150ca906be33e92148053183473b8d751cfa06bc0368e490cfa09a40148319045a47c218cce870c2a10dc0e581cd001601140208d7b0bda189471e8d0509263a04289803b10121eac7438521040a39740f6830d0632518473a452195fe1484581460d9aea06bc0368e4904d20cf430681cb039a011402086251c7a34146df8e8104320504517460d80da392433e802900da39243068e79050e39cc6ba822f035e0cf4929460d83e235d473e861500da392433e82690c1a5c4ca9f821d1a0a4cec6bd403b807643f26bac06d1c9225561349094835f01b47248269035e425473e41af80da39240d7860d12aa08b41188e811a0a10f41ff8d75278a35ea4aac60d00da392413489552e263a024aac06d1c9209a4afa81af1a0a01b47248269216a39f421e8e3d1af6124c0e590dd1d0e144c4aa41df809e18dc10281de92ab2f045de85bb12a935d671e8d051cee056c0a08a4e8c1b19f48f841af8cfa06bc8f841d38082072a0d7c06d1c9203e613493d880db09dc1478d7a805309a486e935726aa07c40148049008235d48c595ed2e260874116860d1d06390476a92751dca54ec73681af01460fdc31b804f00da1e243e38779287a03e418681d31d45183613e8e3d1cfa3a0473b8e5d087a18340a0804f10221e440364d7583e209a46ba90091b1636146799713043a08b430a8d891af235fc21e804f028201b43c5880b0d06101a90ad2151b0235ec13d8d8aabdb344413e8d04a9230104a4850adaac642b40c455c98aa21c8aab6d56d1c920a2c73c556d84f209d4727541bae261c92a00c5ff0dd94f1613490670c1618ac1349713005601140e581f1043a4cec13e8ee524ea39b431b804f0caa215c3c7806aa6773a0c7408e7d1cba183421e86372c314a4e1168724a4eb3b9421e8ed4a4c73a0413c8ebca42b485474182791d7d4856148827d1cf1482e9058d7b04d635da905c28104de3922904d1f123eb09a434951f1a012462e8c5828904fa39ca8c5ce8304de3a62804cd7d1b1609c46bd4f8181120bda29ac8870f5e1cdc29a9156995f109c10d4959a4ea06224aac0492789251e84e85568fb30d3438383388f4b59841c8920a85ef15e417b44bd85d6075604480ee820f0754083808712c2257495d89f484371a949314087820e086c8c58087128e2562043d18b020e021c48f87d8810f462c3d2919d242a402425e81070232021c09684cf01863e044a189552e62476449c893f06ba23a465784df0f9d462e3d290b7825a52f27c0c10702324aec4f984bd09be1e948ce81072576279c90a89e920123e04084812d099e030c3e78843211a4d1c37086fd195e5bac4e44caf909a201442087e30fae0b5c0eb833f07960b241b183108f4b1e9465750098f4a04b48da8cae9f03041c4a18945257627aa657c10712d2259c95d89f892b34aec4f647d9a57627723d2c4bd09be1e923e5c5872de51e9625e821b025a133c06187a50f9e210493e86a513ba247c491951b16a91e96083811912b2255495d89f2898f1f3cb618840897b041c04384bc8437041c043821b097b25444a792bb13e10bde1ae81628437041c08c8153021204b426780c3281a21043f7882122de506c2c48587043621248da82f717ca50745af42f7a3061f2cafd8bad16c2582c8048b36843704b426780c3020e04640a9940d1082208421384db097a45bc2e7821b05ee25a44b291852916) (ReplayFast.packedGroup 6 0x2254038836112a21cdc45c89891182158c46588d7043625b437b88d713121d4c4a880130036235426d89850b564e1226dc5cf0a1616fca54421b93121cdc09c91cd0aea260c21384db099e030c10d892a919722d403888b911d6230245cc8cb127a22e44669183124922e645c89a30dee158c39b8951270a16b44b249a39196225449749738b66269a49ec8b911d705b490987b7111e4d544a848b9919622d445c48cb916a228c45e87530bf6180435a802112a2225400d88eb01ca1a94475860106c200841338e851c1a093406593a711960ba474d48eb8d4a25cc4758125127925ce1d58ecc91d71a941b08605004a17ec00d830b03de23ac4b98eb31d4a0c3c737497392e61cdcb7c896f2c165282475c359127a1bdcb9f88890fca58ec47549a19b9a3c6c785826f1b3525c67be830f200d22d645a88a291bf060c86a48c5a5ae481a461c7712db122d6038918b1289225603891551289110e34f885c86671edc44787b3104e4a92038c333117a225403884430b92522c4ba489580e2110c46288b506662254b7292391359225618685710b9204f437e9239119101c622188c5116a0ccc4a880710ae2237c46191c71129237e1c886010be6121c23a85b30d1a276ca5d867f119221d43b78cef25d101c6221895100e20e442e4948b07f24fccb72897112ee16c44ed88a7283e25ba038c443118a22d44a880711146507c4a640718e6a05b42e1847511be01c43d7906a91bf0e441fc89d90ede4fcc2d989db1349110e2218960918b110c199836111be23144cbc5710b9e142c2dc817122ba1dbca544993867e56a246fc5cf291642dc1e283612dc522d64a8844311be0ccc45a85c929160f141b086010bf65b9447286ab077a1a7c7664523a2e21f3a221c52311a2148c2218993132e25a4a5e812122ae038c420906f07f24fcc4d1499792a2137c90249938e6a16b44c988d102da451c4b44993a97a0484468839111bb1cd4b7391568887148c1998951116a23742d6844302da21040718199019622e246ec333118d148e1998523216e22f2291c33306c2254430086050a461cd43a1808711925aa42df88c32df222e2291c5cf06660d843008605135a231c3a1948b12ea481c44691990a46169cb54452392a2110e26f85d886674c2c4a88965088625a439a83330a46048c0b6926922ca24ba291c73511be158c9b895b086672594985895112d20e4419984d58b66276a199c50b12ca0d8498585c912a216e4a5481670ae2110c4b4839107f218042fd84d5112e237429186ab03060cca44bc69f2d4913562d884d524be236a26ac571238e16c492f88968887181498583610c0225943a1839112a25aa42d385b90b7a16fc26a89a9134a26748f08977239a15d44cb948122f24b1c0a0844289ab2544985860506c218044b287432d5216f42dc85bf07221cd49e289a11332458c4b991cd0aea264c213840109aa24bc39a836112a20fe430080210bf61a9410d86b504ce2a6415b8fb2a78b18141b086010e865aa42de85b9295e56c4420916f26a94dc6420916f283a23323edc7db1dd14d5639b869f0ead4cee4d48977027248c2985c965261605b48b2931312c14c2e98588d0a63305b48c3530ba616467449e530ba6264c2c4b253138ae21dbc8ae530ba3c22582940c73d24c717242dc8177262548c63809230a4bf0e44b3087a502da21d4b5286bb2c81494e37e93c1235948fe2e7817d262548c62e4857129d5484611b9696816b524c05a43ed875e0fb28e6c7010b9e04e4a75518b86b6529a87ec58f0b2218fa86ec561242137366e6828104ea3e5a6e6cdcd04d636f2857cc370d462dda84dc2a121b9402686b91a090bb109c200885c9f87199c91f4f798d2619ac34785ed0c5246a43574f67808a073a7abc6f72a2d044e08989dc9b930a8cb894dbfa4c636226d4d50b0e452d364048188967b4664b334a39ab6214b492c49159b5237240fa8d948227044c8aa8b5c8227041c52083af16c2158c48a8b5f0b5a1bdc398918511062234269919914724e2c5ac940d2a5a2d545ab960b272202340894a3985d60ba408949178ac64dea48ac3ab169d044e0838b5f02e20e9c1d78113122e2454a5c922d07b20f540228a38922f0ebc48b83d907aa072c51ccb610dee496444487e514821bdc0928ae906863cbc18a81f31f85245e0b883a7075e044ca5c891596c22d4437b9259110e4564a8f8b568227044c5924521a136098c2ff83068227240c573830d03ae044c2908e6482272b9c08983af074e245c48a8343146d245e51c8b3d024a58ec3f28889230a2cd248ac3af166e2b9c0eb81130dee481c44487e5062a049451b490b83ae3dd47b38f571efe0d8c1ea8f788bcb081c7b24113825a45ec2e7835b0af217942f685f90bf617f437f94bf0226143c376863f0e511796096830d06b615e40b1945123b25aeca438b3515ce242ca3885e50cc1242e096830d06b615e40b1945100fe4764b5d9487166a2b9c0e589150bcb17cc2fa96c924be17946df890b26322d3248ac12d06b65aeca4390090eea2cdc485c12d23b21bdc398890b122e42bc486490b825a476437b92bb0e62245448590af8b5a4fea804c35b025a4764a4396770e4a1bec95a93f30dd93f1e0968f809ebf0d048c74f1d8d3e5992263c4df098d3a8e16d8e789d0f222c41392c89d03))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c35d86bf1dc90c2e74c86b71d2d06ae0d5819d057b06940bd825e835706741eb811329924f740d5419d87360674359930f036e0034010817b213206841ea83d9057a151c2aa872a857b18ec1d7912e833b0a5c14f819d02263a4476686bb1d9506760ce8e651d220af4766419d833a0c2c74e436586ca39bc15c8e5c86cb0af415a8e84861739c415e8eee833b0f6418583dd035606741d583a7075e173c1fa83651cde0ae472e90a50d7639b21b2c2bd056a326c7598e85214a19ec0558eeb04ce17fc33c85a50b4e0c14752830f171a2e741b28757111a46643638edf0bb217745cc43f587ba06ac1d583a7075e397c7468e9b058639cc05582670bfe0fd2227c70f089d0fd61828e8b061e1a845ce430b9cc63a3c15e8ec0827b3bbc77186b91dd90326839855523590316352875880e301c406488d080e301c44a29155018901c60628071027a0c2c9898980861704f425b8968827b031409e92310242254418588b10e6249a444d430b8c021d4c2fd86ab12a21a7c062857100e2232c8e3830b12fe564c1fa430b818a15c44a88071027a1724a45924509a61a7c3a987310eae221c445915910c656b418596a5117e564c45b430b818a16e42e4850b02ce15fc18594a8827b03142b8807112a204f44b584b712ee1a7c4ba87310eae221c8ac88a72b26471c484935f12dd12de06286010bf61bf43b786af2d050c2e06285710c0217ec2f99593238e1a3c48c86ab1dd61d3c1ca8912827b248c00d85fb03de008406480e5078a03142b885c900e225443008605004a032c25b830b0772099c7138e1b1c3e0c3c0eb82c31c5223b4719835d0d6a1bf409e44b792a2032c1e280c52502006c2fd8021019203944a886010d6a0f047c58e32818b03144b040df884e4ec2064c0c512c2037c0648571239a01c44a888a9114e22c40be92891166461444588630d3e12dc45685b92e76177c44c84d32b5912de2d989db071a4a4206fc0c901be455445543f592323baa06fc0c513120314038897d074e05f406480210036037c0d240c9818a03244b080710ae2471c1fa84b70eb6263494489788eb717cc3008571238e1a344a883f90bf61dcc3ba86ab135a4db446a8f8b0cfe412a25bc99d0ee626121fac571238e01c44a886010bf61d4c35583f5130a25ec1d387750d3e410a1fac571239a45544cb9263298a49144b6872f1306134c9d1892a81930314038895101920fd424384b70ae2265c9319593248a1cbc48c84d30d3e599442f94cb2b2e32f225bc95100e2031406483f50ea618042fd892f0d6a1a942438753078a18042f989a70d1a1ddc73b43f587ea25f44cf899887eb1d4c2b891c7239a25ec4cd90071116218c2dc869f238e177c26995ad2b26243a064c0c501920fd44d48a3b13390fd6062807124a625f459d897a8193031403880c924a6265c4be40c9890e031403889510c0217ec2f9801b1352260499d830d0d5607bc26c89ad0d1a24d47c5867f05b6418482994fb1f1e40fc2ee82c1247e0df47dd40c59b9a228c06283f5019233bc92984b719de254430085fb0d563e2c49a85fb0b9e006c8b3897703de14b44648579025a3f1ca7588fd067e075c7b987111f2514b62b18f5f22ea4f2a25bccef02fa254423a9253131a21241d381a5119224d4061856328324ab49e543f59b9a031406483f512a201c426b84b729461d6a25bc6a512510fd66e680c50192254426b85ab08ea0fd437b869f2a5d0fd61fa916712490fd6352953109ae16ac29685370baa4ab489440c98192137c4a840c980e225ec064925313390326038897b12a224b434f8753019259e42ec896f10820ec4061927c819317442be85ad11d503164518dcd096e0314496895109be01c44bd86a31f664f044ce80cb2b4203244b740c59b9a228c25b807112a216ac26b80c50bb221044109577125103166e688a3119a12dc1d4895109ae4f04ad080c5126625d406586a301933d1cb6840c58cfe135c2d5847507ea17649a08841108621340718821103a2014abb84951256224449280372c0e57bc83580c9018a05a443c48cd92a2135c2d584b7119a176442088212aee24d2466c6050be618042fd895109ae37fc49844b791b6254484788e5096e1a8c46644b791a6254446d85cd0dfa435426b83f907f657dc25b88d90d9615d4326813d011611b2469c6010bf6254446d807111a61abcad090b692633ecc498475b8b5611d4a0196650eb6210429685d4a1ab236c33f88e2a16f2394847cdff11c5420e2ba846ca00f26748c2896e9f67032c3528f470a7537fe2d594049b9b267c677c0711281066606581989533194c90149a58b7652324d1d16f2309267eb9d94a0927b0d3484148eb934e266cb7c89ac91af15a49dd444189be1f3c4228817108620742d48561084e11d420084412bed20d639a85c308ea20d246ac5e327a65202465c5b907f20ff430085f329561a32460c26f1b1d22e6a3e9357219d22d60b69316912b12dc36846958ab6423a10dceb71bfe3a7a038c8a300e2086c34a89688ed71a34a59469586c2004c30080210be61dc4133869505d20e84a4a82a906b2439234ac8b9112a22d430085f30d2a1bf43b885cd0bf61abc48c93cf0ed60ebc09e8575133e13f482a48b9a7821dc495c94a10b460e84a5c407180e2251226dc3f907fa16fca4e421b916a) (ReplayFast.packedGroup 6 0x9c47d482851b8509c6143828904e236ea7d7cfaf2a5543be08488b2a1c7072c7d7c04101dd225644a8a409e373ebc78d4e83839657d47dd4d9580523a0a3b9cd950ee6395c1408d8a9b2b392cb028d7c92df25bc6ca50cd84be532405781a09f2f010411081ca9e23098412f85ef219939d673a919a84d709ac1408dc69e0b438c7914db78cd6446a6cacf111b2a0a3c7824d959b2a09dc6db4f1b9f2e3c6a4cdc0a313365c3a876c08f0cbe0922871cf9f04ea374a86acff3051e374a7cbcfd704ee3e5a78acda71e4609bc78a50b78bde17c491b82649f5f42dc79e826b1f5d42de138937ca11f088c86050898bde0982840c475103d0a0e16793e505060a046fb507d9dda0f9474c4e9f861e3a7a757c9c907d139860bb83869c9b514c83d4e3d9c9a38f47304e4d9c9a3abc0fa8e549c9b07e41018e4c9b131adc6c445238a46501a414c4e522e24f3206cc0d9105141ceaf192110e49181e2fa86070dd9414e2fc90eea08f0e048848386a00f16842cb95d0939b13944e649c985d20b944e44fed808a558c2f890e4826b04d48de4fcf8dfa1d9a7e3c5950b4606327abc4e51ead3eee03f815a9f67167c3b184d09f3b16b4a5d84e525b13e2e2dd92e69edf02241758fed047e18941234f6181ae3cda795c0d31e4305c490e4f1f89ca46da78bc12d02b93c464b78f211f3a09d46e74efd879e1fec4018a39a2de466451c427d9dfa3c44785827d1b353c4614782771b793bf66f48f3d04ea3eba0c0c2610302098a77bc16d0f5a0f32773c3590ea21c92759d0cf223246fa204c3b50811101e30a8037080d3a9626284fe9d1718ac151949109420a8c86190b5046211ba742c6110422418a740c5ed28d539de10282c3100d095605181f704ea0952403c02b100d19d633a84aa9cdf00a46c58e8304ea395a72fc5bb23d139762b585569c530c842ab4e278aea11a22eec5dd1b0d0a9e31582a720cd205640a844686871b849ca430994822ba41a18b4e826b1ce439e8707026a4f3c32281eb002e04ec1844e1f89ca5bf49b54e1babc21a326f0c56b0fb21bac391434d869a4f3a6bad0890e9124f62a38d7523ed1f66311862123350d361a687d9127a44e41f881012886056a6e6c13125293676a7b874e9af30b6c4ee4d758c421caa6a5d1d502b934be02281d099df18ac9cf4cababba1a4a5a3c50f2e592cee33f8b4690fb19fc43e94ba93b716742c8818893730a7c41e49a986c242924d3c45924dd26060ff8980933f07fcacc8980933b0054359499ba21a51724ccc4c52dad265e30d81c485730ae4a1c453f8a9a14fc0b1498d846a07424c0c6372d2925f630f86609017055440541c383ee070a4bdc66b0d5d25e607582f292ef013403549758b3614242c892c1083d150629f85408f3f1f243cf80cc92e709b46f0427b92e625d46db827b1b9525d6148827d1f2925ce6e78f9d04f23f3a4b7c96f05020a241378f1092df25bc6d1826b1b8525be13882831b2525b61408289195525ae86295e3233525a62f685ef0d5925462849524926b006c01080dc9267473cb33448b891637bc823848f2099122e2459055091a37da245c48b092637c2498c0ab01b924be1e8913b0ead24b61dc9589077d24ae2df84aa92531ab48979122924b2f742008bc48cd341f41dc42558cd20b0c12a47c58e021bf41e0437d8cd20b0c0518255a86a1f1412a437b86fa0dea48dd20b2e3d10260be92fe814b10f42044039858a0292004c0390011187601e861c92270a6c6504909874e4e320d3c3af034d1f6609887d891fb159caae48ed8c2a4ed23f5c6fd0fd521a626d90fe8b6f16dc43446958b561a52458c50f116123ae14e90ec91cb16ac4b948db8cd6468246cc0671b3900ee30c803a91ab0104b4948d3a93601c2242c91b00e10dd614f8374816302c424244198b761062466d0e10bee443a2c1c5c50b05232ea6a9322919319dcaba48bf89b253ea45bc487250922ce2b1924c8a17142ca5441818302543a458c54d29ad207e2d7881e915b1584aff48ab8ac647f244ad6e516ba22b41d68b4f123e5aec54e892307522d441ad87710dfa22543b28d7916be2d542d693070ba52256a5688ad0dfa0eb45a788ab07522d44b5d8a9d02da247c491857906b647fc32687710fd6225497986e9230e2d6a44ac69916b2137c44a48ad8ee21bf43f594ad1246247c67948ab859e1dc41ad83f3123e248c1d48b510af20d6c8ff86e10ee20e3445587650b2a35e45af85e116aa2d742d695cd272922ae3b887eb0ec622ac57482dd115922ae2bc835b0ee222ac456c3a1164922ae167826913ba4adca0b8fec91534ce40f7806121c5229e37f86410625226e0b685ad0722580244ccbdf0aba100440f91530212194c95f8b08884b16fc2de84248c3b187497a81c091230eec08983c290f33cac1028ef690933bb435b8ee88ee70a0c1448d76883716ec20d42158ee621248408215042634ba424c7731a563d6410b8f6e8ee71dcc42481fd03fe352a424c7731a7208147e4477383f6080c1008d428eb71dcc3ad8f1703f6080c78f47738ee635d4103820f1ec11dce77b8ef5042a3bf23adc1f303f23a0235ccd4f03ee3cba35ac5ef28011aae9e889b8857b06dc0068021015642620d5d4c9057906760ce94c90355177676e84931da112dea9189b887eb185ca13430b9dce)) (q (ReplayFast.packedGroup 6 0x13f2a0cc5f92e9123261bd88c8928f173c4a35417a13a133a302c6052d3103064368336817b1e54001c0bd00060302a06c70106bd50269119428a613192c984540582e6047aa01c5430e4518e63e68638884310dc2105361a6c2509aa00c03d280102fe05f9361284550063dd95c0a7e316fc8f440bf806a02fa04ac0530129485e2329216a79f05549f453cd805e512474253c79a524f2a193c3270aad4f1687c958d12ed4f0e117877ea78318ac1519490a747027c9d152fda5fa03023cfc2692a55014604f898100a21e7a04ac0e90129485e31d8237242d4ed60bb938ca7634e34154530b89ca4c2a9d7c5932ba94e9e0aa8186a74710e49d1450381da140a9d1c48d0c1e02e2985c4e714152fce5f98b7303ae2c52969ca5706822e62641c4c51905317eac08b1505b22dca611cc2b187210046114c518bde559a4cec99d24753126b639030988b40a49698de48cf319e478c4b89988a31242718c50950b2a14350930a950b317c3518b8894f729fc5428a7aa73f05b43da538d8ce24e1633d912d04cd4df608285a4906b05b441a5321a9764c8404d53738b6659029b8cacb0cfe2b4a875c16d2b0d431e33d90ea8573431c15c536d8cfe30aa9a8c0291d954d062f885ff0d1d1d0e33c8742a67709a425690b323e14ce60148eea92e71cdc4b9888726a94c8e94b8336a62f00a475f4e4f8502393a7accebf1eb2393a986c26905e1494eaf09252a6171a7c5be530783a6072c022815aa5ff18bc83350bf84d242fa97dc0e326a14bd60cc86a526191a0e340868318593ce679c8de304ea3eaa85fcd9926b6578485f50818d064202602d66118093ace91c8baa8fb316d42b88eb30fb21ca2979c6a10d3e2dba978d66918114ade39f92b690a322243f2885085571a3415552eb87ce3b12973c6a10d3e2d622c0c5650dee16027e5c4d91f95160634f84270b014b9616c969e937f0b6c4df4a9b85be2a6a96cc2d316b94b5e03880d711a543de28490f729ca155a95cc00d25714b4e2499034a57311f496052b7a6520e1a7d4c4d92d95266e0d98fa888170f84205427784ee266a052c60f01494ab6075937290a71644429417d8e7a05f2742c02f1d09101e2498406927b155449e48ed806223b23f5c7710fd54a9602e967aa5334f1cb434ce38bf25c12225c5ed089533866718ce086674814b24422b8e6e0cca04cc22b01310e0e1cf83829ac3019c6b052978b9245ccada8e48a52b1aec82048b9a12a22e2944d07526a94a1691e8d4b825a45ec6a550ff87f60ff487f5281ab0a53c293fc44d012949f609d81e1066d059639f81650c11493e92789e4a3b7476c3aa5169a75e4d5219ac7010ad614248b48334a4df1c041a99732a45348a462e4e878d4a3a1ca0e52698a12578486c516986760d4c3244ec389be2f22293c3ff0a4d380e33f916883873b046858ec31cc6393c7018d810056186c0e152638d124fc292fc3411739494e86b868ea49f1cdc8e645c38b864b4a926c36d06e20cd284bd097067146de8db8b989eb30a3c6c047cba58e313a062c6a5018a1f2ca0e4cbf997e557c7ac523f8e025c2a91bd097066d44ee855913b2b6d48c64f3923913814876097807302c5422e077908b01024e5c84e955a8ccb0d04332520f8ffa0f3a254c62d095212ac207927ea12f155c84b96eea417493c3694993adc2264a409d3551026480a902c1b5036608fa8ffcad9152a442456b51f783c609028eac2db2ded3a8e35087311d4547363508ea2a37f0134a3651098ca64d12316c68b28650b5e16b963e8a8b1374884438b89ce18b20d1c5450a8e068a0bec3b502fa0e2a3b3c01702564baa0d1c7670b46068a8add15b2b61462e2fc918aa37b46bc95c51b7867e2c128d6d4ff1731462e2ff86aea1bf035c86f4a9989ba2a623d0c6a30f4145d616d84e50da145a627286ce8f530d043d493369b3b0b6c33f8d9c8d9b19fc36640dba5e2036c01345778aee022c7fe515d825e058a8a9d149280d0d361d6834c970b1b1476d4b7b970a1a7c3508b7aa28f17f430186aea273010415451298dfa503ca3f44cd899a1402891c63b0e55446e1c885eaa2331d84760510f811652d26cac24d1b2944368b8966683e707cc3ad510981964922317c6250c5e1ca287fc4d100e12cf659e887e8deb1bf43b646658ac60f3433291628de31a84a4b46658afa4b92309cfe3087a35122f5c7310b5a158c8a595b12392210442186f10dea45bc8ac87572c82184c33285eaa17b45a41a0920e9a5707e4695432f85660aa4af0954c865b0cb41978e488b034a5c2c092989f971a7c39885b30cfe11d4b32881b10ea56f254cc56500d22a62630cfcb18c21a8c5c54fcb8d42516a058c0b10b4925ae9e1896b2a1642f278bc5731e2d3ea60db935b0552240a791c1eb0671370e5dd8a4d176e2ee448b8b8e9b771384a044cc3807e03c265cc33f196f0d1452441438ac6050a2f2c5970711084e2b68155106d081e1ab92bc83f7164c2cb80b283e707ec103945f04263f2c0f98f74842707d42f241fb9e5e3c8c10981fb1a4e517c7814c7f840e3cbc79182131a4d081e63f8d4f040e351263fc20d25f513261fd83fd099201c263dc5432b9131de006950a92e7170cac1427b84f6330c63d8279196d09ee13d8cb9050a31da13dc26f04da31fa138c27b04e236ec13789729b77) (ReplayFast.packedGroup 6 0xffc3d440df81be22625fbcbd10cfe4c845d68177073e2cdc34982df1932344474c80b100d239bc5849095046249d2597c22b0ede27e23d4c81d22b256aa058c377016112ee09c83ba8457036c1c6857104560e7c25d9245238e13cc269888105be1ea483d96751895220659784d516591ea63d4916718964614443888b22b2218c5a695ad0d422d5a3d4c2df0f5112ee11580db071a12ec1a1c10722ce0d0a25dc4bb20f622025a6c67f26e522061c680db04560e7c4e089d313620b7c3408123079e1ed43fe857f2db91ea639883cf1cf21fec3fe869f01c645645578b2f14a6484c340857f2c8112ee115817701b615c42dc838d09765334ada834301be27b44f389ef13e615748c284012536221a25dc34301be22021a1c7a913cd08ae06d85710b720e3411581710632134c25d8343298a471c2798b4d027206840618731182a2fdca5d84d510ea5b345ac4bf7977a2d5c6578bc8969b134c2c04999a4d253cc0d981b7055916063988c1518964614443915926d629445de8581179112ee3a983c5243241ec1dd434381b608ac1c685b9063205c42b885c906865334ada87a913ce1c0409c9091034226642618e5d0aae2d344f989ed13de277420086a119c90d0e2dc831909a605c42b88bf70f52279c3808139034235e406183431d462d621a1c69f26aa4bbc44587fb10be21d441383cb0da212ec19e864d0af60d0c394422b878a036c1d1838d04564d3483d8c47283e13cc60a8535189646144c98887111a45648a0936b2d6a583c57f4c4b972613545ca4c478456036c83d857101be0e3444095b517f62a9c5528c4715592fee5fd89e8988f46148a494ba910327044f884d5110245cc4f7488193da279c4f984270a0a1574440422b81b615c42dc838d0632134c5bf91c709e6305411585348f4b294c26a8a508a6b2abc26a8aac845714d43d29159059e4dac0778bc914a2030c115809a982b2e9426a8ba296ff2dfcada89e913822fee29a915926d627ba5fbcea316a12dfe4f489f126aa22348a089b1013627023d4c73122c656ecb3a40dfa99e046438a815a81b71ea49a685b92dca15cc06f812d1e2e4aac90c972905ee045c088871d2eb226645bf89ab1646036c8e982e118c2440474d4b7fadca16e490c97591e2e04b417b97290ae64aac83d8b7f257652140da81b311f231847a74b7f878a273c88083bb28ae0e7cafa8e9b10721a8457a40df8f525b945f2907b269a134c1c68b7f02ee0e7c59a80df067a056c0848119156a305ca0f94c509e630545ff8bf917ee42045fd4c1785be27fc1e792790ff5037e16f934d09a616e460b83cb283e531427993ff0ffa037c34f8c5318965adc62c4c17938e0b7c1e587fb24f227fa5bfd07b156a2dfc75989fe96ff4d34a0f94c509e62dfc60acbd7179e4a7c5e24b7f97d62fec5fc916917ed20061e687fb2cc249e45f547a994b251bc3d4876f16fd037e3fd8801104245bc431959718a6037c6234b7f8ae2459c60a839f166a16e42e48b7f290a28ec3588c610d26326c1c19338982b0d045cd4b7f873e2cd416f838d07a6285c3fd916f078a16e41cf8b3505be459c2e4838d05e2322c1c189ff241244ec37b95b524b62dfa5c5d4cd0d62521a3d4d46f14b21dbc2dc817106320e3492794c5290a28ec60a8c4f0aca062408487a9180604e42678b8b2e7a318407582db1d3530561c68c17182a1fecadb8b5e982b20848b793551822316c60a524f871a493aa43cc6105e23a6aa3ac2690745305e60b8737239a2dfa927ca17140f493c503546f8ede51bc5f2839f166a15c41c689f7248a13cc55a82df18c25b7a925c549249551be5f2857114b216e41c6831928de53148e384f315af2eaca3a8ad715b245a456f547581361edc447935517ad51beae389c7273e281a714c3231c514e7e091939ea86b030cb1750999a0e3a4c21e8e96a04716cc5e54e858b7241b42a385de9aaf00bc108843f28de3a12621c671053250a434743279aae310a192c325064d029601880a49aab420c27e4763813e4f32181c5cd0ec6232215fc1b721320afca1a83ba8207040c1814c43a056355421e90229713310c5c45413808243929e7c1332ab54c7e00a931e92eb00fc9e794132446005c02c8e5d0b32444a225c45f008619844ba9413089532966528cc1050231f26d4c0411b514c268e89308a3cf15d48f35403a806192a7d3c6272db53cd679a8ddf04ea3e9a7d1cf311f4609d46ec5473aada3602897c28f1bc944ae11186250c8351d4320944f00c644aa7bbc6451eee44baa14c5ed0bde51cc0f54da9a85236a2a40c26904c551fe2aa961a87eb0fd4027946e990718ec641547d812e21be02a886ea8d70104a85546180020772995c04f2d5d4b2e37e83a905d25c620e6c1cd039617bc99550e98b2a43a2946c5952519478e2cb92caa25701848954d47a766351a816c5bf2b853dde322945903d6005488a86b29ed3478c9d94ef98b7e5cec6a3d4ed0d6534b67bb8fa5058640b268ecd1d1a5a3da268ecd1d03ee3be47924d1d9a3a07d46a34d579aae409421f8d529aaf10e421d8d5682a303f40a8811ea8bf57d40c3545b851e3762842c7652d065a323b4d0852d1a1da272ec5091cb94a7633b929c92d7159c4b5543d8c7644baa1cc015001a025a89ac6e9226950d612c909ca8674d4c35954278cbe))) (q (q (ReplayFast.packedGroup 6 0xbd43a982f1071a03840af80550b720c6427980db0ae21214a6285c9044a06240b387a52d4a1a7c5e4932117490bd6178838d0132057c02a85b9063213cc29a42f180aa16e418c84f301c2057c04c94c515ae2962070c15f0ea6015424294c50b72036c1c68177073e0c6407684f303120bd40b282f101c21cc48b18c4a85e3036c0bb80550b720c640c4803f09e603b40af839f0d261724178416581b600fc2b8839f02ee16e42e48701044a142445c8ce5012e0d4c3ec87130dd21bac7358241065a078c724832b02c90bd606d817700aa16e418c8189007e13cc076815f073e1a4c2e48b3505e30a9408f850f016247c2152c5c90a1222e413bc0b112dd0896380803f24464cd49a9811f012e008c28780fd06a63924060415f94760152070ca3d09aa28fa04cc0550ea616e43ba80db184a0c6407484cf027243c404c40dd8eae1d6439887370dee2faa04cc0550b72036c3ba87530632309407484cf02720eec02a80db00ae28ec34981710b720c640c48c2501d2133c099803f01da0e341b6811f117225bc59a8ea31649015e9a680e92e5101563a985b90eea036c2e4838d068615cc9a68959013256d4a66805701c20ef41d1805502aa053c0c181191012142c1b881f100f20bc416782a52a7e0a5c112823b01ba1ca436b815f29b6181c8af415f8b923a949b380ad098616946408cdb194e32c46448cdd058609da06ec7530b72172428585732b6a4d342a585510dde1c2c31980dd08fe47044579259110e45645a6894a81bb1bbc2a585c926ce02b42d2872f23b501563a9834312b2026406d85b90ae65334ada934d11fa269c0c485a102ea0bd40af92cd0aa601541b783710476037439484d112d2414cb4c43718ea60d0c4ac809900ae036c1c685c90eea16e42b980e12b6a0dc455a880113fe0cfc583436f871a0d0c4ac80570b92036c3ba85b90ea615cc04c94cd01c256d447e82f502be01542a992cd077a0e8c0c481750b424d344d3836f010a126c1b9954b01ba54dc6db84d0893716e40d9921103924974302872886e70dcc15694ef17f623421b9c96312ca49721b7c36f06e32fec5538aa513262a3a1b7c9cf1d210bd61a1877506ba0bcc178c0db0b9216e41a1857312b21dd43a9809900ae03841de849a81c31c04098966f22860d541b8956b0306511c5a380e080af1dd43a9895900ae0f041c6834312b21dd41cf80990ae656d40bb805701b63a140a7869305e24d342b987530b72172417a8b250d420b6c7ec8cc5098219cc2ab86ff0d590bd65bf8a0680af036c1a1877501320e7c742814f02aa15ccada86930b7253340bb934d0b921c04b37948b05e20bd41b5836d06de0cdc02b8f9722be55ac4b794db0b4a2c9475286a105b6332a17ac0db0b725334b37870102aa05dc2b985c9247e51541b980792ad6324c2d2409992b20e3404c82f513ee2fec29a42f586864d3406d809909fe023c21b87750b7217240bb839f0d26075417a94f503a6166e4b7836d198a02c204cc7750ea6256404c83bf0d624b9c766449b9af23a421b8c05711625c82070c5a50dba558a04cc34300e21dd43a98959269a16e42e48177073e27dc35882f101c23a1404c83c11d0e26fa04cc0db029e05549a6817727fe0e7c8b985730b721724380965906e20dac1b78337264602642cd849b09590dc6b37870102ee45cc2b9923f28aa0ce48688371252e5c948af49bf964a1a847198fd913a226fa24dd3410936590c2d2854b0e513a1e16f8b7f198a126c15385a506ee2682742c177182f16e40c44b7f85be1a047eb4a07982e2ad24acc107068727dc4ac83430ae20e345bf4959940e036c2dc8959299a45cc1c68ea316ae13545ac4a0786860e3450343439d0e0d0c4fb838d1d090d0e1a189c09d0f0e7c4e94e8593622e2e091887686870e341a180db0b7225641cf8775086e075416f87531715339602a8059213d25660b88ce500362562672c17112b24c7c005801900a6505a64dc5650291321635f9202984b3cdc0748e8492e705b44b940db99ca53148aa85b901b60e34743876f0632134c2798c3d1d6631046128c35185a326c59586831909326e1cf8c0d19362dd2759ce8719ca531406d91550ede16e418c84d309e60e3461e85710b923acc33f85b3190a0e7c854874f10ea39e478b817124d21ac464c8eea9e2f16cc33f90a90e9e21d48b788211e2e3f2ca038b6e9e2f531456a8c37184e15145bb4c858b72172459583a30d2622e40bb8c849d673a1c06d9155176130f65dc8bb113aa2eec5d78bb325e621724eacc3d0e62275274dc5b32666207c417858710f61d3a534ca7514e629ac5368fcb14d13a1e51d8ce49cf3303c60392f12cca30224eacc3d179627546184a6994ea29cc5358a6914de110c5364ce5a2aa036c4f549d58d3e27545a64caf82ce48ba64dc7371d0d326697990ae990b39bc64c80b092db33244b68c8498b3341c74b82111c95314e25d84ce988f14249294bf79f962b32597d0b127012266944809a90ef1a0416f96070f6a15fc43b422b82460b6c2d98d9d0b161ed206fc67f22b24a043d440db965e531411585b901b617241c6876f0ae212144b38319178e471c26984f317a22f642d9867f08ea109c06f8a5b17ee2adc0b890a10312042440f8bdf29e6033c8bd80ef02720b3c5ce83410e960f2c37087fd2962) (ReplayFast.packedGroup 6 0x424a8148af869e0cf445c88af11a22b04877952091a322bc45c8359075223445518a9515ca36143f288892155234619e952129fa04242d388abaa0222aa457c8b9115e0d6c53048af91720ea4457835b145122be1ac833d06b6291c51a88af1515204eab3881291730cf445c88d12a42042446ad5031549234645c83a906b20cf4a9081092a062adc54e87e9151d22e61ad8a4906b60d6450e8a2f06b60ea419e8a5b11022902458c39b030d22be0eb8b428fd336143f49184910304a4428c851230920660108015001a007440c420998b2082c1048d0e8c0f075c303883b83ae5af241ac93511a52066af295288f0f158c0918787271d204e15482b304b61a32407c563024659149c7480789ca3c7c69496668c6718cc5a648018dc20caa3d8c84122de1ec455347d9954e2a9425d8ab68f632a74a038ab68f5f1d5c8c286a1153d1e964fc86f113b91dd6af1946b02b51ab627293828bf717ec30086ad09911da602f8e5c8ecf1a849a4470f89c2502a302c4fd01ed05e60bc8d4a88a71c3c229453d8ba6139c32995e88817102c302430f9d6a3a9c1878e7086cb0d948d343058d6e3fa20bcc12d0b9e05e491e81a1060a035c2fc86db0a791d66b5680ee8e1733f46eb82191be51bee33d85a48ddf27a44fc940713b91b762848e5e8daf1a8c5ec46738d4225c47fd45218a42411a319c4e51679181e1f38f7e8c0b4bac74741a981922cbc41d4165835205920b7c4d91e3903ee0b780fa8b870d7487645b78ee24b2a2dac5b512d5166e09d96088b1b1bec89a4581803e16da2a8c5b31b39152e96a8c708a7b143c3b34135875a04d229ac6ff19c5149e00f8eb68a17081440344ff9d164aca260c2a3200d0d5e1ab8f6e826f515c0f3813724ed037635080dc80ab032c02a44bba4ca481a213c55d02521bdc28285c5084e494225ac2691236555c3b9449b87ca246a23fc269088e20f4141c28321aa4f92223cf0504d63c5217cc875147221fa07dc2f901f5109e094850502da1574213853d0b1a1ec425a96b488871fec93d80e322de15fc2be9498879b58dc40183ce86e7133c25d8f3686e30f5cb0b436f868247e21a4c3670a5e049c1a482a4868716a4340880f20dd0cb68a89558865716b48ad42a58b5a0a9217ac7cf1a5250aa178d5190aa6437a152d635272909de2238527028908960a491c50ba9074e28285b10f0105969ee90cd0aaa42120afc5ad2ab2137c99841339d120f9473940e180523bb206fc5631c3d02666e980991fe5036e9ee87688133124c7f1405783f234d202ac54525064c0a00fd6ed0b920e3406d87750b72007c02a80e1013253140af96e5269a022403f805709a603b427994e702ca074c09980b113aa141406f8c2f186e20d460740df826627540e980df228604245d8867f169a3a6c6028874826731040998c2c83a72b2c56a8ac9159a2b3c2218ad282cb05dc1cf8b2b0d26074c341896d04ed057ea6285b90ede0c642798a6881bf2ec45dc8b4d10ea45bc06f4133981a30ec61a897315a5037e8c28b8e80ab1dbc04c94c500aa007c2dc877501b6019c2e4838d01c20c642b884d301da13cc09988fd030649a40af90a902ca08942d9867f0e9e21d443f88211cf220640b682a5184e30dc2b285c301be4b22152c5b3215219fc3a7887522de13cc7e5888516dd089609194c50b720c642798c211852301c45a8b6c82cb16e418c84f3176205945fb8ad482cb16e418c80e918a630920afc01f0b721dd41cf82a5165504ce04c87750b720c6427984d301c2531400f838d1879038651d8098816316c48114099803e1dd44f540558eea2ee400fc5b901b60e3400f8055298a02643b78571090a0c648e384d30162038403f94e7026604245e8867f178e3a6c5ef413392ce5342070c01f01321dbc52d40df990a331a058c485298a019c62789ab1516315ca688089021204645918c650ca620b204cc055298a007c2dc877501b617241c6809901c21dbc2b88319238e134c07684f3016204cc1cf8bd101be1ebc55b809b175904ce2e480550ae2471c04c80db0eea16e400f94c501c21dbc18c84d301da13cc0588837030649a4242813f071a0e8c0998165054a048c59c8b49068255f2058c13f156e02c41cf8bd126422eb2058c38d07461a4c0bb8189021200fc08f850f016247c45a48b4b168a19fc74d41338d262b6c54d867f1d3103863b780db00aa05c404c813f003e16e41c683191476134c0748bd10312133c01f81390266047c06f87fd24be0f3204cc01f0ede2f9202ac76f13f2007e02a801f01b61d4c2428099071a038411294c5283e01fca73934d09e6134c0448067182a0bc426a867f177e253c5e9815f1d350bc65e58aff177a2f24329855d10250896a62941f00fe539c9a684f30ea612141128bab17ba2f3c4b98bd6844b5314a0f807f29ce02240338ae111c247fc0afc10929a1038602a801f269a13cc06d80ed283e02241c6839f0d26074c070888112de0db45bf40e181b6015400f8089073e53d40e9941f0d2605dc9a684f301da16e42e4859b1669007e070815f00aa53142dc838d0632134c27982f10b021dd404c80e102be01543a985b90632036c076857107461214a6285c90e02089443888fd19ca025c0c1899906a649a43ec90db0dd21bac00f83bf0661007e00f88d503c60ab412e8608844b)) (q (ReplayFast.packedGroup 6 0xeb64588d6285cb20a4a03407ba2aa01ec1f741a784b202ca03dc9f513ee0eb42d6807b271e1e94420407b80f60fac0d382e513625a8c4f9855b0dde20a44f743ebacde224a172c3a1030e52e42cc859d0b7e53b403d9183106a1c0425b89b0834f01ec1d281372e760fac17281a70b871c042bc81312d4641ec19c853528a50faeb8481a7937a4f440d389ae875b01ec1d08137075a1dc41f582e502690fbe03d9183138101ee8aa807a87db35ec999407b87de2e641f789ff07de01ecb0583ed1402277c4fe87310d42021c4d9856327964bb4420407b87de27fc1f78b9907de0fb42e1807b0b5a158c2eb884122de1cc4452410d821a042c3be48a5a312277a03dc7310b5a20d403d41a78e6244348c4407b874204dc4d989df114a069c8c4888d2332174c4fd807b212645aca5c89f313fa1d9e27287ce8b870fbc1f68b9c87df27d41f7960b0ece158c2e183ed17ca1bdc4f28a130d4216ac272934891c3042498845c38ece245c2e1476787de19ce04389b087df0fbc4e045c387da27e2260c7310dee16b42ad8882896f04dc0d3857922be5c84ba243ef87de0fb483b89f8811f197c4eb85c3011e4acc9bf43ef83260fb41d0894f07de2564b9d84b7142e27945098a0d0dee16ac27085610ecd12deb9d85ad11c226f44da89b70dee1cc42b084b711050fbe4a7819307da04dc0f889f712120f0c4d881a70af24b8c08c919713e6156c4b589dd074204dc1f482cf032620d42bc81a7126a005400c812f2e8a01641d0813707d207c40eb83ef196232cca5c8557098227e437f89290ce524261f6890913ed25ae29a81e892b30f0c09b8eae921324244d848e1a39623824a7c3ed13ee26c40c983a1026e069c03d890907860fa4167893593ba064c41a89f90dde227c350888b2126218ca5c890b9c0627ba484d1cb2e7623864f9855b07df16b44fc8f5713dd0fb64fa83ef13ee04dc1d0877107da0ea447043ef87de26c2470c9c12a1227a21f7c1370ee20e841f989c90b9a0b943f594ad294a5a2c32081a729060fba46bcf751a6a083478148d59eda40441028d48917b19fc6ba93ca912b17e432c86ff2e05090612085352a6d2206863826690d3171c875809a90a30fec1fc84668eeb01e48ae46ad83ea349a355cf51202a08346b344158af21dd4392872724224aba1f7ce711cb607d475a43dd8a86154c0b143db8b5658aa162d23113f1089627289ee834f0e84b534149823210544704137874204dc1a7835b06b20524112960b07b62c1c57c8a2f15ee455458285ad0ac627342ea81a7108245bc9038b08844b05248aa835906b60d3c09b833d058a5484112810907ba28d44348b0a87bb235c51742c586b22c1c1ac9155160a0d6c1ac8a2f13965424547414982920f6c16289f687b70d641ad83a1026e0ba4a9093a12aaa16f4b26935307b600fcb56941687b754841748359074204dc3ac42c5858a45544fa42c5869e279c0a4960b0742220416285630b5a181c4fc89ef0dee1ab2162d60b06b64554355888106b20d3c1d08137034e04dc1f783dd07b60b1408943ef867a41b40908850834f0ebc3b881a7275a230c1f7930f255a3eda440c13713d1181e0b88771251e06320a4d15506b60d3c09b833d0c0e54840848225029229644348c0117d646cc560486990d22ad48dc8be090d32b1c60d9077183d0896a9082e906b60e844298359069e04dc2e686fd0eb25ab49ac897523ce03d20a4d521021245541a7833d112a235430382e906b254841d0813702925ab407a84d30eb2019c1ee8895069e04248aa833d024a08941628b5c844b16b42b1822482932254303952102120ba41ad83a122aa0d641a78137067a0fbc3b8871111aa042419e8125117a22045f18ab3240e222444691c322825ad406180ef00ce00fc4ba814910d2157c5ed4881867a2b1460e888116d122f6084833d2a062a743f48ab6912b0d6c1a78a490c0e0ba41ac83a1026e555445e83dd069e0f0c1628894917b0d3c1ad915507de1dc45248a571496287439a85ad025205b445e8a5b0dee481c9fd888d149e450447e819514a2030c6ff80f509e2294a303c359069e04dc4a7860707ba0f6c4ff82c513c9181e8aa835b069e04dc30389bb126a24245fc8c0117d6300ca3c8ac0921324245718c1b2472319a484ca1720ee271a303d15506b20d6c1a783a1026e0cf44618771275a3f3c2ca85a30e7653b4a5c818b04ce5164084890b12122e1c3038c0092130cf4484490b94c2299c4858a46929f0d6c8aa83a113620cf40c38109129e27d2162c2d90589235646a8b98929f540c4e04935926a0f9c7674935874252e42d185a10b32061c09b85bf10a60d64b09956727620aca484cab52a0a2f3a46bca8f2a062c12434c5bd2aaa21a42b4832f0efe542c46b48fd8b7e13dc89848e1a9a6424a41fc2af04ce31dc9fc42c583ae3d9441f945928ae3e7c7fa82c51c4922c67c3820520a1082662c82091a06085c72a48af810603bc07b84f1195104de8aa813690271284159439ba272594209bc137069e0e6c1ac83a9160a2acc5f08b5d17320cf44408be2873722bc09bc3a706b2460c09b938126f205dc1cd9047102624244e48295116208e4af948d19bee1d1c6fd4813874e05dc1cd83e7102645b42ca818c9027582c1ac839b0be2204c0c34851936626f442889ae9173) (q (ReplayFast.packedGroup 6 0x38c08795ef0f46013448089050ef11fa618886f305f91dae6bd93368eb3470c42288288c0f1ec43ac8607152d1d663ac876b03a91ec61958b368eb30cac1d48b3686570cac54b81d5166a16b49808b290eb21ec459885bd03aa05dc59a856b0a4a1b84993914a8ed72cd4a848b288eb31ec45988119146e1d643b581d48eb32a5c195c7b1166207544e990a1166a1cc43ac85632b6221048b7832b0fd254648bd807129e623fca0e89108fd3075459a87590ac604e43f4432b83aa1d642b18b350e6205c43d88b310b7a062c1c6832b0dc215ac292475983261d62414d5b116691fa6ad8884122de461459347cb82324fcc1fc94cf0ada16f496d959b2e82569441b819107c60f5438b94dc8eb31d6451b47b18f621cc459a47b183aa156c2d485d7108245bc8c48b248f5f156c2d488bc8ed758e459247098a761d220eacb33167e1c243b58b33166a15c44e98a3b248a075426984f3164a1cc435087571116209c43182db0a8a2cec367476b966616e400f93a1152d1da62dc801f27411c263848b368eb3041c54b4709a6262cca2fdd1191d89164e42c92008a9716b41c88ef68a771b843a3920a8a47507483a853a8983428488841a9876a06a223dc4ed258646a4023854a88e304649ba43f3836e4ca21f4cd6703ee3e321e1c7090bf20ce419b836b2ac50eae3608ff520ba1b2482b4305860a1b0c35e8ff0860b0c147f343a7997632b21d0c3a1051a0a2c6c543a19aee0a4472b42e99b2636e41078dc085cb11ec25542ab91823a22147c2d50d4209348f7940684d7396c13596d284830a447f941f39afa360413f8d76834f45fc30f910e828b425473a4137893651ca07fd56d27ce51ca06ece5b1dda0a3c6c7408f8b5a1cc417c874880f70e8403d408383e6514463f407b80f60ba409b808f2ea60ebc1d383ab02264b5cb0581712a42428407f818d0212444495d85a70b72020c0a2824117c2148c15585630baa21048b780dd18ae1f2c632414582e206342dc85a725ae03fc95d90a1222204240418241028a069c06e8887111a42348cc82ab05ca2f6c1cdc563276d0b963e782e48557134c9c58b88834f2f8c99f8bde828b296c52a8145110e03720a2d343211a145c53d8a51258e293a041d2bb214244449a9875927d25ab4041941681ff17d40d986030555023e07f808f0982051403d82e9026e548408483f30ee245541cd81a715c631545448c67170e318c60d85c7024625cca0385050b5e05b439b8c5d110e22343c0908d228211cc99981952a3a31321cdc08f026e01ec17483f30ee20fa41e1870101fe55548aa85fa834f023c09b807b05d20fcc3b883e9078603fc26081452a4245545f18109034e2f6c5e18bcd16ba20ac99941a7a4464d4c38095550aea22bc414811f107e003a07fc0ff011f051403d9521021204dc17483f30ee24554a7e95d92322023c2de81a715c631545448c67170e300463190ab110e2224445908d0fca209c9998d852aee31349148b20834f01eca7e85bd011e0ba409b91912bb20514a90810907e61dc48aa8a57034e11c4443908d17b60b965e68b5d26662e645e187e904822c120d3d15517c5051603d82e92aaa04dc1f483f30ee245540d3839b09821da40a285bd2d7e15ac197856b03220f0c380862f21ca164c49188c712fe238cb7d89ac828b1da41cd84c1034e01ec17481372a4204241f9877107b6148c2b1814515ca2b6456382e51545148e5408a671516291c54384e50a451da61cd80ff898203fa1cdc1a700f60ba409b952102120fcc3b894fd2bb2464404785a70b7a0e6c2b1814515ca2b645518ac109d31394350934a87372a045458a4714c20e6c54341a7834e130407f807b05d204dc1f49521021255541f9877122aa0f0c38084e90bf716f40c896bf0ad60cbc31790e50b2618043b545938b7a06342cc8191222221b49cc90f701ed13a62d684e9028a2ab42b187b1279513a652d8a5109ca2954b1887ce81ff01ec174813707d20fcc3b89521297203fc2cc85bf29da20d4aaa84e9078622949cc8701038e03bc08f909310da1da2260c07b0af204dc90e82e92aaa5484a53915f29da1644b53909329720fa41f9877122aa0f0c38081311b9a53542fd96ad01e9069e2d6807b05d204dc1f9877129fa57648c885bd011e069c2608563156e2ab439887af279513065128a2b143e286c513839b8dee1a84272855b2691069e2d6807b2a42042417481a7028b158c3d3938f02460514420806701c650d407741a794b629442728a5509822922047c07b29fa16f42c995d9026e0ba4aaa83f30ee254848aa96a70af2529c088921d0736457c0d396c101a2023c27e46cb89b205bc34f885f0d9522c637895f8801f003c0128101018120fe0f5944f0bee552c41f8728914b498c15945fb80f60ba409b84fd0b9648dcb888fed2b150e6eaaa85fb01ee009c04482590735069e469802702fe069a3d7d1710f5d13a627488a501de03dc9ae96c109da32a4a229650914b50e41cd82670ce217bca0982b289d34e4427b839b01ea02ac98784e9287511c639891850eae1a845b242418aea023432f8247048211c4ad3489380e213c426444db89b623f241ac3f9235201c2261c0ef01ee130c0724829811a57c23d2d4b12c991bbe98589f4896f1bfc89142c5858a27a21f7c1c9038e434a1f5c57d2c65) (ReplayFast.packedGroup 6 0x156c13e8b9b035e4c5498c96f7160e2f945d5838d257e0b9c37e95b3021e1a4c97f83a08427004c00f8315030e045c849407184122f740418bb9020e2ad41ae8355160e2e6c0d78be1283e531403841af8252156c2c94071979e020c5dc835517360cf41048bdd01520b3c5e284e3035e01c40c38bab021205dc963831517c106be1c6801f035e2f82104c01301520b3c0418bb9020e2ad44b192db0232566c9ff95a52286059c19e91df173502a6009896301524b6ca6793f30b7a0464acd95a50e2e431410992bf04122c1a054c0a90562020c5dc8107156a0d545cd835d160e0b8419e91dd01dd0ac6009808317720d7458382e1067a258c045807300fe05545e29093182e0e2c5f040a98026020c5dc8579243a02a458382e11d1a3234645833f173604c483d870123b259642ab8bc51d26194c4928e97179e18fc23d84348153004c0838ab50af248744b18089257e535407780f7022e457c5cd80c301a202a426995ef17ae0c545af86a31e8e2f8213ec01302622f744b183550af241ec8a18701243a476407681092cb2457c5e292c724e22f3a138c39f021d098eace810e81070d6c03d8263260e2d7c1388b9b160e258c3e58bdd03ae45542bc8be1243a054c2ad81e7010609f45d5807107ca0f5c670427da2aa2f84aec83a9179e13a45f2408383ae01ec08782d1122a3bd4041883b05160f647ad4271a286004c1318b071b9a2f14329827d23ca2d7c0838ab500f6043c4b18109022e424c18a8be117ba2f14963878504e22f3a13ec07320f509c69618bd684c70224138907b04c509c6044807b05d6081c11f90670bda09c483d81ee84e3081c03d82eb011208fc02e84bc84c7022417590f3097908fe1239647047d01c6009896306222f740838ab500e24c645f04071820e2ad42dc934d283e5b9485184f3179e2f945e28bd70b5e1cdc21340258ac6048c1a087a70295008603d810f0db20f9406e401ba78e380a009c013056209f403888a3106a2f2c4c885610655004e4518835129a17cc45188350c021a3400982711245004e00985bd0746351c0ea401384c6228c0098025004217cc00d90c905ce5712138c2b1069a09c2038c263114601c41fc83fd07f613c493980e71c4d09f6158851104fa0e8c34c88a304c60b3c41a85a9090a263c27385d30a7a211c477886305ce246436744858ab60caa13ec263114620d4038801307fa09f2195c27107461a6413182cf11464f2c272884710c653a470186d1021e0b9c491832b132a194c47d43a384c6228c26480eb21fd09f62ba927301ce3ff2131c27d128a248c13188a3106a0ac44a6834d890a23941a685d3109a20141c695b6869b139424288e50bb2211c43189490657228c038857509e2224c42886990c9a45d2158c48512c1098e13188a3106a18042f9868c84e309f44a24263914620d41d18263030e0acc1fc85f31d323afc13883c71dda3ac438a956706ba1e92138c3f91daa09f44518835090a01c44c4898509ca23942ee85d909e2210c4c19159130e0d344c542638c0200841318271021d09f645188350c0217cc03d8691021e004c010832b05d6098c0e782b104f91b6603d8773021d1216451807109e612143b7969c88531cc465a43a3929a19fc4b2434d80e2172c1fc83fd29621b843a4872f0e6a25440bb89408127024ca9d42b180f60d341eb82b0865701ec30080210656098c1a6c07b021e004c2f990c912dd0cae03d86010be61a3a18ac01f25210ac6300802104c60752157c271055e043a0eec3952ce9075615880b5021f2cd459281d50b5a043c18a81dd164e0cac59b8903120e0c3c595838d069a1b84a678b310ab647521a6c1d50b5a043c18a832b166e240c48381dd164e0c3c5958107152e0e34adb931d2b710c3e37e8579073a0d6ca5294ad0fd61dc436c968b061e33cc45388a883bb2cd4087832b166e0c541a68355165607542d6838d23ca2cc42ad81dc869b1dc41a64315862a043c21483c5074510a651b832b166e0c545958771166a2ca41958b3703aa542454b83af1d9d0c5651b81d5021e2cd42d6838d073a2cac2b181dda3aa2c92087cb35021e2cc40ee93f307f2274c4818310821f043c51b89d30852240c18a46078b7e13dc9d788e1030d10a628885f30c02004c1fc8071106a24643478577121e3b54200890c862b0c540ea8d7b10950c560ea906f108e218c42688050f621b8421481170dfa52942bc8b2b062a487484994b925f22cb43498ebf09ca3ac41e3853a862b0d541ae831488531b840ea906f109a20143d894a5257e450c595831595ce2c9c16b8b2486230644ba041fd92a24d4a0eeca37021f0cac59b81dd07520774087817703aa2cac1888b31031a41bc2df884710c607f2188c1dd021e214c1d995512b4219dc2de818083fb2cd4ad0869903aa2cb465e8e0283bb2ca408781d5166a54243d8919d152d06c64029192821f043c59341ad835a06c4188410b809a042c01687e30a0a049408687830f3a1f8406682bb0fd20c52066c7c9009a1f8c06681fd10660c5421481dc83fb1f843e486f30df20bf418881dd83fa0772087c1d50c0e2cac087856320de21148e1876a821f181c5958341024a07542b18b310b7a043c0b8818b02121d640a3410f952e181c5958341024a07542b187a71166052c0168b352b624594420816b02d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140403d81a685d307c46ef8da11baa09cc0fa82e9188636c2280c07b021e0dd41d081ed00f64f62274d4531c790dde3558377041e08446a74377a3f63cba1bac1ed07c204cc0f6807b07c207c498380208413004c008859f0b4643a494680eb008e009c05983772d1907b61ad81f100f64c1c0f642078ec225a20f6c1ed00f6043c6cc81f100f645fc103875b1c9a07a2103c69322fe069c30f93910cc107b600981ed07b200440f8807b1d06081c08795d925b616fc1ba896f216653242568d0501de01fca08842328521d6a0f6c013002207c403d8e83040e043c02082090eb6576496d85bf12de42cc46684ad1a0a03bc039807f23ae108c0a781ed216e5c32104c041002207c403d8e83040e004c03d810f2bb24b6c2df896f216612b468293eb022e08220f6c5ed0bde099400a81ec89930a341488d96893710dc33041378026153c2a6805b02fe429c0134041873a01ec02091a10ce20dd4087838d09360a9c09b449b80f60dd402885bf0082468433883d9021e0e340c4816702e204dc1cf83a71cf5121600f848517510e9e00f93df074e12165538bab22ca292a1d3c24d16be2a74a848a4080830e9c03d810f0082126c1ba439b8af21ca2020c48500f60dd402885bf073a04cc84a952b27aa18ac153839f134a002c02082470d1e0624a6f866b0cde05c425384d300f6043c33e815309920e6c5d5962915690e6e274887f23320e6c3e78a5489d30e34b209559175913261ec96892779121603d80510992425415389a50909132603d8375074e0f6409989a1021d121603d839d00a216fc099810f003e0a9c1cf818902ce05c45f08ab314ae2ea45ed85b10246573c4fa887525f63eba0bed37722ce0c1c0be43a7873a26e21bac39d06e90a066568c87050233321bac07b06ea04cc23f810e86eb04cc475807b021e0aae1558e9c826701ec9a083e506ea590ca0d837500f64d04b2183e5026619c48d0872486eb01ec02885bb06ea14a44d2868f212a19c4099437580a216ec1f2807b021e0a9c1ba856b2bc2311c3478671074d0dd6153837502670f94167807b021e363c72d827502650fd65a3937c805f00bc0fb83f488f7235c35c82010d5910d6009917f0d1e180c33591bc884f3c4c1458dc487f30fe479d8da705223d521fcc3f9225e40d21fcc28d07f10ff672d82731d110fee05794b887f30a2c6fb43a187423d621abcebb0522361a0a4c43d0a15037e2ff948f0dd90146a60807b25f20fe474c94c1040e0fec1f1807b021e0b5402880df06ae48440a4435780f655a20a4c07b25f2081ca60908f2c8e43041ab953b1481014603d810f29824be41fc91f12982014403d92f91b15037e03d810f003e27d41ce814901bd0146364864d00f6043c16a94c1040e0fec97c83f9003e0e341858edd216201444fa89f713de18cc3b889f880a3382c00f80ef21c63e5c0468e6d09fa12c402843fb80f6575a103d4c1004105260098011071a27dc4f789e92dfe387c4f6855b13e616f408c8149031106ae1ce807b0355037e00f838d13ee27d44f789e901be26c2041c07b021e020c1ce801f25aa081c57e8b0515fe5bfc57c43f9859e41f2113c2270c810ede03d8e6f021d0e7e153974f2a550dc650a837109be28421b8ca15141d072e00980112ea1051637e8701077502d600990a122f653ca008c0b51286072c49f8011071a258c1ca810f0c0606dc0d985f52e760512008c1cb127e258c008839f119e0dc44b38633051e252c1d1d73b021d0e7e0e5893f12c606dc0dc817d12ce3a8c48f428f8b5a0a3a1b8c5ad033a0e7c087828f90ee0b7c29796f684d70b6c90688848397072c4b14261827254620e5c73504d6004408388bb23c224e40e5826112cd09ae00888cf04d6258c44d854b059e0cf445d82e1113e23a4044920484d70044a84896284c3098409c870129b20d4c474891f05b21a844974261820e22ec0da81b9067a0d0449c81392ea9072e38381b503720edc09c833a833b1cf4b06401192ba007c30181b7036600442fa889f0b02051634681d4816b180c2fa807b0d1e02d40a283d907ca01ec08781b703663c6a0a2c07b016a06cc1c6810f036e09aa05ac07b021e180c0db81b30bea1a3c05a4093828a061c0a2939b230601ec087809316be2e6c5f0824d0ac606740e583af1cf5072e9cd8be102e22f9491687370dee2f3c9dc933c833b01ec130819d219a17dc03081ee812705148c1807b021e1a040498261035626e40ce85f707aa5434a9d409380f6043c340918301260ebc44883d906e1024e0098145273605c4083807b021e3cdc9bb80d320da016c9e485470aa606242df94c10a020a3c4b7909503964324312835908ce024a147c3e5251e1ac409e414582e2041c2e7807b021e07f4147937720da047c2a385bd028a311c737428f80f6173c083817103fa460c08783af11220b54126974700f6460c1d788910b9e041c0b881fd00f6043c1d782d5049a3eb41c9828e83fb42ccb4681fd04bd0a3e009810717ca0a3c4fb80c309824d4ca0b438b803e16e49d941b1836221321a6c5ed277d042e08595ee86571fec40180e323325d2c0cd42d1802606dc98d42b1a7aa0aba13ecd331ee608347804209802615e490e815b22fa0622054c28b1e1d01c60418bb9020e2ad42bc896301520b3c1048bdd00e248741098be102a6) (ReplayFast.packedGroup 6 0xb7c5a9436d876a1d7437d42a78c56495a0bdc0cf02f50a8631684ac85375634995418991aa06cc2e784870b7e05c4850818d03120114153902d06da0a6c15088a3019e009c358850f0b4231842f145a1a14216fc0b88189008a06cc0c6836d0536228c06780270a1e0a9c81686b1054223542e784870b42178e7fa90611f7e37e4b62800320ba1e4c89587cd1f863e4a2d0c1b30b7e05c40c4818d06da0a8413882a7205a23542f185a10f4a1b02451c17b0d591e962df8171031242841b98a850186033c3d2850116f51b0607b92110d811e962ad84d309ee4edc420882125ce2f1c5ec924916c10db60d985bf02e2062402280d3031a0a9c46a85a128ea0db407045a18b7e01ec46a85a102e206241ac879d11461c922d0c07b0ef216843d284ac8b4301ec2d088590311235646a81b30b7e05c40c493a1008a0f6406945db8da634a42ed48d594761dda469c68f1cb905ee0bd9626919f007c9698bb6919b0e7403d8183110e111a465c53d0b7e04c483d83552286476403992b906e914568a685148eb305c4a5c410f8eb2043a3a8d571021d09a61348750839b09a40e641a984d206a20fec26903f9231e13490f4886b09a421a459384d2164a1f7c3ef021d0fce1f9810e895312a408748c1a6ba043a409c813021d206640c810e80f701ec087452184d2148206dc26901b505961348164917b09a48bf48bb84d2311a15fc2bf021d22be77c810e915309a49a048a784d24a8a349c693021d2296aed810e8c5b18b4087414d84d20532451c2692c8d227e1348f10830309a40c048939252043a448c2691955221e134955690db09a4804486984d23de242cc2692be921461349672907f09a446d483d84d25c4a41dc269232920de134968c8bb317640874835ad5a043a419c269260920aeb2a810e905356540874825904a043a3f9c8cb021d1fc6ac9810e8fd709a49eb47e984d220f23f1d4fd021d1f8613494708f9709a465047c984d24f723d8c26921611e9e13492f88f4b09a49ea47a384d253223cec26926ad1e1613490668ef309a485a477384d242ca344c689021d1dbe134906885470a8c08741c7838e043a150c2a1021d0a7e14f810e853b0a74087429b8536043a14ac295021d0a6614c810e84b7096c0874297852e043a12ec25d021d073e13481ce85db09a417642ef84d20bba12fc26904bd0996134826485670acc08742ad855a043a345c68b021d07260e4810e85530aa408742e785ce043a12cc259021d0cbe85f832f021d1dae39b886882fb462c0be475986be576c173823305591d462df902d09da11e43a8866d19551d462df902d09da47a47bc924a8e831a3c394473f9afa0a1c6c5463991aa080410c8f8485631f1c31c41cd839a0ac2382c677034d1be638084c9067116de2db94070afe1fc22dbd1532b9d0c3e00885b68027004c18746f380263caa188c0130621130600984c087df004c1f743f380260fca254c01309511bb6009928482f3004c0bc46db80264c2215fc013057d1b6600987048183004c06046b98026251a356c013282d1aae00991bc8d27004c95b462d802618b2348c01321151a3e00991c08c83004c773463f80264e5a304c0132e89180600992c48be7004c84e45d980264a622e1c0132a3516ee00996228b6f004cb5945af80264da22c0c0132cd50cce00983328a83004c8eb453d80264b6a294c013254d140600994f28993004c43644bd80261d420bfc01302fd0fe6009911081a7004c06943ed80264aea1cfc01324690dd6009915e86b7004c8e842e9802646ba0c7c013031d08fe00990928413004c39f41ed80261d020d3c0130c11009e009802682670f84099418380f64f541ac804082b742341f6408386b6004c0d3807b021e07b40418111022e004495d815b0306424ca5c818d0b4e1a4c10482eb00e22be454787f315d1082603d82e9021d060e2bc921c82b7020c0f6807b021e056c00a818305d604cc12f95f51cdd060e0ad8073002a020c0f6807b021e03bc12f805d047e57d44b7807b073e043c41e891a82b70144009815b010600448af847d0106061408b811903da01ec08780411a0a12b48618423211225ba0adc013010600448af81850306045c08c811100f60144099820908fa34142a092c101da588a041c1870026056c0398fbb0022475c0d3808283db0e740c3839d2d4e472c0bb95d9034e01ec0878111062a0dd416782eb260e1a4c9d981ed0b2a15e42db921d05a20fe41ef83850b864cb418385f10bf21b6c1cd910f0cc203c42bb84d300e22c145848b0325ce0bd21bac39d02225a9caec807b021e15e4349921d05d33664157930705a212f20f6c07b0d2607520d3c07b021e07c40f68375034e15e41ad907b243a4abc0ad81e70a7a3474264850100f6043c68e828b04e614a417491a10ce233dc1068db88a0301ec08781a706b615e490e815b20f607c40f392af0a7a0dd468e84c90a0209e42c0867124da46841cd45938bea574a2c0cd171de6080478344c989920a342c08d4d03ea34c22c0c20d03ee3dc2264c5930b0208042648f2c8b03160477f45939a46160614885008a7b18bc7b3450199ea36441008d9689d301eca2f41a786ea4e9c0f681f100f614049e081a70a7a3a04274453d802607b41ba80ed0a02069c9e080731c7a06d491994b88a53083c0fc8daa834f)) (q (ReplayFast.packedGroup 6 0x68c38984572961068e2b587290a3e11b20d0c56b01da025c209886508ce1cb43a041898022228c00f80ef055a03d431784fd011a43920afd39d00221bcc8508501016a154c0cf80d9076a51d48ce856b0dfa16f428481710b9e007c14f82970cf60c0c1b6825d01de03d44a88de10e72072c28f8f8b09fa160404681e70db503662de85090b9e0364a6d84811f662322014c193012a041c0d08a5b0052292c0af85ad071a3bf48a582f90dc2590433e818914921b1c46241a182be0e34b168843109a456440281a1079e0b6c5b041a18a2216b4014838d0cca44dcb2086e10cfa062449d893722362e320c4c56b21760474a5883c528ea007c1c6926f0efe051415682cf1df9057e5f28029071a2eac39b91cd16bd00a6083815f04e2041c0148a5b2c5a21344029167173a2d841699192805309c40c98731012a00a48b382df03b900a62de85090b5a09c42e7838d2c5a210c8ac874f070600a20afcbe522ce178a0a2c1710b9e19ec4a88679034204e415f40db8aaa051483640938ad6143406d801100a20c3c0af809313d1057e08e841a81b701ec5258a59148216dc52d83af0ee2036a04ac013012a041c1b7833f0312293452589b1020e01ec52c805102be17aa0c4c10702e2173c0d5824d00f601442df922d05e207f40d18189076e04cc02083e308fd068e0b885cf075e1dc437e88c3236a068ca0c854d23e509360d5833f020e0dbc5da8b9f049a2eec1308bb105e22ecc26380c306e5098639b93cb108245bc0b79207176609845c7424d973e0e341268baf09521b8425d85a902e20e349168109268e20bc43d9395177112a68ce8b9f020e05c4254838d097512a62df84f7245a465c38184a906be51d441244a98aea1bf4008872928ea195c254424d96a616a4008838d0ba6139c42088450fde208440b853d176649243d080c30b12161c23983690496093429f8a9915f514fe17386908a7b0e34a8c855321be12ee5d88e1f177106ae19f89eb0976004403d853d175a0ebc3b886fd118606ac9b791bb01c25064a0782e88a7b01ec4fc83af0ee206ac9b289dc89770cfc29e8ba7176a460c0a984bb172d14f619f853f0a7a460c5cf8b532d9e41ba29fc5a9020e0dbc25d937b175512ee083836f097514f65c78b8d00f60cb45cd433f8a7e0cfc29e8b97174e47845ee453d871a14f4837884d100a0e34adb8b4e8a7f041c29f8a548bd70bc4529453f820e0e34837884d100a56dc520433f820e0cfc1b789f3071a16a46bc96f686df156c2b18a54867f04e48ce84cf2a32030c19f8bad174e131c5d2433fa33a041c1c6833f12a6255c52a8bdf0bd62f7219fc1392a3246741c6855b0b520cfc8ea8b60867f1cdc837884122de4b9c3ab409580260254138833f06de0e7429f8bbb076a1bf497089eb02fb0ed40be453f873a041c3a9801f1b850dbe1c6810706de14fc31682d3169e199452041dd820e0774524462d8b52156c1c696f68bc70e3452c8665173514fe083838d14b62e7429ec34122f10dbe08383b50dfa4b8416f836f02fb4e043d880d702f90dbe1c689e706de26c219fc38d172e0e740838271176a2f7452a83412c5a213440295be812b459c009c011003e2acc009833f0a7a04c429f947502ee1c042bc8355249a178c37094cf156227047c0921d23b241ec8a18aab00fe04241ba92c70129178e009853d02621c0419f853f28ea0d549268177003e2acc4e083550af204c400885af1f0248748ec907b22862ac4555807f06ea1a5404acaad11960254b13453f956a09c45538735002614f4098801f156616b4008838d138216bc558855b1c3e2ab43168843108a456440b93950e9e1b8433e857906aa41ec816887323b2019c557864d21ba2aaa29ecab5067e2aa400f8ab3143a58b442688052c0e007c559833f143a2aa455a962d109a20141388aa72e6a2a7219fc33f0106270219fc01f156628742b1839d154e01ec55a838d0d02588206dc0db27c5004e55a8aa5071a007c5598013143a0cfc554834122ee58b219fc01f1566004c19f8ab50b5a28742b186c0867f0cfc29f8ab5003e2acc0098a1d0ac60ea43b88aa702be2704557902d235218a421a401380221bec19f853d1382004c2f146fb954a007c5598ab70dee1bec558855b23922ad237dc01f15660e34a6786e122962ad2009cab500262adc37d801f156616b41c6839d299e2a9c37082f927291bee00f8ab3156a16b4558855b0d830e743ec4013954a004400945e3955214fc00f8ab315620b7c2f18ab7067e2ad4a3a817704d22abc26f82f50d462a722f1cab50bc62a9229fcaa5003e2acc03d8aa904e22ad455391e1143a14fc556862d109a20141c695b7153918b6008862d156214f629e89c08c5b007c8378ab28bc7007c55985ad071a46148b0888d0dc24664a67906f156114fe03d8aa9156a007c5598aa504e22a9c8f08a1d090e14fc19f884113462ada19fc01f15662ab4552838d067e01ec5548271156a2a9c8f08a1d0a7e210c8ac936a8a7f007c5598ab500221c3c555959b0ece2ac219fc051155a2a9400f8ab309ca2aa416f883b0b9a0e3455a947502ee270419f8a9d0a5a0f2c50e880327fe46643e78ab08a5714ac954885e867f0b7c00f8ab300220cf419f8341151e2874044857927fe4af429f921d1562237c17a8a9d2ad61a8c55745a185aa) (ReplayFast.packedGroup 6 0x1534104878511be04dc122848108fa509c0784029803e004c008804114ae15e404a833d243a4afc1ba8185022e0464a6a8b991f0204ac2aa8b5d011200a455982710fe622945d4862f0186180405688952d6a2f542dd87b30f6e0ba4413888f018a2f8a04ac013003e00a45598021176e0e3404a8ba902da029c89f8b98814f004c00f89f50026007c0208a5706aa1c040988021176e15e4008838d29aa16bc8ec907b22862c145ed8bc300ce596408482e10aba194c9a283cb179a1ffc46591a9102e134c9018bd4812b004c00f8021176e2d7405380950082295c1aa8be104e215e41c6868104d61d2c5f186e107665684439883f2009029e009801f00522acc5cc812900422edc5f0817704e2010452b857900220e345ae82d313ea0f2c9ff87fb0ffa2f6c071916f22b216c48c28be30b9a1cf4340874f0b1606540658bd504d247d40538b051f024afc2a6812f2ad6237a053c1f103ae0bb465f8cc90c923d8a020c0410026007c0109579176d025600f801300422edc96c82708083007c0098021176e0e340148ab3273e2ea45f08b8b04e100a600f801313ea007c0098021176e42840838a5702e20e34014827117522f845ae957900824a845cc88cf024a0f2c3fe87ff22b2470ca5d8bcd05e248b45ea81090d46025479b80a706be079c8d68f750ec23dca053c013003e20944528bc300ce326a04ac013003e00845db802904e22ea40838a5702e201049508b99024a55e41c68b5d119e0f2c3ff8be10ffa4564a5d8bcd245a042407d82f117aa1a8c84687fb0fae42844af895b0022030c06792e505960b342808b0504a2093c0ed81d917b620942af85b1231a1b8c372851708062f0a020c01f002600845db957916ba00a45f08271020e295c1c68be30eee0dcc13586a101ae0d143588b0505ce3fd2014c01f002600845db8107071a2f84a3a9167119e2d7413580b517c50086009801f00f62f84340802107c601041f295331d3100867678013003e01ec5f080210d023bb2010c3d50081004e01480a713d6029c0108029003e0e345dc827102ee004c5dd87310eee18cc340834317622ed42df856b193e22ec7764013804209c404a8013016b05f40644095814e00a40108bb90b5a05dc04a938f20de29349ff8bb4812b029c010802904e22ee42d08681107616b40bb838d1082210c42380e322b2218c3a7858b20d62e3cad08699012a380ca158bb51762137c36e8bb2814f0e7401040958ab62ee417a801b09be2ec41348bb2812725542564021814e024c010809500522eeca258bb8812b008404980a700520e3437e8bb9012a2ed42ad8e1f176216fca848a4d0af200a45da855b0a0a16b41c695b1054a588442086e10cfa038c97491a508e62e3c25584ad06aa04c426983ff0e524984a088160812b00a404a9509149902562d6802900220e34a6786e1272a21fc8cc85d32b362eba028c563229d008604a805100f6029c1c680b50ee20084020843506b2102c20c89f705ba0cb458140218ee2008205ac093032602540878041016a0144010c5bf0041043e1a782c4804301ec01080e112aa1dcc25640b587c601041f280510b7e02d403d409580a216fc03d809507ca0f8c02080b5816a008204ac07b012a01440418011021e22a40998183119a0a042238015001a0074057847d0e8615044a8811e821f043c03d812705d60f84010909b107a1c92093c07b07e20a0c1ac891327c1043e03d80510b7e0f541eb83d900820a0c05ac95526750256041807b014e024c0b681930ee23b3c1ea83d7008211fc1d3889f1b8e3e7c1448fbc8127024ca3a802900f6004c0838a4d0ac62ee408790a102e2029c008838d1c3e02545d88f2127fa14040bd80b50289043e014810f00f627aa087c09328e9029e0148b9f0126029c525808313d1024e00980930129029e2b1813f16a200a45cf807b175616b41c68193271e210442180e322b2029c5d6810f171a1214b68858b13d22e943a7867d0d0a40b45d1410f8ee200441c6834f2a7a04d439787390e76200432040a7a2de22145d540298052004c1c680a7021e16b4093889b079a0f3cb7b8a4b14821ff419587ad0ac209c48ac80c30196162c527935f14a6421c5284127821e029c0148013071a0a3c16d8271148254245a8410f814e00a4009838d16be29640878bab0136038c3fd95b6821f00a4009838d04e20b4c1e640a7814e036603889f6814f00a400983c5071a16b406c88411086213407187ef22b220141e7810f06c205b439a9303272a51d41b486e1014e0adca678b5a821f0e3406c884d100a043c1e740d981b200a400995b10a5e0e3446e810f8052004c1c6828f05b609c45a840d98052004cad8852f20de16b41c6889b079e1ed43fe858b22b21d3437094cf174e0a3c13840a78e6a226c0b685ad0ab641bc98c9621054a210407187ef0a66455c981836706d2029c09382b705f61f7ca2e4029832602542b580290dfa041c1e28011273a02d406c811d0a121404356805f0d710366014919d020e05c42e7810f015a254439e80d8821f00a48ce81071e6e0ed406cc9f71362279c8f089e8816b4e7408e919d0ad61bf42de850902e2173c00890a10de602d428083b50aa6067ca3a80d902be228c05992690b3e120c087818905ce06843b284b723e5068608e85bd0022007c0d080f109fa))) (q (q (ReplayFast.packedGroup 6 0x2cc013437b8b3a16441b8c013031909b6644837118fa09b463c437184f209bc660436d84621caa139c36d1e160a2c139427f84fe32921b6cfa304f209ce7d18dbd04e6366a13fcc7904fe31d21b5cf39084e09e41398da486b3567c600414d80260132041c07b01060f940a680fe85d70dd42bc8774829b053417582efa3ea01ea175c07b01060f941d0425f9e7a37a4145901e81070f7c04182eb04bd031621f80c520150bae1f283430f3e01ea12fd35100f5020e1ef83e500f6097c04182eb0f96061c1b58f6884bf05349fa885b07be0f9c1f2807b05de08bc0c3836d04be044444f8785220a3da212fc25f030e20cc1b58f690f921e8c266835906ae097c3d188330f920d642668edc84bf16e412f831486db01ec19884af1cfa0dae02281012d02227a0a6c3e506ce01ea049c833029a024a1b3c5bf2972097e9d9817504bd0d66269837108b61bba1a7c34f09ba139c5ea434f9786137c5df409190de02421a5cd891b190d0e0228186833f15342a4850f033d0cfe0c394b9007e08fa19dc5bf02f10cb63158045039d02a679a80a904f20cb219ccdf520660a2c7a9432d84e63682195c83306f60c0a187c6710c56441a181c833106e44b412f40a98152370217dc7eb05650bd63f5818685e3004c90a42dd80260e82169c7850be241920a6c14d001a59f2166c013031109067e982411ba50afe26b9226857b2f5c1c88ba4856f041c4d8406d8ac601b4b1642b38026061a152c0130395062e009818a853f4b1c5d34297ac7a00b20c9c395071e2eaa089c391171900b6009801113ba00b4520831116b6044c5ae82a516ae064c5af4113805a290400889dd00260c445ad941f269a5b94a628b5709e62d845aa8b5f16b24b9c42e402d805a2d74089915516a5044e0168b5d0ed200b45ae85b913ba2a742b885e1022649145b087fb2cbe13cc5ac4113953a27740168b5d14762d5c5af93212c0e1fc45a8402d805a2d5c14b80e310820aca016c29f16c2044c2b189dd005a16ac1b087370bae4c044208a9d104245bc1b987550186035c29b924316b10a7e0898b5313ba2d7cb16884101c60a5c5ab802d0136478454e919d169d0a5e0098759153a56cc14f419382262d4c4ee8f9d0059033600993b2811f004c07f404d8342061a016c5ab16a2064c2b1802d16c2175c420916f009a023c54e404da2ce2d3c8c28b5e805b16ac0898b5316a2064c2b180130bae21148e1802d153a459c9c983c9169d00b65a881930ac616ac0898b530bae211c431884d100a21148e188410e7a05dc490891d0026004414b802d169e56841d9869916be39841c288191c06096c17f8301059e0b8457483530c7e0fbc199402d8246038c2b185c106824cdc01295ef20d60f44026802d0b0a05a40b587830ef61e6c066419382262d4c00980111482041c54e8193052e2d5c4ee831116b6098c084811716be4b1c4258b550dc215dc0458b5920f637fc5a78b61035e1bf4b758ae8856758b45af42ad80261d62152c5bf002600440838a9d20de2104071819316a246945a789dd00fe41ea0c9c113052e0e8a047d5071082038c04d8b510326525c047819789624b9a047ca9d02260a5c1d18b572a0e21040718123032e1624a4b86992cae030c4ee8843103a2d64abd8b5516be13842d5867f092a023c1ff84010dc252c45ad429f81362d42089c01300f60a7c54e81132306041c0b88b5f0eb24ddc5208b570ac64f2c42191592ab22d4429082bd208d0a7e4ee808314820a7c5a8950916bd0a7e03d83a916c227740418a4120ee158c5a7834b2bb22ba45ab93b923ea1e9c16e965316be139400d8edd16aa13c4973429780262d4cad98b5704ea2134402960716bd0a0e0098fc68503004c7624277867a1c2213ac5ab2e0d09c60338638817f09d405f42698dfe500a130d67f0df1037e2f780de801f00740074251845a13a2127d0e7041104ce32c8132807b00f4ae0417d836e05f2126c5bd08e108269ad82a883ff0c74997407f80fe01cc0bcc23f031904b62e183ed228a04b483686ed062e061c1b5817883e7111413b415582aa25d20e1c013038507761ca887683b7579434941d981961a9429141cb9b320aca0d5c5950bc9068e00881712e4e4d4c35641a1855e1fac9ad419f80ca009a0cacd591ade1d1c6b54189831207cc1428e4e831307cc747828b1c950616443829c830705fc1c4417d8c761c120bdc70107350586311844a82bf3aec6c3828b1ca5051610281ff1a7904de66e8cdf0c9104d6359968482670d4c8fb4097886e025a093cf45087a3492087c2e90ed903ee0f8875b107205541af40c5887a10e46a440b58af2047a056c58f0aad029ea249062812b045c1ba97210c11010667886bf19d900a62d488aa80431c1c19d4013803e004c4fa8013003e010452b8579012a0cf490e80a7005207ac053801f002600845db804114ae025401491b7228615e419e813123b21c0419b833906d6436cab188730be21982053c013003e010452b809500422edc01491b722860cf48f281310af214d41e140298026007c0208a57012a0cf42bc92bf023200a42f688948053007c009804114ae3e042aa80890af2535404a833d243a07bc014865d0c5e0912014c013003e010452b92bf0052022404a833d002200842bc94d5243a07bca3a8375030a045c7c0812b0a9e) (ReplayFast.packedGroup 6 0x4c26046f980264eba126c01304991bce0098d1c8ddf004caa844db8026136a376c01311811bae00988128dbb004c69646db802620620d4c0130351055600981548d83004c45746b98026351a356c013262d076e00981da8d2b004c7ff432f80260cba0c0c0130301093e009824e8d27004c44942af80260aba204c0130811086e009821a8d23004ca5c4687802655b233dc013275519e600996d48ce7004cb40466580265832330c01310691976009961c8cb3004c8cf4643802631aa320c0131f6d0fe600983f88c73004c8994637802645b2319c0132225063e009818e83db004c0f6462f802636b2316c0131bbd18360098cd88be3004c66b45eb802640722f2c0131bb1178e0098cd08bc3004c6ed45c3802638b22ddc013200116de00990188b5f004c81445a58026354a2d0c0131d71167e00990248b2f004c66745858026409a2c0c0131fa115fe0098de28aef004c81b4573802638c22b6c0131d81075600981d48abb004c792454f802633522a6c01319a51506009901a8a7f004c75b453d802631b229ac01318dd0e1e0098386870b004c1c2453380263542297c0132055148e0098f5a8a43004c7e6451180263772286c0131b0114160098f3289d3004c70c44e18026398a26bc0131d1d13360098d0a897f004c80144bb80263aa225bc0131b9512ce0098d3a8963004c71744af802635ca1c4c01307110e06009838087fb004c7d543fb80263e92181c0131c390bd60098f94854f004c8174289802640c2120c01300f603fc0bb827b009a0902142c285051211fa13dc01300f60bbc3f5938681ff013407f801300f61a047768ec505de0bd413d83fc81ff01340098853054e327c2df8bab00f60c0c01680ff1b290a9e03d82ef0f4e3bb213dc01307f6221a07fc01305ea03fa136c013054e23ac336866f04f609b42d244ad85224152225c599089511f623e9572825704ac01344a980263aea104c013041112160098f0c888f18440fc9102883718dc3dd864328c24902128c01327b5086603d821910b6111a10cc01304a208621e4cd6b20b608147c8421980f60f2420d870b052208646b5441b80f6106c1488d8e831b37bc13c8fb4830f004c0c3818d0b221832241d2832c79000689087d30f32027c25980b7000200e2240c43725690aee15d802c88ff004c75f40bd817a1e2a238c0131b3d116e0098ebc8897165c2ce81770605111e7de82911b8d0a3e1ca828e888b004c120444396ce2dc45c18a4516c647845c043e3807e0f8a21ac59910dd046e08d8d21086a34ac68d4435842221e2213cdab1ed6124c7b8428781460a1a20dcd6b209a416c6fb81371f21086610c905a883308cca09440b813e029a082c40b20ba416c35d8fee814f00d405340af815e0412209c11f1016011c841440bad8a3fcc35b86c51fe9100e022898c80f31fa403c42778ff6217c43a827707a10fc63b483c087d7455400f43e7830e50140c642738ce2495a120c273048109c61388d0c87cb08c494943e38ad650220c4d04d0d8a41220c2cb9f07262ee2026c08300f6004c026801300f6020c1f0818905de16fc0c693b302ea06121f0c3e11d7e3a641428d8a87c30f84148873e87c33a3c1448d8087bf4acc8b990c287af5c8c1eb86c50d7640ea1ebc3d72071097637486eb0a0209740d3435184ce1acc9b1428d8b1e16443244203a7de3d3c35b828d1cad05765868a31162e542454841378c1e04da08dcd21041e080a02cc1310a1204642de93f323ca15b42d7948902360d440ae805924fd05ee1aa817a87b31dbca4041df806210f402787c303bd0f5e35f903e879b0f3436186bd1ea50f367a486b71e950ede0b886ad03f60632179d64f0afe0faa0ffc1ff259d04160828266855300dc30a84930d0d0a1e01580b684e709cc1448285002640d2139cdf7050e084e0098de483973f147e4843d1a710516398867f0d9504de21e8637076e1952052c43d0c1e5864052412fa0864a547ed40d9a1ae441a042c2a9271a072a031c06300c23904aaf407984e63e8a00fc5b9003e0044042807f00f227aa042c01101b204ba03cc0110ed203642dc96e5003e01fc18a8177077e467c1798079010a08fa06cc3d72dca0d741aa89d9026e0f54109871d0ae6172408383c101b23f540a283d881b304dcb72810706aa0f0401680d90b720d7419e934d003e0bb4179897909e61f8c35883cd17b20af413543d9998a19247ae43d786ba04dc19e8b072dca16e40168b0904d60e541c887e315f10f5616d802c826f0d7457d89d904265b9438e835506ba4d342b989eb09e61da43588c99078204dc81d8d5b040a3df2109c01f274d04be2b98163025e084a1e7c35310e50ceeb53833a879b1a8c8108e3301965cba132c5ef04c90f2680b82911bad0a3610881f91a61097e12f83c905220a346cd43c9a8b63cc21e2cf511e06081469343c38e46503439242038406086468a43b7887a215c3c7932a875f09e4744436d845a0db21d4c39117410e9e4d88123024a270a13fc27f194a0a141458ca285f3209c25f42c580263f4a112c673136208941ca828f1381089617c85ad0ea60b144f389c107460894b2742f98b5a1cc41e285d10ea60be4380835513824c0422187772c0e27a4b4d83a30dc258521d0c59d10de08fa1cec5090a1e551a1c6c0130a124acc2ce94b88707)) (q (ReplayFast.packedGroup 6 0x380a059c02702fe096405942f98116007a170c39508fd0b7e2c78370851f11ac00f42639dd23b8c21c8ed88333032c26f86a31e8e066c0cc96110a72162425c41d983b2162c06581d903324bd42c387b30a6e0be20d8c479028f4b7400f413189061512092c2af0412021e315868c80e347d41ca83c2803f01c44f18517003e04c45e1856305c204941a08071010e06c42968f5f0ffe470c2d88146803f007c0438263076a48645274071803e021c03881131555021e0438ba0836306c408382628363145c17081b10682293a0d8c263003e021c0d881a914c506c61318517003e4c4c5e182df03620e545e241b18a2e158c043801f07a6200c8cc95b1141a044c6084087803e021c18c412983624952043cbc50a2e098c09482e123c2021c4da426380e22aaa094c07115560044156851705c21304094834102622f0c1ed856323c2175c4268805231e2de2094c1290ed22f0a094c4c1055a0d9c28b8a7714f229f42ad83911c3d044e39e83b508123d84a63863680e3044c5c883490a2e27b4094826300e25ba45d04263870a0d2428b8a7d2dd2298a094cb55070a293c5e289ed003e0674188851706921bfc16d8129051e098c0848bbd1782139433f855b0a0e176ca3d86e10c9a0cf489243858692145c1dc82db16a90d2600f8319a6262f0a170c113172104c6989801e8227044c00fc01f178d044e18c9313178a0c3428b8bc302da2e8439e95a102ee0ecc0ce8385070e0bfc18086990cee04c44f686ff06921b6c1c582e105b62bbc1a983ef0c7e044a1c5c56300362ef2098c9ed033a0ecc52783550e0e1734098857907e23e042c8909686930e54340886908fd05b644d816d07221cd42a582e12a12468c07187ef0692455a18cd19d1555007e18c838b003d0c665e28bc30632293c25d962c8633126400fc3a90b720c645e285b50ae2181c00f8519138a145c50193211415146628c8bbf15561a7cb5284d582ce0c5200fc04d003e145c5318a77072213545df84f31369181e0268571003e28ecada89b115562efc3488167112d16d63b483a9978a145c1d4804d0ea61ddc14043bb809a0eea2d8ca0b021220aa28cc4f3248910a6214809a8a2f01345d74499978612645e2906f097721048b7888516a912660bb93ff1781121609283410b6256bcabf918f0cfe16242c5816b0ff61ff43ff80e3103a45648e195ef0e924cdc063810d8a26043424c87970065113e1c894bb05b647b2209c04d26190fc603f907a87871a1423f43b98252158c1a0947a86bf0d0c0e84333809a0f0a052cf9b014a3e62197c04d15d62bd41c88aec82a705dc0f6414b950e2b8404d8c18824301345db411385ce1c2c12d8332819301340a9835f01922a940a98a49074a04842de811315ee0d1425d8b991736152c1ca87e3171904861d281130192054c57b814b00ce0cbc5608abf157a287c2d885632c5a0d140348eb5108621146478c91157242348e1860715760acc6bf81090a32051c28b86e102420ffc2469127089e3ab2197cb9b065e29242d883450abe0acc08491fd23861ffc455918f16c90cbe5fe8bff14be16b41a288ab227a12ec0848be9072a098a0a5c1130192054c57b8aa502962ff45ff8a5f0b5a0d143c3414b95ee054c0648113154a052cae58a6118020d14910414b82a603245528a4902262bdc1a281230abe052c8e188452c5a2e62089c15315ee16e4a628a3b0226019c19783b9009a4c4c92380ed07e219621dcc04d147653145f68a5d0aca2fc40268bef0802194c271815b10290cbe34b85670b6a03b41974113809a53140a98b8f14922bdc1a28d0900d22e42064c01102a62bdc0648cb707490326064872b0b4e0acc033810902a629240a187691731032602682b321422bdc3b486f902263cdc26785530772079c23d87770ec2134406442ed809a0bb21dcc113056603bc1a183b710b20a52089caf705661da415680d728ae03243bf8d2f042a03ac138846b1711032602687690de611ec3bb8113232e41948c580c8822701342048b8f02262e6a0a9c15300220d9a0a9c04d003e2bdc159810902322e3c5528b9b172e2e640a982e11136156c5c695b110961bfc421884d108e1b845c9908d100a218c96384e50cfe145c5c886d307fe022c326965d224d0e960268b8e86cf15e409642ef809a0d7a169c011002a00349a9818e84f703f42094219809a0ee2041c2e7055d01ee2688d54809b013403d808304320372120c5ef1e110866177808300f60d9c24240ff88fe0a2435b857681070904041807b01f20a0441e895501fe05dc13d82d304960862169c3270cf601ec1d282d305650c9e0d580cc8027004c19347438026311203cc01300f10f8600983e087cf004c1f343b780260eda0c8c01303210dae009836a8e83004cafe40858026021213fc01304fd1cfe009971482f3004c0bc473b8026432a054c01301510ce60098338867f004c19f415f8026057a39cc013274d0656009819484bf004c12f472f802636fa0d0c01303410d9e00983668e57004c9d0434380260d0a03fc01300fd06ae00981aa8e1f004c7b441838026060a385c0130ea10cee009833a8e13004c624470580263982381c01329d9073600981cc833b004c0ce46078026181a1abc01306ad056e009815a8bf7004c2fd431180260c4237fc0132b651bee009899a8983) (q (ReplayFast.packedGroup 6 0x246048859905bd02b639c837b056600fc37d80f500ee114423283f904f602b41f3412d849e0acc8b3919d042a0dca005c6fb0566061c00581cd05de05640968058839b093c0c380ef0566459c10a4187830e002a0e5c60100b1061e0e885cb01de0acc0e5824f0156085406681870b2216f42df82ef24460c8c190921b1262130c2ab801f101255bc390871f2e72426435f8ee8839703bc12780ab03a2172c15981cd030e072c177837b019a1c3c18d87010b7a488c49884c30aae1c7c76741d183a203342de800b01de0acc12780ab01ca061c91141d181de0acc19688590cc1061e07782b30222045c12782d100be07340e580cd02ee163c0c381ff0f361c3a0e5c6ed18a23c62060c2190cd20302005c0ef039e0acc084824f042a03342de85bf039a096c005829d2a2a552ca9a97372c86449c18c801f15fe2c0c9638b04801703bc127800b0566085406685bf039e0a941a181d1039643920e6c1cd10a20a9210ac7a30cc1072e07785ed21c20854152877f2bc6449c392801f097644941d980fb03960f5432e40fb95ee0c2432e8aff145e14b4582400b81de073c37d82b3049e02ac00582a50686578c0e882610a020dd41f3964b0b2a1c3c392930f056d002e12781cf0cb203bc15982bb001604741bd80fb0d2216fc2cc85a3276903ee33888eb2a9654d434697372c863e9c25d86fd0e52151c07d8f2320c903eeaa1865d28ae03ea15dc24f0ce203bc05581cf0df60acc130850106ea009c11f83e702021a442ca870f0d1a4c3c7d382b78dea12ea127c24f06860822130c0ef00b641e415b800b01de017400a826105750cb615290a504110aee00b800b056619cc8cb42b780b203bc02e833101923aac74f8e6484cb18dc2eb877b098e1d42077c0ef00b1073e18a859d039e05dc2dc85c90b46021415983432bc643941a183eb0b7218c486783e6839f05dc0ba82b3096a0d0c19681cf04ca0aba13bc6fd097508962da867f0b61064e38e9078802711ac009801e830b064c0c241dd8df246aa0d6c69707bd04de008823e820f10f400f405980b2279c0ee86e3020e06b428c834113ee4c4c89e8a05026e4c920eec519020e06b44fb8177262607744f985bd0316042403689f483bb27dc0d681070a321b8c9898361114200944fa4107820e27040d685190682041c02c813f074e27e44fb918511121f94b478731217a0aec93541ad9362041c4e081ad044a14644fb816d13d106b60bb81ad27fe27ca0d6c2250dc605dc348851920de210c40e884101c6156c4fb85ad00b222844f3889d13de00b46bc857b20d657bc27282b70cfe006c2ed849502d205ac06386350d36183caf5410b854a5534104407d80fa007a012c3410abe171c8c3906f077258dc036802502d621043f380e3035a042a02cc733136201643808519020e27dc4e089f502464c4c923857113f2134c39881dd0fa627bc2d9867f005a35e4378827723991f4e1d195b513d222644f8473380b208961f589f480b3146402c89f70e6608944fc473380b227dcb16884122de27e4442802c80b327dc008873300b226c4b16884101c616f408389c1013603344f447338a3227dc083873302da2702399c9e913ee14644f9906f108e218cad086990e660e8c6bc890a8e6705dc07c83708dc7041c4e042b78e661b8c3d741078a320adc98989f513ee041c4d887d32c5a21344028f5f00590ade15b89f913ee1f4c3988d7921791f4e3e989e68aa30e4439a85508fa727dc8b3919d0a321f4c3ef839105021da425d47df8ed228123e9d1670fa627cc8ce89f720de21048b787df13c2221450447dfa33a14644fb85d107221f6625d82808fa705c43e5c5bd06e11f268e792548d03048c2b1834528f510ae215801e85c31a04170456f8ade007a3e2c4d309c6051a0b6d6e902d9088e11197010549031606290108af716242bd926720d50136026943e88870134221415d809a05720c2c04d030903ee02680fa81b7013406d4373809a0dca3e1c04d19311ede02693708f6b01349b647b3809a317a3d6c04d17e51e960268c228d07013434147a1809a511a3cfc04d125919a602686688f3701343e2478f809a5aaa3c2c04d2e351e0e02694688ef7013458a4777809a2fd23b9c04d17611dc60268aca8edf01346154767809a30c23adc04d17651d660268c368eaf01345b74755809a29b23a8c04d16211d3e0268c088e9b0134566474b809a30ca395c04d18151c2e0268a6e8dff013461c469f809a30d2342c04d187d19ee0268c3a8cbb013457d463f809a2a4231bc04d1625181e0268b168baf013458c45b5809a29aa2d8c04d14e5161e0268a708a97013453a4545809a28c229cc04d173d14de0268be68a5701346034519809a27aa28bc04d1771141e0268bb48983013452644bb809a1dda25cc04d18810efe02683be893301345ba4483809a2dc21f8c04d16e50fbe0268a4287b7013456843d3809a2b3a1e1c04d15850f060268ad2877b013456a43af809a2aa21d4c04d14450e2e02683c0870f01341de4385809a2eea1b3c04d16ed0d260268c0e863307c4870883885f70c7caf942f18cba416216cc3af1b1d0b362ba9716826f568c4fb40f98b7e47d416685bf05660bc416e885910b6255407c883d03e21e9c6c58e6d1a223b5409b8ee4859b0f8417d82cc82ff0b64351801b0a56) (ReplayFast.packedGroup 6 0x16f415982ad0ec20d34070941528660752067c07f02e2069426785530df213443b080cf01ba038603f82b3036601141db8165052903760b8807f034a1be4267855309a21d841b885bd055a1a9c15983b50a8e5c9c89481d526a6099a067c6f9099e154c26582bb01dd02ce128830f088901fe0b88315055a12ec05980d70d6201fc06e80cf05ce042c15283030c3e03a41d540cf81ae030c0b88315097606ec1b885bd0566002c13280e7019e07540db83ed01c211ec88f837681c30bbc17d9180819f002c07382ad2a964384af9407f8166035c3588171062a12ec15983710b7a0ab40228183131a01fc35a870d0e32578c043836d020901fe0d982b3008a034c0598183254a033c4c682ad02e20c5425d80e106e216f41f6964b01ae1ac414192d104d201fc8b3832707e60724177407f855a05c418a83710b7a06ec05980d7056642840d9804501a6060c952898d018612ec1dd80db06a61c8c03f82651b5215d40758b890759060e15682b302e20c5425d80b3019e42840d980e106e216f41f6964b008a17cc06985910506173c0ee81830776020c39280db22560cda041c6b52bc6021c04141dd855a0acc0b88315097602cc06780e101ae1ac414a93f50016041409cc2370cbe1812070d1f507b20382059c17106e216f415980b3008a068a059c17105060dcc32184cf02725c9c9e78315097606ec15986f921420ab406e80b3007e22940f382ef08f619720ddc17106e216f418a82b30df20ab40dd951901ae07742a984cb09a212ec00f880912d2505416f850306360c640ea431b837605c418a86f92a32154c06b84cb06e216f40ee82ad097613444b482df0a060a0c1b986430566202400f8045076e0c66a1e827a85bf0ab400580ef0e8208cc08542b582e20c5415694b7001506ee0b88315055a06ec15a800b01ee023425d82de856b06ec0b88315056612ec15a8319052a1e741f282ec86330acc0b883710b7a06cc15695392566011418a84bb01c20edc17380e71a5e11ac16f42b582e20c5415a87d909761ac4777831398c20e44184d2e717590b7e5c48ee2856b0ab40b883150976037417381bb05660a0c37c90a122ce190c0f383ed056a039c177847b01f63ad215ad3cf198602ca0ddc17106e216f418a82b305061be485082ad05be007c25d81bb01da03ac1b984cf279e0ec4b938643056a037405982e7008e0bbc00f937f2e0211ec07d8e2b1a9e3cbc8df900e81bb47d406e42b5808a4acc059883d26fd06ee0b8831505be007c25d83710b7a0acc156800b0df61d040f8808d01de033c18180452566263410f85f301a60c2415a830d03750c2615982df003e002c0468303008a05c418a84bb0e821bec4c683ed06e216f4b2586b1064e23ac082430381de002c85082ad054a0824085954b214a33bc8b381ee85bf05c418a82ad28990aee0b883710b7a0acc01f80e903450ad63c783868537040405a872910e64cba05ac56b01690a4e2bc85292ac20e7a13dc7db1a2509860bb8388849f33e41488d5e848b4fb4140424182e20acc01f8632843b17d4301868c842b16a4418420587222c1a0ffc53903bf04842608051075d0746b9782bd05b6577a0e7c1b30b7e0d0c0bc41bb9a2639c477481df1db1061e2df81818df2129a0accfdd087a3f920abc56b223a14020aac1b30e2612f4a58964b0dbd05368f1837082930ad4016409185b60e5a045c29b000500c60c080310116061c0a480130502055404891f4829300c40458671274902463388187094613dc00f815902ae024425d40318a1a00c4343408b85ba00c60c3814d030200c441e80128063134c0a682cf0376074433e808b05261f5443084cd039e18bc02781870bc200c407584af042a18b421e820500d61e243e394370d9d022e0a684cd039e07440ff8dc9030e05340098149030203ac04541498c56007c20980eb09ee170c25884e92842229c0a48303058615ca0ffc4cd03a218ac0e7818700b207fc10e80130482007c27b88a709c2091416382c107f90916285872e8483061c07e421d83a208566e4814c83ff23ac0e8c4cd039e061c0e8814d08fe004c14080fd03fe167c209801f09e21adc2c296d70b6d07fe00f841301d613c40ff840710221e4410a84b109d208149954215880e20443c896b103e20bb20ffc62d0d6e15fcb6b85e483a320f40a641cf829a08741764187830e255416e4187830e255404741cd8e2a09120c3c14d082618a40a69421094250940784181882605320a7c46d003d05361f0814f0299056630685e3087a14d20abc53d0b2e10f42f8415589f247d20a7c85101dd03f6266845b087a1682048c32b0301022e258843d0b85002e04882b3001600fc0e786fb00fe022c1bd83e30976173437e886f074251f419f8633029e03f422987288117002c37d805900e60cfc045807f0122073c15984bb0dfa053c1cd835f04825cdc152414fabc604b61528627021501fe02c809100160acc83982a51f4e1bec12786710d1e04b4045807f029e055c18990fd12f904b6048800b056641cc1528fa70df6093c338868f06f60f8c09685bd07f210d41b8412d8122002c1599073054a3e9c12786710df6489426d868c81eb03d402c40ad8c7e15143bd95030c0d02460058739056600fc12782ef06f61c041f18155025a024403b80ad05a202ac07e921b2875))))) (q (q (q (ReplayFast.packedGroup 6 0xe860d18696873f19fca4f407380e6292a0a0c5d1028214e21cdc0270992554a1cac5d10283052c5c640c9a0de211c431855b02824984425853b0e8e03240f9430980f64c4c1c383bf0d620c2476643878b7215c419b85de83970d3c0e580f286f71bacb9b42f7887a053a039c011039a0acc08482f700ce022403982f915f20cec5d3910917450bde29c83eb029641ec5c6424d830a00c20a5cbab00f609345d4839500222a9c0a58a4b039a2e9c0d78af905ce0bdc1ae87850cb109361c3839b049a0dec525439b870e00440e68ba907362ea49928a4a8737052c51042f781120bda1c3c07b174e2ea42d4855b154e0e1c8c3858b17525bdc8ea8b6b2c3e1aec2fd853e870f0c341c3853e871310ac190437786a615e404492de86830d041bb837b07120e3e08482b2871316e41c484d520fd0e262ac856506ff068c2ef437b82962ea21bbc07b154d07661ac86970bbe12ac253856f0d16011c195414b829607641bd837683b3052c1a0962d109a20148c7807b0ba20c3409f8927154200940ec85bd0885052e0a5837b87aa0ee20a5c07b07aa47841a0813f02520f4426984e709be13943fd880315be2b64071919908f216fc253906f0622052a1bbc07b158d0dce284815686df07cc215801e81ef10ac265405981ee0162078c0f100b10c0e181805885f70bec02c408d811a016203bc07700b10be617c805886b313e402c434f89da016219bc4f300b103ae075805881d303a402c40ed81da0162040c08100b10b9e173805880eb01d402c40d581aa0162039c07300b10346068805881cf039c02c407b80f6016206bc0d71ac105e62df817885d70d74175424f849e169216cc5990741097e16c8280831b06342d7407980f2097a15ec2bd0eb50afe06690ac842723441094135a22a04d2111c223289d08562ad821480e3121c038428783f2106a137c26f050d008e2d582be801f008c00740af86fe02ba198c43708390cae21b8422864710dc20f401f88de007a190c467003d0c76234801e8637115c00f431988b2007a188c40d003d0c3e208801e860713dc00f42fb89e2007a16fc44d003d0b2e224801e811b023400f42c9881e007a15dc417003d0ad632b801e84fb196c00f427188be007a134c465003d099622a801e8483118c00f422d88ba007a03bc077003d08762b4801e840310bc00f41fd885a007a0f9c575003d07ae2b281f283bb004430441d980da32bc8b241d7872a00c20e6c31100b106ee37782610766419202bc3c507d2084402b41a98cbe007a0d1c01f09f601620d0c06303d50226044805883071a940ec416589ea007a0acd389088d03ce079805882730abc16880ee82270c74ac840d9804e11f411f80d8820f11ac00f8107022605646a04113887210fc69f410788d6007c7f28d4308763f7a070c7130399037682d80db9ad610f482640d781ae3bec7a682010e3a3ca206bc20d03ee3e1c38e8f6c81a70e3c01840cf834a2f52064c43d0bb503162358106810713bc00f407f9b4235c44c08d9080f701fc8ce817106e216f4159831521420ab403d80d7019206cc95983ed0226020c07580e72a72033c17381e705de34bc235801f1712343413880fb0189033e3d181850d59020e159807b00fe044c04187a30341020e00582b300f6032403f811302e20dc42de82ad0392033c04186b51e31033e06481b3056601ec03f83ed02e20dc42de82ad01ae030c8ce85a7062a034c20c80f709a6033c070802c81a7002c06482b302e20dc42de81b307da0114069807b00fe044c06b80c3233a169c18a82ad0272036c39291172dae2e2427e92b3019e0374969901281bb13f43d281652089033e01681a3108221344108805019e53e43b98b931ebe2942067c75b14a63d7c5ca40c980f601fc15680cf0192044c37640c9855a01fc03d80cf01ae030c8ce817106e216f42d3831505660b3c17380c901ba06dc12583ed005a03840d281a310821f5c16482cb03ae1a8c58040dd80fe467485082ad00f6033c17381e701ce03ac16780d7018605c41b885bd0b4e0c5415981d50cfa545410e83ed005a037432680e1030606962728ec283071b4c69481a281c32f540908bcd1f522f8206ec2ef023611ac1a780fb0cba2c143e48a2e819f06a48fa87a303a901ee03f817105660ab42e79727034a0ed403d91f5019e07f40ea40cf819e0ad403d82ed099e15542a382b30f3a08c4116872880f7033c15a82b300f606cc0228295076d01ee06782b505ce060c0b8831500fe133c06e82cf034a0ed42a9972706e216f42d382b30df20ab407081d50cfa545410e83b71986134c03d864d0da6219c8cc81a3179a2ea45f0887d0241068e1b785d4830705c418a828300fe133c2aa80dd0eca033c15a85530a8e5c9c15986f921420ab4389872d00f603c423393e880f703b403d40e1819e0ad414c8171062a01fc267855505ce03748ce80c92142079c16781a5076a151cb9393cf06e216f42d382b3055a068c12082ef1986011c39484d309fa00b4326843701c20dbc2ea884710c61b443518ba50eb6294c8f08bd682cb1d2c35183f081c303840b2874b07e21eb43bd86a304f905961a0818302ca2c8462a8359084d060e5878c1316d2075c2134165872221f437985bb0c3a1572070ca890b0e29fc43e8a6481bb033c15a807f02e206941da972706e2) (ReplayFast.packedGroup 6 0x383c04f93c11cb6091401a8299016e3a243cb879300021eec777899728863bc473882c1050e179c77481f50e2e3ad2048c08d00b101a6140861f0c4201a201ccee3005e02442388e7f018600e406280970f721f340a08ead02664ac4a218edf0566448411c8e08826704cc0a0c0970f721f3406280c3007200bc04884711ca639fc10781f51db639a4a21911f1dbe448470440978122394c04b8ed1005e11c401e40c58186024472980971a1a031410681338e3a3ab2061c0c31d2a04cc76f95e7248e12ea099c0911ca6025c768802f08e207043dc87cd1cfe0ac48908e691c12447c07380c48187024401780bf859e082205dc6ef001d025e0488e53017e361c01a802f1cfe028c243809708e202ec3cb87bb132e3b843898ee2817f025c9fb8d0d005e02442388e531cfe02fc6c380c31c12447c73482551dbe18ecaf38692817f00bc0488208812f024401781d50c5202fc04b934f0565025e01784a91cfe024423881d51b0e028c7298edb0c2200d40e287b90f9a04cc04b95350b7a0afa099c2570cc61a3205fc091005e075476d80bf08e2325464b84a5061e059477184bb03e61bf40998ec90eba1f741d1802f0952003c04b81b9047d04ce100886f003d02fe0488e530c22194c017809108e2394c73f81d51b0e18a4a1187bf0f3204cc24380be826702440178e7f014611c42108047006638fa048c02f1cfe12a404882791b0d02460488133045e00bc73f82a31dba199c6c380a309520accaf18ee10e8e0aa43bf8ed0826702441518edd02663b6c06281ad1dc61adc76f95e7097504ce048823106bd04c6193800e818b3b6c68680c51da1024602c8e95001600bc73f8221029239a2017cd870262394c0af802f053200e474a80f50dda06f43de87f506c212a4048802c805f04c47298d871dba0a940998d0d018638240a0970f0f7e1e643de87f50262361c0af802f000505060fb82111cd2447c76d402f8262057c15282e7026634340618e091dba394c25484870bba19fc159804707320d8478c85ef0bee1084870802f1cd1030e06180f0826704c41528edd1b0e394c01a815f01ce382404f94490262394c30b8d87006a057c0e2413182660a5414e8e9500b23b740058237026104ce1ab88eb1db904c63638b84814b16e42b785de812f39fc1b18ea080e75684007407190de025a034ceed009b1d1c778403983e2002a014c21b0702003a00ec42b05f60c72007c00f03e201ec039800b05660424014806701da491c5d4801d0286203c1a283c2803b003c0f8800b005203b49238ba9003a16b42d48c188053003c03d8073007200a42dc804c8073003c03983450a7100a65d482b30212007403d807300720f0c014872a80732ea403d8aa700e6003c0f8800b059e1a0200ec01d0b7a003c03d807300722ea4026d313070e0dfc1df86b100d2356c29983130f8500e62b585090b7a0dc42cc801d049a003c0f8800b00220fe4031804d01d651fc269870303221be415980730ba2050426492551cba43dc42282010866205c8e180690ca600e40f5404d8b7a0dc42cc801d0e060acc0088509248e03c45d481570e02050200ec0110ad616f400781f1029621c4005837101da0b649238701072a2ea2007caf9002200740408075047e1f2c57c801d0102004403a823f001e0b9c1b885bf0a722e8c0388baa801f0acc57c801d0102004403a823f06820d4c380807b00e604fc0849353023e0294264850f001e04043d082210b9a220410440398dd2147c150401d803a01345d5401d95f20c241d88ba9115a2104071807300f62a9c0918039003a093409981c705ce00440e582971749013657c8309175216b41d888ad108645641268133038e00e4026807300f62a9c09f82d30ad607242108ba3233619fc37094770e91013601c824d15f204cc0e481c705ce0c245d483b10b7e16f42128bab17462e9c0988441053a2e9406881fa8073093457c81330392071c1738039009a16fc2de8425175604c657c853906820d4c1d88ba3174e19fc200847f201a0f1c7f040a595f20c245d483b10b7a16fc14f8ba2809b2be41268133038e00441a0803905ce0abc1a9870100e604fc052839d0262005c0b9839b009a2202098c01106822be41a98701004e49f4aa09562814b2be412682e700720abc09981c706820d4c38080110316063c057927c807314e4099824d053a19f457c81c700220d040e482e706a61c041848ba900e60ec42b2807b175616b4ad88841109a211c071880510c6139c1ea94c30d9e2a9c326864f0246091c0f181e1005a08fc01388b10262463c8ea850f2c5e2eb45d280c700720ba49f88d3708420324052413395f209341738209054a55241268af905ce0a94104867100e604fc09982d3068216fc1a99737049104ce1268af905ce082405580f3001a0054152867100220c245d485bd0ad605040c7835302660974124837b23350edea1a80ee87630ec45d483b58b720dfa1d8c1a903e60ed41d886e1079e0d021dac08d049a0b9c0d4814106a6091c0f08ba700220fe21cac3950a6d0ec604681a90b5201cc2b1807b0a2a14e4553802d07fe47540cc828f05f60af21a4c23105b90d065c6814b8682052c29c434180e616e4989838706fe491c1ac834106921d3c94f852a82cb15bc0b285de875b11e407b43a780860c8a1bfc56f06fd)) (q (ReplayFast.packedGroup 6 0x16742cc81730b260bb406c82cd00fa080407884ff223a19a403c40198b7e016c34886f923c6129c3358629061e0b3400c80f1075a01dc8a3833e80331674a188019026d016e02c85bf00b611e490f84a70cd618a444882e70d2201c4159405b8b7e451c1a6918b00be016c31d897b0cea069a02fc5bf0d220acc37c91e3118e076202dc1870182451c1a686b10ebe0454a18807b0d220acc078817523c6011c072805f00b619ac469832a822b010c34882b30656146c16c40c1830e0d348a380c10d220acc19f91e300ea19ac03840c1830e0d3424382810182358c8288df10ca2194c08a88c709590456010800326c23d32060c18700b213742738c5d0e96075c06082e700421abc58d864500ad044e1b081ac821f096400740598df6002c02c81b9067d040e5c18c6315c219ec54382db0d0103d6006892b0c5201ec07a80c10b7e008414187030d220e8c2ce8599010a0b9c03881b1020603c407281f300330064034410383620a0c03d8271045a0b7c03b833f02ca0adc10c8e29036a38f447a803909be23c2038c5990b3a011c240832b299e146c008823f00d203c4347807081eb16fc15986f903b103062df868905c902be006803880cb0d6c08740159bd6410c6ae8f7f1e7e09547d8400d801a068c00a4061819a003a00bd167001d005600682fb06060c6c165831904ca008403d82b3008e1cb4032801505ce03d41044015815e21cc15981e703d2005400b80610c8e077408f86330b3243da057c28d06e216742cc83252abd019600682b306360b2c18c802101720b9c07580af0502015c03281d5018206dca70837504b2003c07dc2050cb90306006831b00420c64057830305661cb405c82e704ca0cca057c021001a0c6418d80b905ce0acc02383030596099407d811b18d203043149515084a02bc08c870300220bbc08984c91c520cd2060c00d0632008418d80fb18d2046c05c80eb0566011c03d82fb059609940ea84bb0dfa0304212834d040503ee010800d06320c6c05c80eb06060acc396804700f60b2c132806503aa12ec3c186fd0e5203042c885bd02a2155a060c1b70e0603340cf83511c520862032c021001a0c6418d80b901d60b9c159804700f60c0c1658629053254542128119022a1c0c0668011004e019409d810301f60bbc10c815f0d2902e6121800a815f14249a789da815b0efc0b8402b808e127c28e8322801b00841598047005607540318703019a099c2f7800c80c7127c2de8322801b008400682b3008e00ac0ea824b036e0a0c08480ed05ce0b3c03d80b908421094195834f0d221b040bc87030a12073428d81670b32099c05785f70936018c07f812f026a537419781332085018e00782b700c6030419e8203015a08141e587fb10061fbc8cc83690afa1cd42e98b20805718a4015400d80421bac15282090c5219c42108331001a011c2de882904cd05c679f8deb1c6a40f43b18d5c829705dc3e5412f8b4605dc0b8879e817302e431484a10842064419840b98172120415940b98b720fac09780b8826b06dc359813504ce08642f786d8817302e4159412f804204bc0ea876909d616e41d186b926260efc0168ecd02671a8436b412f8ace42ec02385090b72008421081d5019a4c4c2f785b90b9255949c240c5854a00863188049018a108401082a3025e0c6c9fb8058825f04bc01080c527ea06cc0248631084a4acc0c78421043a1dfca9a94151c36553c3368133037a080403e859b060e098403d8219029506f611f83828267087470d866d282a0fe410e820100fa016c00f80cd06e216640b890f70cd2052a097c0c5256618c40248421074100863188049018a108495983a10efe0b9c15781bd036601243188425018a4acc0c78421043a0e340e482d101aa080402d805d25160abc055807b048e04bc0668371026617340578e29004107263bf81bd05ce03ba097c4bb025d063e00b8115031d06f606292b30c620124210877f036601f41fc40c5818a0aca097c6b1020903160e780170c62012421280c50efe0e34911851b0ce618cc15682830df216640de84a105ce076403a82af01de1b0488e8669056e04ba0dec0c50092073c00b86330efe478c15181b980ea01620d6d72f075d03163bf80490c6206cc0e682e725660cac06241ab8356003a0c5c409001d057e0af8fa0809b013414041658f3e3b3a0afc24b02bd05861d9800e82bf0e0400783631ff1054e0a9800e82af14cc21e85b682970adc76741498366164c0ea40a986d602a435e8470828713041c88a588283004428486fd02ad04f637c892a8267086435983d681eb50b407740c585f20c0c02c40c39ad21b0c6b240b9808e0f9a034c68f223900ae2508420800300040058c9f0072363c15982830df21bec02c80f5007e014c046833f047e25441d38ed904c6123411e87410ee500060008d1300d2363c078802b284a3a2412f80a305ce0a8c05b8e5b0f2e1e4c9e6878d1dd2187c88f8e712be60ac402796af1dde025e31d849a80d300e477686c31dd2000468982811b1e0acc37c802b0522123c49582e700061e5c3dd880d11da3b64023872d0c463bc487289971cb50006b4e8c9f050200e40738d8f05661be4707809f000204f4776892b0d860a442478ee905ce000c31d81610f2e3b644068615017200dc8388c5500d2126a000cd8f01ce) (q (ReplayFast.packedGroup 6 0x20e468082fb28ae50b40498016800b027c002864d03c20a640038035087a341a01ac1e111d60a6417d946d1a02009e005824300f650b2003c8eb03c20a64096800680131844a3240078c220784a33801503c20a6433881fb008e1844700803503c223ac14c81b701d202ac7f5899728ca1ee400280070f56014c0048e43007e009c0808fc10daa054417e40479fba03a471040158d92056400a81e1053219c40fd8e92808707ec08340158d92056436180431fc20054062404382b2005414a80490d86010c6f68f430c22011c07394431c6e3e0c04f81f9014d011e36184d30c9a03cc6af4043802a0b9c14a80490d86011c6d1804319f6355c025804f288236ca021c015052a0124269804301ce1ae437c85bd084a079c07b834c808f005402380c30c22519a061c015052a1b0c72b4047802a0a5402486c309a619340618e1301ce040c691843f05660184023842506de0d32061c0350c220054173829500921b0c0e294650f7e1f0400287990ff2355c00184e31c161b0c073942f088e34c2024c6bd0d86134c3268df5079a1844a3394651c7600140738d570185005636186bd02b200543d8833912aa412a00ac0150d8611fc0ac84d30c9a0bb40248ded05163d0c117824f01e710fc147404989a603c49e182dc802b056436486c309a60c147f087b1054a18c4024877901e6005404641598d921b0c269816502b207fc18287b11c464e8c6e741ff8c9a0ffc2698439051e056404682ec82b3059432683ff09a610e4147860f0d7a1b0c0ff8201052a37d46d194431b6607e40ac81c08403059436186c90c1e10e40ff8dce82cb10e430786c90d7a078414c81ff02ca37420ffc48d006e4bf20b2c64d07fe134c21c81c912f610ac0b241fb8c5206ca0fbc5b900c107d6314954f0376051a0f6c3eb030d005600a842083d70054a2641e7802a0c8a096c0150259069600a81a48217005408541e5802a0892092c0150249033e00a80ce83c700543d34087802a021a0f0c01523e902c600a80b083bb00543db41db802a1ed20ecc0150d05075e00a90f683a30054a8941cf802a43620e5c0152e6d072600a954a83870054a8841bd802a54d20ddc015282906e600a934e836b005439641b3802a1a320d8c015157506b600a8bca834f00543b8419f802a29420cec0150edd064e00a8afe832300542da418f802a2ab20c3c0151799061600a8bce830300545c9413d802a47d41704079802a1dca038c42b0e0e02b40398161027a046c35486a703e60d4c0d4807900e2069c86883210576009a0bcc54918e6339c17b8cea82ef00545e84155a65a0552072c2830566055408080e48167005405982aa81230244005417386ee002a0b8c10f29b5059e3b084ba82cb07cc190415f9fee0b143a38ff282bb01a4293414b8402053a028c36100a102a61b080a8801f052c00741578376003a0aac261001d05461b0832c829b0d840c2414986c20fd209ec73b001d04de1b082bc826b1c3c00741338e0a003a097c19d001d04ae1f9800e82371b6c007411586c22672089c1db001d040e1b0930e81eb4a1c00740e58ce6003a06cd683001d034e2ec800e819b199400740c18c72003a05ac1ed001d02b639e800e81270d84133408582ee003a03cc301001d01c617f800e80d30d841df406586c2086202ac71d03261dd40954031aa8a0a22014c43d19f900661bc800e802b0064181834f0b7e1a4406680150896052401480ed067e01d40054029801e01ec01880d3072612641e080550d3d005600c800d0cf21a24345869102e616642ce8283056616fc0668015010a002c37d8343047e01d40344015803216fc066807b002a0d6407580ed00e2004401484bb015900a600c80ed001a19e42df80cd0d121a2c03d8015069e0c0c1ac84d3005225ec032821920f601e2014c019001a19e4345868906b601c417380ed0d2205d42df80cd2a920a0c03d801506b20d3c18184d30bf20afc0148093067601e602880fc8053003c32280292dae01e402b80fa812710cc3b6864b03ca0862047c45b09ae1afc2b6407d874a04841c282f3075d0146007805103fd01e6384876102ae17aa028c391022629640288be080b718940d9868f02a9005602d801500e218940d98019001a002c3488343056619e411b859d0b3205cc11f868900d303bc05a806880e3006400682a30cf1005603d85bf0032016c006864d06b20d3c18184d300e203ac07682e707461a4415986790e0616742cc861f0532089c04b849b0bfa18f400a871d0e261c6c04a802d03fe07440e14015825e0052038c5bf00b61a442ce85990b4605dc042405b80320d6402d80710412094425d85cd0b7e112c13f886d054901c63f0803100b616fc038826d02ee0612038c5bf01260aba02dc05b06920bb202dc0190606187c45e8273093608c4047405984b6003a00cc5bf029a16fc066805900f23724038805b001e0064173823b04e600c423880d307261374273869f070e1a1200cc05900320bb42df82b30df203d425340798df201e400c85bf00fa129a054c5ad2ca6057203ec5bf0566033412680f480f3006402c85bf27821a4415986f9019a05d42539549015203d2038c5bf0c52060202dc5bf00b60b240c0405b827a16fc0c085bf019a016a02fc103163d016e24e8311061e006402c807b0b7e0a0c34882b301ea) (ReplayFast.packedGroup 6 0x84011802f008212ec38e802d027a01ec00d835d00160d5415982830df20b6c38f867f089e01841468049235a2c140258f7b1f121d84329803b1f1e1a8c5ea404b837a0a640ab404989ca24ca00dc0490096006c52a8a572dea41ba00dc2db009a2acc558852d0ab62a9400d869900e5013633f80b1027a048c8c795af073e1fec3fe87ff100616240b580e3103a470cb1b819b12b6257c5ed80c70abe04348fe404b85b6067c0c3818f0ac6048ca3d4049889e067c89e818e8087001c22d4041a626008c19e802d03ee0e44227826b02ed00be010871f005e0084011813d277600342de8525023a1c443c18011008614241fc911d01e100c633f87a880470084018802f067a01ec09083af0046141ca678b4111721302011c079024213943e7884302b601e409084e50f9e210c40e85b30cfe01ec1d7871d067a010426095030f0e019c02480230eb60bec1b7404980f2048403d83af0a2651dc3d7404186ba197403c855b00161be4167801b0d3200ec3ad817f005900ce7e5870a806300c43b483ae80630fac2609313070a07dc1c387c308510086025802103c23bb2010c02f0042012402580311dda0a64019905f1ea237cc7dc861b008100ce018804b00423bb414c8d8f1cb63a2430880408063012401a8021009208240038ee88043012c024802f00a600840188fef0c5623ac0dd84191be63ee482e8d6701460ae41374021805e012402580530042013431588eb010e06ec20c86630756013c0288ff71fea35147cf8dd3006639dcab3821f1ec9014626986bf1bf215dc7df8d6d014609bc10b87970f2601ec0d1878d0f9a01bc12b813f00a1013e30986bf2e710136029802102be1b24178804d01b608cc005404d84260084826803700a601340f88233043e06547c880150115013610982af020a3ddc02683c91f220654027806b002a02f2029c2a31dd9013639c824106650126024804b805e0132024ceed0502072c337866b0ce2187c0e4864d002201243a2804b072201e4029812109ca201c13a884710c61b4c05f823509361aac01d87c280a701e402581cb0cde19b433586710c9a17242dc814900a604dc36593130709014e03c87c5066e1902025c1c90022187c0e5867102a606f43368133062e41941594049805e3bc2023c07702950106051946480770bec0a340339ba63e7c7228fe3014600ec85c8032805f0acc38b87150e3206d464f802f0a1e14244058178805f1c5438b80410e321c340178245008e189c2f781b51092000477780ed04f60122023c04105ce1c540da80110e1a1c6402381bd036619b4337964327a625449f9811d047e0bbc000813b03ad011e02587150e321c34020802f0e2e0cf407f8649005a01ec02380570cba2a3c07d96f101b22c22025c7150e321c34020802f036a1c5c0dd81d50cee3ddc023805700922c1c0c9867f01b9012600e814f03fa1aba023c0ed0001010e16c837080831c3438b87150e32010c0f0862703760eac00680410c4e06cc0de96432d16004406f85bd023a073c0ba82d906e603ba020c0411999010e38a8717006b3bb474e86c51dd100be1b695e28053189c0d9401581660abc15280210132122c00a8189209a1aec8278c83242e03ba00ac0b3054a00843a1848b01320abc00a8df70d8a1aec33f8df31bf218940be929d05f6100404b823529c616341e3867a802b124c77640098072019c03d80ed01d21bec00582b303e20234044808100ea042411f831506e2169c03185bd0012005476c80270802069c4078190804f1c2c40783d2802b019c37f819d105a100440f88b7000e3f8c71c818d08ee0b8c7da400983ca077440781db0d09001e0f08015000a1afc0038611041600242058027005e37c46fc800d1bde07043dc87c7130236d46f591eb2cb619140b082fb2a1a00a2013c02703c223ac14c812c804f1934013833d005e1c92013c03503c2001c30880050416002420590fb004e00bc3dc8dd70f8e26046da8deb063e045201ac1e1000e1844002820b0012102c6fd802f83c2002400280070416184400a9467037e1ee43e38981004e00bc6c196d70ec20cdc25d402f9b5e379c3b0965a804f078430894670d7e3632004c0050d7e002401380e91c1a009c00480e90ce2383c0d982071c09009e0f0829901de078414c864d001607844758299048626a402e8249015607240f7831f01a604d2004c015005d001e0038009011a078414c800a8013005401780050d7e23ac0048e58802f100437340098ce207ec4758e51001200140f088eb002e391c0138d76802f23ac00380e91bf9002600381e10532002c03a80e90ce207ec475965b045248ec7288dfd061a194c0f088eb0532396c0f087610cb2366c79394630fda0d1a003c0050d7e078447582990c9a001c004800d024e03bc8d880b88013001c4758671002a343421e81fb1e81001e338864d000e07ec1474007800a078447582990c9a003417d8007001247ac68c801719fe347c67a8d15004f00dc4cf90f8802f193446c80171c2e5b5c708401792ee1e243c587c70f2a43e403f40098d7e3d146928e151b4a00dc10b93c4800f07844758299004d00160f08299000a23ac725400583c20a646be81e10ce20a64326800700860784004809d03c20a64003800d013e005c0028e92802f23ac33881e1053219340f882110ca6)))) (q (q (ReplayFast.packedGroup 6 0x1e0018009072201ec09e867f071641040e481bd010a044c6f5860b0c3e18ac81e8f3f000e51940518fb0801f07d41c44009801e002403d803d07d64c4c1c383b5077a152c3ac8123116a0d9a01ec03d007e0144173865c807f000c03d803d059e003c0f88121008a013437e80490e6a0084027803e809b000c27285ab001e00241de884f0a95012600184e50b56003c2d8884f078101160018011039a15e409084e5007a0b3c00780450e6a008402982f9255e01243e78506808b000c1598109002207342bc84e500f619ec3e7804524c221041ff8821002a0132029c0450a0d0146028800e807f012413a403d807a4c4c090807b007d01460f081d9029a11fa01fc0510016022402882b30222045c00586fd06ba15e4007837700ca00d43ba803f0271014600184e52626077c007404f800619fc00781f30af202a2024c0030cfe13942d58843108e456443187490a76589200ec01d0da500fe31581c28053000c06588be801f00241c2800f26260482007c00f03c200f405686fd056600a4024816100e6030405d81c30236012c08088eb0c3e18a40bd94b12446047c01f804f288220e432e404f81a60922024c00f007a0acc0de81c90212078409780ad0092021c0e5804b02ae4194087818b00160baca9b8021067a0f0445985b08093003c0de82b303c200f4056805902ad00a605681e10052074402c816102a900760248866802b1be417d801d01ee039c048400f8006009c00a84e50566042493084050f9e210c846855b08c22104410807b001e170401c82fb009a19fc23f8d8b072e1d1424487f703a61e6405080b6809b000c1e084992aee1a7a013c0f900c10056001807b001e139413a803910820bec410800300c216f41e987672aee120a007c00309ca16ac00a806700f6003c022803901da0acc00581090112009a022c003071e4b1a00ac00309ca00e400a80030ba2002425d84b9005719fc7764015800617440f585cb0b56174c4238863108642342728015059e03ac03086f9056616442de810900564ccc33d867f1c061b4cb2986990c9a036c31b807309a20b9c01085430aa610c401193a90f3a038200ac003015a17440f585cb0b56174c4238863108620742728085009a00540ec815b0da60a1416a8497090611cc4a8401580061bf409780ad03d6172c00680610566005415782a5001603bc2c88045021e0164262829300b60c2a026c5d103d6193407784c5061500f60048384806f000c0f5803389c600e2004c00300f600dc01e804d00120ea402783870eaa25cc019404f8006002403d803d075200dc02685b32602161a004c00307d60024272812080131d4c1f584bb00f6002483d807c809b000c3a980370e6e00f42d883eb0e7e12ec342867b0b5613942ad888300121bdc83d87768093466413a403780061d4c01b84e300f607dc25d8009009241ec1c5804d0e7e15e495781630e4e24f4b3181348093000c01e85b107de161c6dd9171110900de3a980370d621f0c1da84bb1ddd00de17d80030ea600dc25d803d00920dbc00484e505f2161a024c00303520ad432685cb03e61d4c25d804f09ca33a40d08009003a358c024877f01ae181a027c00307e21a143d986a10e621b34976885e803f007c006814e809b008428b403d80f601341da804d007a013c1e0869f03061262027c003009e1d346ff83da809f1d4c25d804f09a6014c004805080a71d2cb1c875680a3000c39885b30cfe07cc23a814502de193440d8875092a1d241ff86e118f6053a027c75309760002026c003007a138c02681eb00710136001803d009a1a7c62d882711164d540fb404d800615942d98731009a048c3ad80030b8a11d462d8583104614c426a8780809b000c3a68dff032e0f6c42e8fcb07a500f601e83ae8093000c0f982fb003a07d4915403d8ea600f401b84bb05f60002020c1b9003900f62e583870006138c3a984bb001204fc01c8c9d05061be41598d8f007a003476c827b092612442448eed0ed607240de861f010a033409580b509362544b2582e7021500f60f081d91dd900ee19b8038806f020c05240038006061201ac2a50216072430f9536800701ec0c78079006a000c0b68060806b00ec0c340038076061c15981090b4e00dc03d8079027a58b4036884101c6000c0d89503101e0d140338af705ce0eda001c2b3021200ec00184bb0b7a06b42d3803700f601e409e818f02da540c01a812f068a134c27381a500e2064a01ac6fd0abe00d48ea802c806b540c407833d078e0322001c037027e01e409e8001001a3b6414083910b7a0acc6c780030f2e1eec01e8e5b2c9604c44758295006a100c3a0403b80f207dc1c893130ed2057201bc19f03da174403c813d00f60acc084819f023200840d68037005e12ec3a082e7082a063c10a884b1cb600b40bb86e511624bda01bc07902da063a017c6fd0b9a0acc08b81110af2004414180610b22025408d810f02c206ac0ab910b053617fc0de812503aa0b9c1af40238e5209dc39240178cfe139413a884710c60b6c367869d0da62134402884322b2207442080e3027a16cc83595ef05ae16242c5816b02d2031c24a84970e920fdc01b8619016e1e5c42a886b0efa19542f480168043008402084bb005e008c19e807b005a006c1aa835d0076061c0d6818f030206bc0c9403b867a) (ReplayFast.packedGroup 5 0x4c00c852110fa1b4c1fd82a304a6218428287d1280200c200cc00309ca13643e28b7c8027000c33f800708fe003c0e5866f0ce2187c0dd80150016004c26c87c5019d004e2a6854f0a42089c36e400f8012000c00a800b0cfe001c23f81c9027a003c00c82a70a420a6400d80132ce21b740b385408037000c0048007003200541ff8031241d00660018009001e002c33f800708fe01ec09e84e309ca13640f9801903ea2b741158a830042006a00cc0030012138c0f984d909ca003c005800700f6004c1c482f915ba08ac541400f8006002c33f800708fe006427184e509b207cc0078b7c803300240018021002a002c33f800708fe04f425f85210a5e0a6415183fb0a221414051820f0c22029a00ac3d50011002e00480030cfe001c23f80150376134c0e4807b027a0064326800b003a0b3c17382a301da21f424d87d9050201cc17d871d03d21bcc5498af300522c6a00ec00b000e00743d984d6803b00240018019000e19fc23f81c9002a06cc338801f05021c4c3ec864d0cde06ec269813d03e206a40f58017003a21f4259858105ea01cc0f7852306fa12da00ec0090006002c09e800d09a6001c33f82db29620acc5c081091d35002e00180190c9a19fc269800b059e0072005c00b0006002433f800708fe00540d986710392006400f80ef04120a0438d8603027a071c0d481eb0ac2034470f805501c9007e1348209046e126a00dc2f907ba007a00cc009000619fc003847f002a06ec09e800d003203f4076808e80330024001867f000e11fc00a81b3027a0084301800d03e6008c02383f90d69005e06a9526802b000c004867f000e11fc313861f0042008c0f985ef027a0054173804302490056004813d001a002c07680fc800f000c004800709760e4409e867f004200bc00a86590016058401a834301ca00b447582db1d31005600180090722008403085bd0566005c27184d903e6006400a80ce803306d40dc86230045005e01c8009027a0e4400384bb056602b4025800909a604f41738003001204f41c880070976008401780610b7a19fc7658161001200b416d8007097601ec00d8cb90006002403d8af7004a005c54988f7163a28cc4798018802f000c004807b0252005c50c402580120e4403d8af711ce2bc45468af3004a28b200cc55f0909001e0038009072200640108003001204f433f874105323bb200cc131001203d400c80ad0b9a04f415986f912a200acb258021005d00ae00480ad027a07540258208800f00241c8813d000e00f401581c9037a06ec0d9812b0cda04cc0988329005a39c477782c31d1100f601e802b8056000a01ec0211f4d)) (q (ReplayFast.packedGroup 4 0x19f4019800b02ce003676c802f1b1d002e008800103d60acc37c801706ea03440b8806520f603b40b94009801e0002002c001004a02ba001c0190002000c00280292986193400c80250072003474c927501da3442002c01b0025000e00d80130036006401881c90002009401485d32986594c4218847000a218c36786990012000437c8003002e07bc1b282e700420fe400e400980320004012801b0052174c42388630d9e1a6442080e30016158400488432ca622c401886f90006005c00a803506ee007a00ac01507f2008a01ac0730136050a018c0370001006e9898001004a00ec01886b103ee01a47664001876a01ec000802d0026002c0cc801a80673b2c6c1802f1d8d009e0f081e308fe0534013400185f60002003c00700bd000e0ad8002801347540044031800e3182017c493000500ae2008002805316ac001402589c6000a011c00718c9008600388f8803f001c583401d800e2c7a00dc00717ad006616d8008802b001c4d54013800e2f82005c00715690006007800b076a000400a85cb0026034415984bb03e609f40a08040802b003c1b7800b8016039c009c6f901ed003e01980028017000c0198090800f001c2dc80610012000c2a8802c800f0024001813d0cfe001c23f800b002a003c326861f039606ec33186710cde) (q (ReplayFast.packedGroup 1 0x7ac0058033001a059c00b800f005600bc6be834b05ce1c4ca588006801f19f400c8e931dae03ac35b8e071da60b1c1118e668017002400d80050006) (ReplayFast.packedGroup 0 0x16807b004e006c00c8001000619f437c80050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31335 : (runProg 6 (evenMask 217) (s31335,get4 s31335 0) p31335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h31 h56 h64 h70 h78 h80 h87 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31335 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,Z7734,(R u1 Z3 1)⟩,⟨Z997,(R Z4848 u8 8),Z997,Z997⟩,⟨Z1742,(R Z5700 u126 126),Z1742,Z1742⟩,⟨(R u113 Z2516 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z179,Z3879,Z179,Z179⟩,⟨Z1107,(R Z5034 u126 126),Z1107,Z1107⟩,⟨(R u109 Z1931 109),(R (R Z6070 u31 31) u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2749 56),(R (R Z7327 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4317 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1293,(R (R Z5345 u26 26) u90 90),Z1293,Z1293⟩,⟨(R Z2099 u120 120),Z6736,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7408,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4552,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1513,(R Z5572 u87 87),Z1513,Z1513⟩,⟨(R u45 Z2306 45),(R (R (R Z6923 u16 16) u70 70) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3323,Z7546,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R Z7773 u31 31),(R u65 Z30 65)⟩,⟨Z1018,Z4926,Z1018,Z1018⟩,⟨Z1780,Z5753,Z1780,Z1780⟩,⟨(R u113 Z2550 113),Z7111,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z3999 u8 8) u26 26) u90 90),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1132,(R Z5224 u87 87),Z1132,Z1132⟩,⟨Z1981,Z6296,Z1981,Z1981⟩,⟨(R u56 Z2796 56),(R (R Z7347 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z512,(R (R (R Z4371 u26 26) u87 87) u90 90),Z512,Z512⟩,⟨Z1392,(R Z5410 u126 126),Z1392,Z1392⟩,⟨Z2202,Z6788,Z2202,Z2202⟩,⟨(R u124 Z3098 124),Z7430,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4676,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u78 Z1559 78),(R (R Z5599 u26 26) u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2326 109),(R Z6941 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3405,(R Z7589 u31 31),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R (R Z7814 u31 31) u64 64),(R u65 Z64 65)⟩,⟨Z1037,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1037,Z1037⟩,⟨Z1858,(R Z5788 u126 126),Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4084,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1160,(R Z5256 u126 126),Z1160,Z1160⟩,⟨Z2028,Z6458,Z2028,Z2028⟩,⟨(R u56 Z2850 56),(R (R Z7367 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z579,(R (R Z4428 u26 26) u90 90),Z579,Z579⟩,⟨Z1419,Z5474,Z1419,Z1419⟩,⟨(R u107 Z2227 107),Z6823,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3151 109),Z7468,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z906,(R (R (R Z4771 u8 8) u26 26) u90 90),Z906,Z906⟩,⟨(R Z1623 u87 87),(R (R Z5619 u26 26) u90 90),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6966 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3496,Z7637,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R Z7850 u64 64),(R u65 Z128 65)⟩,⟨(R Z1090 u87 87),(R Z5000 u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1880,(R Z5852 u126 126),Z1880,Z1880⟩,⟨(R Z2677 u120 120),(R (R Z7310 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4246 u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u56 Z1219 56),(R Z5301 u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2060,(R (R Z6626 u31 31) u64 64),Z2060,Z2060⟩,⟨Z2946,(R (R Z7386 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z615,(R (R Z4452 u26 26) u90 90),Z615,Z615⟩,⟨Z1466,(R (R (R Z5520 u26 26) u87 87) u90 90),Z1466,Z1466⟩,⟨(R u43 Z2247 43),Z6869,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3246,Z7507,Z3246,Z3246⟩⟩,⟨⟨Z970,(R (R Z4815 u8 8) u87 87),Z970,Z970⟩,⟨Z1662,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1662,Z1662⟩,⟨(R Z2484 u80 80),(R Z7005 u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3560,Z7669,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R (R Z7747 u31 31) u64 64),(R u1 Z18 1)⟩,⟨Z1001,(R Z4858 u8 8),Z1001,Z1001⟩,⟨Z1755,Z5710,Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z184,Z3883,Z184,Z184⟩,⟨Z1111,(R Z5049 u126 126),Z1111,Z1111⟩,⟨Z1950,(R (R Z6242 u16 16) u80 80),Z1950,Z1950⟩,⟨Z2770,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z459,Z4324,Z459,Z459⟩,⟨(R Z1305 u90 90),(R (R Z5351 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6769 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3045 107),Z7414,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4572,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1517,(R Z5580 u87 87),Z1517,Z1517⟩,⟨(R u45 Z2310 45),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3351,Z7557,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3686,(R Z7781 u64 64),Z35⟩,⟨Z1023,(R Z4935 u126 126),Z1023,Z1023⟩,⟨(R u43 Z1801 43),Z5761,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2554 113),(R Z7129 u31 31),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4008 u8 8),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1142 u70 70),(R (R Z5237 u26 26) u90 90),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R Z1992 u70 70),Z6332,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2830,(R (R Z7353 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z531 43),(R Z4380 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,(R (R Z5432 u26 26) u90 90),Z1397,Z1397⟩,⟨Z2206,Z6794,Z2206,Z2206⟩,⟨(R u124 Z3102 124),Z7447,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z776,Z4708,Z776,Z776⟩,⟨Z1602,(R (R Z5603 u26 26) u90 90),Z1602,Z1602⟩,⟨(R u45 Z2330 45),(R Z6947 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,Z7601,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R Z7826 u64 64),(R u65 Z71 65)⟩,⟨Z1041,(R (R Z4979 u26 26) u90 90),Z1041,Z1041⟩,⟨Z1864,Z5797,Z1864,Z1864⟩,⟨(R u113 Z2617 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z318,Z4120,Z318,Z318⟩,⟨(R Z1169 u31 31),Z5268,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2043,Z6478,Z2043,Z2043⟩,⟨(R u56 Z2859 56),(R (R (R Z7371 u16 16) u31 31) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z589,(R (R Z4436 u26 26) u90 90),Z589,Z589⟩,⟨(R (R Z1437 u26 26) u60 60),Z5487,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u107 Z2232 107),Z6842,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3179 u64 64),Z7475,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z922,(R (R (R Z4786 u8 8) u26 26) u90 90),Z922,Z922⟩,⟨(R (R Z1646 u16 16) u31 31),(R (R Z5625 u26 26) u90 90),(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6972 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3505,Z7647,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z161,Z3842,Z161,Z161⟩,⟨Z1095,Z5012,Z1095,Z1095⟩,⟨Z1885,Z5972,Z1885,Z1885⟩,⟨(R u49 Z2694 49),(R (R Z7314 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z386,(R (R Z4262 u26 26) u90 90),Z386,Z386⟩,⟨Z1241,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1241,Z1241⟩,⟨Z2076,(R Z6670 u64 64),Z2076,Z2076⟩,⟨(R u124 Z2975 124),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4468 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1490 u31 31),(R Z5537 u87 87),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u107 Z2270 107),Z6878,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3261,Z7522,Z3261,Z3261⟩⟩,⟨⟨(R Z984 u87 87),(R (R (R Z4827 u8 8) u26 26) u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1672 u80 80),Z5657,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2503 49),(R (R Z7012 u31 31) u70 70),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3579,Z7675,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7754,(R u65 Z22 65)⟩,⟨Z1005,(R Z4878 u8 8),Z1005,Z1005⟩,⟨Z1770,(R Z5723 u126 126),Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R Z7074 u31 31),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z188,(R Z3918 u87 87),Z188,Z188⟩,⟨Z1115,Z5198,Z1115,Z1115⟩,⟨Z1961,(R (R Z6256 u16 16) u80 80),Z1961,Z1961⟩,⟨(R Z2783 u120 120),(R (R (R Z7335 u16 16) u31 31) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u78 Z486 78),Z4342,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1381 u31 31),Z5375,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2155,(R (R Z6775 u16 16) u80 80),Z2155,Z2155⟩,⟨(R u124 Z3085 124),Z7419,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4600,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1523,(R (R Z5589 u26 26) u90 90),Z1523,Z1523⟩,⟨(R u109 Z2314 109),(R Z6932 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3359,(R Z7563 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R Z7790 u64 64),(R u1 Z39 1)⟩,⟨Z1028,Z4942,Z1028,Z1028⟩,⟨(R u107 Z1828 107),Z5768,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),Z7142,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4044 u8 8) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1146 u70 70),(R (R Z5241 u26 26) u90 90),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1996,(R Z6370 u31 31),Z1996,Z1996⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z7358 u16 16) u80 80),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4414 u87 87) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1407,(R (R Z5437 u26 26) u90 90),Z1407,Z1407⟩,⟨(R u43 Z2217 43),Z6802,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u45 Z3108 45),(R Z7453 u31 31),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4738 u8 8) u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1610,(R (R Z5609 u26 26) u90 90),Z1610,Z1610⟩,⟨(R u45 Z2335 45),(R Z6954 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3463,(R (R Z7611 u31 31) u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R Z7836 u64 64),(R u1 Z100 1)⟩,⟨Z1057,(R (R Z4983 u26 26) u90 90),Z1057,Z1057⟩,⟨Z1870,Z5818,Z1870,Z1870⟩,⟨(R u56 Z2640 56),(R (R Z7300 u16 16) u80 80),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z330,(R (R Z4204 u26 26) u90 90),Z330,Z330⟩,⟨Z1202,Z5272,Z1202,Z1202⟩,⟨Z2048,Z6576,Z2048,Z2048⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7377 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z594,(R (R Z4444 u26 26) u90 90),Z594,Z594⟩,⟨Z1447,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1447,Z1447⟩,⟨(R u107 Z2238 107),(R Z6848 u31 31),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3184 u64 64),(R Z7482 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4799 u8 8) u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z5631 u26 26) u90 90),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨Z2435,(R Z6979 u70 70),Z2435,Z2435⟩,⟨Z3521,Z7657,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3866,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1099,Z5016,Z1099,Z1099⟩,⟨Z1889,Z6012,Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4286,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5334 u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2082,(R Z6708 u64 64),Z2082,Z2082⟩,⟨(R u43 Z3011 43),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4492,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1497,(R Z5545 u87 87),Z1497,Z1497⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6886 u70 70),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3297 124),Z7527,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z989,(R (R (R Z4831 u8 8) u26 26) u90 90),Z989,Z989⟩,⟨(R Z1676 u80 80),Z5666,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2508 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,Z7682,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3658,(R Z7769 u31 31),(R u65 Z26 65)⟩,⟨Z1009,Z4921,Z1009,Z1009⟩,⟨Z1774,(R Z5741 u126 126),Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z7086,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z192,(R Z3992 u8 8),Z192,Z192⟩,⟨Z1125,Z5213,Z1125,Z1125⟩,⟨Z1968,(R (R Z6278 u16 16) u80 80),Z1968,Z1968⟩,⟨Z2787,(R (R Z7339 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z498 78),(R Z4364 u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1388,Z5381,Z1388,Z1388⟩,⟨Z2178,Z6781,Z2178,Z2178⟩,⟨(R u124 Z3094 124),Z7425,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4632,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5593 u26 26) u90 90),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2321 109),(R Z6937 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3378,Z7571,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R Z7808 u31 31),(R u1 Z43 1)⟩,⟨Z1032,Z4955,Z1032,Z1032⟩,⟨Z1849,Z5774,Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R Z7157 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4068 u87 87),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1152,Z5249,Z1152,Z1152⟩,⟨Z2018,Z6416,Z2018,Z2018⟩,⟨(R u56 Z2843 56),(R (R Z7363 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4422 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1411,Z5453,Z1411,Z1411⟩,⟨(R u43 Z2223 43),Z6819,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3143 109),Z7458,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4746 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1619 u87 87),(R (R (R Z5615 u26 26) u90 90) u126 126),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6961 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3488,(R Z7626 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R Z7842 u64 64),(R u65 Z118 65)⟩,⟨Z1076,(R (R (R Z4989 u26 26) u90 90) u126 126),Z1076,Z1076⟩,⟨Z1876,(R Z5841 u126 126),Z1876,Z1876⟩,⟨(R u124 Z2663 124),(R (R Z7304 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z341,Z4220,Z341,Z341⟩,⟨(R u56 Z1208 56),(R Z5290 u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u56 Z2052 56),Z6584,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2928 113),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z607,(R (R Z4448 u26 26) u90 90),Z607,Z607⟩,⟨(R u124 Z1457 124),(R (R (R Z5514 u26 26) u87 87) u90 90),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2242,(R Z6855 u64 64),Z2242,Z2242⟩,⟨(R (R Z3236 u31 31) u64 64),Z7502,(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨Z953,(R Z4806 u8 8),Z953,Z953⟩,⟨Z1655,(R (R Z5637 u26 26) u90 90),Z1655,Z1655⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7001 u31 31) u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3540,(R Z7664 u31 31),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z175,Z3875,Z175,Z175⟩,⟨Z1103,Z5023,Z1103,Z1103⟩,⟨(R u109 Z1918 109),(R Z6054 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4306 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1266,(R (R Z5341 u26 26) u90 90),Z1266,Z1266⟩,⟨Z2090,(R Z6724 u70 70),Z2090,Z2090⟩,⟨(R u43 Z3019 43),Z7402,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u109 Z657 109),Z4516,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1504,(R (R Z5557 u87 87) u126 126),Z1504,Z1504⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3317,(R Z7538 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z993,(R (R (R Z4837 u8 8) u26 26) u90 90),Z993,Z993⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5685 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7035 u64 64) u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3613,(R Z7689 u31 31),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,Z7735,(R u1 Z4 1)⟩,⟨Z998,(R Z4850 u8 8),Z998,Z998⟩,⟨Z1746,(R Z5707 u126 126),Z1746,Z1746⟩,⟨(R u113 Z2517 113),(R (R Z7059 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z180,Z3880,Z180,Z180⟩,⟨Z1108,Z5037,Z1108,Z1108⟩,⟨(R u109 Z1936 109),(R (R Z6072 u31 31) u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u56 Z2750 56),(R (R Z7328 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4318 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1301 u90 90),(R (R Z5346 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2101 u120 120),(R (R Z6764 u16 16) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u107 Z3037 107),(R Z7410 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z703 78),Z4556,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1514,(R (R Z5575 u87 87) u126 126),Z1514,Z1514⟩,⟨(R u45 Z2307 45),(R (R (R (R Z6924 u16 16) u31 31) u70 70) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3325,Z7548,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,Z7776,(R u65 Z31 65)⟩,⟨Z1019,Z4927,Z1019,Z1019⟩,⟨Z1781,Z5756,Z1781,Z1781⟩,⟨(R u113 Z2551 113),Z7114,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4000 u8 8) u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1134,(R (R Z5233 u87 87) u126 126),Z1134,Z1134⟩,⟨Z1983,Z6302,Z1983,Z1983⟩,⟨(R u56 Z2797 56),(R (R Z7349 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4372 u26 26) u87 87) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1393,(R Z5417 u126 126),Z1393,Z1393⟩,⟨Z2203,Z6789,Z2203,Z2203⟩,⟨(R u124 Z3099 124),(R Z7433 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4688 u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5600 u26 26) u90 90),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2327 109),(R Z6942 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3412,(R Z7597 u31 31),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R (R Z7816 u31 31) u64 64),(R u65 Z65 65)⟩,⟨Z1038,(R Z4969 u87 87),Z1038,Z1038⟩,⟨Z1859,Z5789,Z1859,Z1859⟩,⟨(R u113 Z2613 113),Z7232,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z4092,Z300,Z300⟩,⟨Z1161,Z5258,Z1161,Z1161⟩,⟨Z2029,Z6460,Z2029,Z2029⟩,⟨(R u56 Z2852 56),(R (R Z7368 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4430 u26 26) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1421,(R Z5479 u126 126),Z1421,Z1421⟩,⟨(R u107 Z2228 107),Z6824,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3153 u126 126),Z7470,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4772 u8 8),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1624 u87 87),(R (R Z5620 u26 26) u90 90),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6967 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3498,(R Z7644 u31 31),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1091 u87 87),Z5003,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1881,(R Z5855 u126 126),Z1881,Z1881⟩,⟨Z2681,(R (R Z7311 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R Z351 u87 87),(R Z4248 u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1222 u8 8),(R Z5305 u126 126),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u56 Z2061 56),(R (R Z6628 u31 31) u64 64),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2952,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2952,Z2952⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4462 u26 26) u90 90) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1471,(R Z5526 u87 87),Z1471,Z1471⟩,⟨(R u43 Z2249 43),(R Z6873 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3252,Z7508,Z3252,Z3252⟩⟩,⟨⟨Z971,(R (R Z4817 u8 8) u87 87),Z971,Z971⟩,⟨Z1664,(R (R Z5646 u26 26) u90 90),Z1664,Z1664⟩,⟨(R Z2485 u80 80),(R Z7006 u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3572,(R Z7672 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z7748,(R u65 Z19 65)⟩,⟨Z1002,(R Z4868 u8 8),Z1002,Z1002⟩,⟨Z1756,Z5711,Z1756,Z1756⟩,⟨Z2522,(R (R Z7064 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z185,Z3884,Z185,Z185⟩,⟨Z1112,(R Z5056 u126 126),Z1112,Z1112⟩,⟨Z1955,(R (R Z6246 u16 16) u80 80),Z1955,Z1955⟩,⟨Z2779,(R (R Z7332 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z463,Z4334,Z463,Z463⟩,⟨Z1306,(R Z5361 u126 126),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6770 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3079 124),(R Z7415 u31 31),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4584 u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1518,(R (R Z5586 u87 87) u126 126),Z1518,Z1518⟩,⟨(R u45 Z2311 45),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3352,Z7558,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,Z7782,(R u1 Z36 1)⟩,⟨Z1025,Z4936,Z1025,Z1025⟩,⟨(R u107 Z1815 107),Z5763,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),(R Z7136 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4012 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1143,(R (R Z5238 u26 26) u90 90),Z1143,Z1143⟩,⟨(R Z1993 u70 70),Z6334,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2834 u120 120),(R (R (R Z7354 u16 16) u31 31) u80 80),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4384 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1400,(R (R Z5433 u26 26) u90 90),Z1400,Z1400⟩,⟨(R u43 Z2212 43),Z6796,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3103 124),Z7448,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4730 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1604,Z1604⟩,⟨(R u45 Z2331 45),(R Z6949 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3439,Z7602,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z7827,Z88⟩,⟨Z1042,(R (R Z4980 u26 26) u90 90),Z1042,Z1042⟩,⟨Z1866,(R Z5800 u126 126),Z1866,Z1866⟩,⟨Z2626,(R (R Z7295 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z320,Z4196,Z320,Z320⟩,⟨(R Z1172 u31 31),Z5269,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2044,Z6482,Z2044,Z2044⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7373 u16 16) u31 31) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4438 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1444,Z5498,Z1444,Z1444⟩,⟨(R u107 Z2233 107),Z6843,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3180 u64 64),Z7476,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4788 u8 8),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1647 u31 31) u64 64),(R (R Z5626 u26 26) u90 90),(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6973 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3510,(R Z7651 u64 64),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3845,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1096,Z5013,Z1096,Z1096⟩,⟨Z1886,Z5976,Z1886,Z1886⟩,⟨(R u113 Z2708 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z389,(R (R Z4264 u26 26) u90 90),Z389,Z389⟩,⟨Z1244,(R Z5329 u87 87),Z1244,Z1244⟩,⟨Z2077,(R Z6686 u64 64),Z2077,Z2077⟩,⟨(R u124 Z2986 124),(R (R Z7392 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u45 Z633 45),Z4472,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1493,(R (R Z5540 u87 87) u126 126),Z1493,Z1493⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6880 u64 64),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3262,Z7524,Z3262,Z3262⟩⟩,⟨⟨(R Z985 u87 87),(R (R (R Z4828 u8 8) u26 26) u90 90),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1673,(R Z5661 u126 126),Z1673,Z1673⟩,⟨(R u49 Z2505 49),(R (R (R Z7015 u31 31) u64 64) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3581,Z7676,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,Z7756,(R u65 Z23 65)⟩,⟨Z1006,(R (R Z4881 u8 8) u126 126),Z1006,Z1006⟩,⟨Z1771,Z5727,Z1771,Z1771⟩,⟨(R u49 Z2527 49),Z7078,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z189,(R Z3974 u8 8),Z189,Z189⟩,⟨Z1121,Z5203,Z1121,Z1121⟩,⟨Z1962,(R (R (R Z6262 u16 16) u31 31) u80 80),Z1962,Z1962⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7336 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z489,Z4344,Z489,Z489⟩,⟨(R Z1382 u31 31),Z5376,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2175,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2175,Z2175⟩,⟨(R u124 Z3089 124),Z7420,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z724,Z4604,Z724,Z724⟩,⟨Z1528,(R (R Z5590 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u109 Z2315 109),(R Z6933 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3372,(R Z7565 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z7791,(R u1 Z40 1)⟩,⟨Z1029,Z4947,Z1029,Z1029⟩,⟨(R u107 Z1830 107),Z5769,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2574,(R Z7149 u31 31),Z2574,Z2574⟩⟩,⟨⟨(R Z244 u70 70),(R Z4048 u8 8),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1147 u70 70),(R (R Z5242 u26 26) u90 90),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2006,(R Z6372 u31 31),Z2006,Z2006⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7359 u16 16) u80 80),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4416 u87 87) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1408,(R (R Z5438 u26 26) u90 90),Z1408,Z1408⟩,⟨(R u43 Z2218 43),Z6803,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u45 Z3111 45),Z7455,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4739 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1611,(R (R Z5610 u26 26) u90 90),Z1611,Z1611⟩,⟨(R u45 Z2337 45),(R Z6955 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3464,Z7615,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7837,(R u65 Z115 65)⟩,⟨Z1064,(R (R Z4984 u26 26) u90 90),Z1064,Z1064⟩,⟨Z1873,(R Z5821 u126 126),Z1873,Z1873⟩,⟨(R u56 Z2647 56),(R (R Z7301 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z331,Z4212,Z331,Z331⟩,⟨Z1203,(R Z5275 u126 126),Z1203,Z1203⟩,⟨Z2049,Z6578,Z2049,Z2049⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7378 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4445 u26 26) u90 90),Z599,Z599⟩,⟨(R u124 Z1448 124),(R (R (R Z5511 u26 26) u87 87) u90 90),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2239 107),Z6849,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3211,Z7483,Z3211,Z3211⟩⟩,⟨⟨(R Z934 u90 90),(R (R (R Z4800 u8 8) u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5632 u26 26) u90 90),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R (R Z6981 u64 64) u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3524,(R Z7659 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z172,Z3868,Z172,Z172⟩,⟨Z1100,(R Z5019 u126 126),Z1100,Z1100⟩,⟨Z1890,(R Z6026 u64 64),Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z402 u70 70),Z4293,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5335 u87 87),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2084,(R (R (R Z6715 u16 16) u70 70) u80 80),Z2084,Z2084⟩,⟨(R u43 Z3015 43),Z7398,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4496,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1499,(R Z5546 u87 87),Z1499,Z1499⟩,⟨(R u107 Z2275 107),(R Z6892 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3300,Z7528,Z3300,Z3300⟩⟩,⟨⟨Z990,(R (R (R Z4832 u8 8) u26 26) u90 90),Z990,Z990⟩,⟨(R Z1677 u80 80),Z5667,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2509 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3596,(R Z7684 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R Z7770 u31 31),(R u65 Z27 65)⟩,⟨Z1010,(R Z4923 u87 87),Z1010,Z1010⟩,⟨Z1775,(R Z5745 u126 126),Z1775,Z1775⟩,⟨(R u49 Z2531 49),(R Z7087 u31 31),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z193,(R (R Z3996 u8 8) u87 87),Z193,Z193⟩,⟨Z1126,Z5221,Z1126,Z1126⟩,⟨Z1972,(R (R Z6282 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u56 Z2791 56),(R (R Z7340 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z500,Z4368,Z500,Z500⟩,⟨Z1389,Z5398,Z1389,Z1389⟩,⟨Z2196,Z6783,Z2196,Z2196⟩,⟨(R u124 Z3095 124),(R Z7426 u31 31),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z4644 u126 126),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1547,(R (R (R Z5596 u26 26) u90 90) u126 126),Z1547,Z1547⟩,⟨(R u109 Z2322 109),(R (R Z6938 u31 31) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3384,Z7573,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R Z7809 u31 31),(R u1 Z44 1)⟩,⟨Z1034,Z4957,Z1034,Z1034⟩,⟨Z1850,(R Z5777 u126 126),Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z7167,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4070 u26 26) u90 90),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1154,Z5250,Z1154,Z1154⟩,⟨Z2020,(R Z6448 u64 64),Z2020,Z2020⟩,⟨(R u56 Z2844 56),(R (R Z7364 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4423 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1412,Z5455,Z1412,Z1412⟩,⟨(R u43 Z2224 43),Z6820,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3145 109),(R Z7460 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z883,(R (R Z4749 u8 8) u126 126),Z883,Z883⟩,⟨(R Z1620 u87 87),(R (R Z5616 u26 26) u90 90),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2360 109),(R Z6962 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3491,Z7627,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R Z7845 u64 64),(R u65 Z125 65)⟩,⟨Z1077,(R (R Z4990 u26 26) u90 90),Z1077,Z1077⟩,⟨Z1877,Z5842,Z1877,Z1877⟩,⟨(R u124 Z2668 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z344,Z4224,Z344,Z344⟩,⟨(R u56 Z1210 56),Z5291,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2054,(R Z6614 u31 31),Z2054,Z2054⟩,⟨(R u113 Z2934 113),(R (R Z7383 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4449 u26 26) u90 90),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1458 124),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u43 Z2243 43),(R Z6860 u31 31),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3237 u31 31),Z7503,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z954,(R (R Z4811 u8 8) u126 126),Z954,Z954⟩,⟨Z1656,(R (R Z5638 u26 26) u90 90),Z1656,Z1656⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7002 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3546,(R (R Z7666 u31 31) u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z176,Z3876,Z176,Z176⟩,⟨Z1104,Z5024,Z1104,Z1104⟩,⟨(R u109 Z1924 109),(R Z6056 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),(R (R (R Z7324 u16 16) u31 31) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z429,(R Z4308 u126 126),Z429,Z429⟩,⟨(R Z1278 u26 26),(R (R Z5342 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2093,(R Z6727 u70 70),Z2093,Z2093⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7405,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4524,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1506,(R Z5566 u87 87),Z1506,Z1506⟩,⟨(R u45 Z2299 45),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3319,(R Z7542 u31 31),Z3319,Z3319⟩⟩,⟨⟨Z994,(R Z4840 u8 8),Z994,Z994⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5691 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3614,(R Z7709 u31 31),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R Z7744 u31 31),(R u1 Z8 1)⟩,⟨Z999,(R Z4854 u8 8),Z999,Z999⟩,⟨Z1749,Z5708,Z1749,Z1749⟩,⟨(R u113 Z2518 113),(R (R (R Z7060 u16 16) u31 31) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z181,Z3881,Z181,Z181⟩,⟨Z1109,Z5042,Z1109,Z1109⟩,⟨Z1939,(R Z6086 u70 70),Z1939,Z1939⟩,⟨Z2754,(R (R Z7329 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4319 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1302 u90 90),(R (R Z5347 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6766 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3042 107),Z7411,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z716 78),Z4560,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1515,(R Z5576 u87 87),Z1515,Z1515⟩,⟨(R u45 Z2308 45),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3337,Z7552,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,Z7777,(R u65 Z32 65)⟩,⟨Z1021,Z4929,Z1021,Z1021⟩,⟨Z1782,(R Z5759 u126 126),Z1782,Z1782⟩,⟨(R u113 Z2552 113),(R Z7117 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4002 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1136,(R (R Z5235 u26 26) u90 90),Z1136,Z1136⟩,⟨Z1986,Z6314,Z1986,Z1986⟩,⟨Z2807,(R (R Z7350 u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨(R u43 Z522 43),(R Z4376 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1394,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1394,Z1394⟩,⟨Z2204,Z6790,Z2204,Z2204⟩,⟨(R u124 Z3100 124),Z7444,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4692,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1599,(R (R Z5601 u26 26) u90 90),Z1599,Z1599⟩,⟨(R u109 Z2328 109),(R Z6943 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3417,Z7599,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,Z7820,(R u65 Z69 65)⟩,⟨Z1039,(R Z4973 u87 87),Z1039,Z1039⟩,⟨Z1862,Z5791,Z1862,Z1862⟩,⟨(R u113 Z2614 113),(R Z7237 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z315,Z4104,Z315,Z315⟩,⟨Z1164,Z5263,Z1164,Z1164⟩,⟨Z2032,(R Z6462 u31 31),Z2032,Z2032⟩,⟨(R u56 Z2853 56),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4432 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1430,Z5480,Z1430,Z1430⟩,⟨(R u107 Z2229 107),(R Z6828 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3165,Z7471,Z3165,Z3165⟩⟩,⟨⟨(R Z908 u26 26),(R Z4775 u8 8),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1625,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6968 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3500,Z7645,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨Z1093,Z5007,Z1093,Z1093⟩,⟨Z1882,(R Z5862 u126 126),Z1882,Z1882⟩,⟨(R u49 Z2682 49),(R (R (R Z7312 u16 16) u31 31) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z352 u87 87),Z4252,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1238,(R Z5312 u126 126),Z1238,Z1238⟩,⟨(R u56 Z2063 56),Z6642,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2963,(R (R Z7388 u16 16) u80 80),Z2963,Z2963⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4464 u26 26) u90 90) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1473,(R Z5527 u87 87),Z1473,Z1473⟩,⟨(R u43 Z2251 43),Z6875,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3258,(R Z7511 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z982,(R (R (R Z4824 u8 8) u87 87) u126 126),Z982,Z982⟩,⟨Z1666,(R (R (R Z5652 u26 26) u90 90) u126 126),Z1666,Z1666⟩,⟨(R Z2486 u80 80),(R (R Z7008 u64 64) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3575,Z7673,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z7750,(R u65 Z20 65)⟩,⟨Z1003,(R (R Z4874 u8 8) u126 126),Z1003,Z1003⟩,⟨Z1768,(R Z5715 u126 126),Z1768,Z1768⟩,⟨(R u49 Z2523 49),(R (R Z7065 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z186,Z3885,Z186,Z186⟩,⟨Z1113,(R Z5194 u87 87),Z1113,Z1113⟩,⟨Z1956,(R (R Z6248 u16 16) u80 80),Z1956,Z1956⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7333 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z474,Z4336,Z474,Z474⟩,⟨Z1360,Z5363,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6773 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3082 124),Z7417,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4588,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1519,(R (R Z5587 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u45 Z2312 45),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3353,(R Z7560 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z7784,(R u1 Z37 1)⟩,⟨Z1026,(R Z4938 u87 87),Z1026,Z1026⟩,⟨(R u107 Z1818 107),(R Z5766 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),Z7138,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4020 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1144 u70 70),(R (R Z5239 u26 26) u90 90),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z1994 u70 70),(R Z6348 u64 64),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7356 u16 16) u80 80),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4392 u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1403,(R (R Z5435 u26 26) u90 90),Z1403,Z1403⟩,⟨(R u43 Z2213 43),Z6797,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3104 124),Z7449,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4732 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1605,(R (R Z5607 u26 26) u90 90),Z1605,Z1605⟩,⟨(R u45 Z2332 45),(R Z6950 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,(R Z7604 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R Z7829 u64 64),(R u1 Z89 1)⟩,⟨Z1044,(R (R Z4981 u26 26) u90 90),Z1044,Z1044⟩,⟨Z1867,(R Z5809 u126 126),Z1867,Z1867⟩,⟨Z2628,(R (R Z7297 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z323 u8 8),(R Z4200 u87 87),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1173 u31 31),Z5270,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2046,(R Z6492 u64 64),Z2046,Z2046⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R (R Z7374 u16 16) u31 31) u80 80),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4440 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1445,Z5502,Z1445,Z1445⟩,⟨(R u107 Z2234 107),Z6844,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3181 u64 64),(R Z7478 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4791 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R Z5627 u26 26) u90 90),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6974 u31 31) u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3517,Z7654,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z165,Z3854,Z165,Z165⟩,⟨Z1097,Z5014,Z1097,Z1097⟩,⟨Z1887,Z5994,Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z398,Z4272,Z398,Z398⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5330 u87 87),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2079,(R Z6688 u64 64),Z2079,Z2079⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R (R Z7394 u16 16) u64 64) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4476,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1494,(R Z5543 u87 87),Z1494,Z1494⟩,⟨(R u107 Z2272 107),(R Z6882 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3263,Z7525,Z3263,Z3263⟩⟩,⟨⟨Z986,(R (R (R Z4829 u8 8) u26 26) u90 90),Z986,Z986⟩,⟨(R Z1674 u80 80),Z5663,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2506 113),(R Z7018 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3582,(R Z7677 u64 64),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,(R Z7762 u64 64),(R u65 Z24 65)⟩,⟨Z1007,(R Z4884 u8 8),Z1007,Z1007⟩,⟨Z1772,(R Z5730 u126 126),Z1772,Z1772⟩,⟨(R u49 Z2528 49),Z7079,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z190,(R Z3976 u8 8),Z190,Z190⟩,⟨Z1122,(R Z5206 u126 126),Z1122,Z1122⟩,⟨Z1964,(R (R Z6270 u16 16) u80 80),Z1964,Z1964⟩,⟨(R Z2785 u126 126),(R (R Z7337 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z492 78),Z4350,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1385 u31 31),Z5377,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2176,Z6779,Z2176,Z2176⟩,⟨(R u124 Z3091 124),(R Z7422 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4616 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1534,(R (R Z5591 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u109 Z2316 109),(R Z6934 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3373,Z7569,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R Z7793 u64 64),(R u1 Z41 1)⟩,⟨Z1030,(R Z4950 u126 126),Z1030,Z1030⟩,⟨Z1833,(R Z5772 u126 126),Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R (R Z7151 u31 31) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z257,Z4056,Z257,Z257⟩,⟨Z1149,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1149,Z1149⟩,⟨Z2012,Z6384,Z2012,Z2012⟩,⟨(R Z2839 u87 87),(R (R (R Z7361 u16 16) u64 64) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4420 u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1409,(R (R (R Z5441 u26 26) u90 90) u126 126),Z1409,Z1409⟩,⟨(R u43 Z2221 43),(R Z6805 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u45 Z3115 45),Z7456,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4742 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1614,(R (R Z5611 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u109 Z2356 109),(R (R Z6958 u64 64) u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,(R Z7617 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R Z7839 u64 64),(R u65 Z116 65)⟩,⟨Z1065,(R (R Z4985 u26 26) u90 90),Z1065,Z1065⟩,⟨Z1874,(R Z5830 u126 126),Z1874,Z1874⟩,⟨(R Z2652 u60 60),(R (R Z7302 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z333,Z4214,Z333,Z333⟩,⟨(R u56 Z1205 56),Z5276,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2050,Z6580,Z2050,Z2050⟩,⟨(R u49 Z2902 49),(R (R Z7379 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z605,(R (R Z4446 u26 26) u90 90),Z605,Z605⟩,⟨(R u124 Z1449 124),(R (R (R Z5512 u26 26) u87 87) u90 90),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2240 107),Z6850,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7485 u64 64),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z936,(R Z4804 u8 8),Z936,Z936⟩,⟨Z1652,(R (R Z5633 u26 26) u90 90),Z1652,Z1652⟩,⟨(R Z2457 u16 16),(R Z6996 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3528,(R Z7662 u31 31),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z173,Z3873,Z173,Z173⟩,⟨Z1101,Z5020,Z1101,Z1101⟩,⟨(R u45 Z1892 45),(R Z6042 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4294,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R Z1253 u120 120),(R (R Z5338 u87 87) u126 126),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2086,(R Z6716 u70 70),Z2086,Z2086⟩,⟨(R u43 Z3016 43),Z7399,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4508 u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1500,(R (R Z5549 u87 87) u126 126),Z1500,Z1500⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3309 124),(R Z7530 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z991,(R (R (R Z4833 u8 8) u26 26) u90 90),Z991,Z991⟩,⟨Z1678,(R Z5670 u126 126),Z1678,Z1678⟩,⟨(R u113 Z2510 113),(R Z7031 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3602,(R Z7686 u64 64),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R Z7771 u31 31),(R u65 Z28 65)⟩,⟨Z1016,(R (R Z4924 u26 26) u90 90),Z1016,Z1016⟩,⟨Z1778,Z5746,Z1778,Z1778⟩,⟨(R u49 Z2532 49),Z7098,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,(R (R (R Z3997 u8 8) u26 26) u90 90),Z194,Z194⟩,⟨Z1128,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1128,Z1128⟩,⟨Z1975,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1975,Z1975⟩,⟨(R u56 Z2794 56),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4369 u26 26) u87 87) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1390,Z5403,Z1390,Z1390⟩,⟨Z2199,Z6784,Z2199,Z2199⟩,⟨(R u124 Z3096 124),Z7428,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z764,Z4648,Z764,Z764⟩,⟨(R u78 Z1548 78),(R (R Z5597 u26 26) u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2324 109),(R Z6939 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3385,Z7574,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R (R Z7811 u31 31) u64 64),(R u1 Z45 1)⟩,⟨Z1035,Z4958,Z1035,Z1035⟩,⟨Z1853,Z5778,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z4072 u26 26) u90 90),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1155,Z5252,Z1155,Z1155⟩,⟨Z2021,Z6450,Z2021,Z2021⟩,⟨(R u56 Z2846 56),(R (R Z7365 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z559,(R (R Z4424 u26 26) u90 90),Z559,Z559⟩,⟨Z1413,Z5463,Z1413,Z1413⟩,⟨(R u43 Z2225 43),(R Z6821 u31 31),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3147 109),(R Z7464 u31 31),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z904 u26 26),(R Z4750 u8 8),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1621,(R (R Z5617 u26 26) u90 90),Z1621,Z1621⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6963 u31 31) u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3493,(R Z7629 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R Z7847 u64 64),(R u65 Z126 65)⟩,⟨Z1078,Z4992,Z1078,Z1078⟩,⟨Z1878,(R Z5845 u126 126),Z1878,Z1878⟩,⟨(R u124 Z2669 124),(R (R Z7307 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z347 u87 87),Z4232,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u56 Z1214 56),Z5293,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2055 56),(R Z6618 u31 31),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2937 113),(R (R Z7384 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4450 u26 26) u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u124 Z1459 124),(R (R (R Z5516 u26 26) u87 87) u90 90),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u43 Z2244 43),(R (R Z6862 u31 31) u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3241,(R Z7504 u31 31),Z3241,Z3241⟩⟩,⟨⟨Z959,(R (R (R (R Z4813 u8 8) u26 26) u87 87) u90 90),Z959,Z959⟩,⟨Z1658,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1658,Z1658⟩,⟨Z2475,(R Z7003 u70 70),Z2475,Z2475⟩,⟨Z3553,Z7667,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z177,Z3877,Z177,Z177⟩,⟨Z1105,(R Z5027 u126 126),Z1105,Z1105⟩,⟨(R u109 Z1925 109),(R Z6066 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,(R (R Z7325 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z4312,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1279 u26 26),(R (R Z5343 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2096 u120 120),(R (R Z6730 u64 64) u70 70),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7406,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4536,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1507,(R Z5567 u87 87),Z1507,Z1507⟩,⟨(R u45 Z2300 45),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3321,(R Z7543 u31 31),Z3321,Z3321⟩⟩,⟨⟨Z995,(R Z4841 u8 8),Z995,Z995⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5693,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3615,(R Z7722 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z7745 u31 31),(R u1 Z12 1)⟩,⟨Z1000,(R (R Z4857 u8 8) u126 126),Z1000,Z1000⟩,⟨Z1754,Z5709,Z1754,Z1754⟩,⟨(R u113 Z2519 113),(R (R Z7061 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z182,Z3882,Z182,Z182⟩,⟨Z1110,(R Z5045 u126 126),Z1110,Z1110⟩,⟨Z1943,(R (R Z6100 u64 64) u70 70),Z1943,Z1943⟩,⟨Z2759,(R (R Z7330 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z455,(R (R Z4320 u26 26) u90 90),Z455,Z455⟩,⟨(R Z1304 u90 90),(R (R (R Z5350 u26 26) u90 90) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6767 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3044 107),Z7413,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4568,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1516,(R (R Z5579 u87 87) u126 126),Z1516,Z1516⟩,⟨(R u45 Z2309 45),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3339,(R Z7556 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z7779,(R u65 Z34 65)⟩,⟨Z1022,Z4931,Z1022,Z1022⟩,⟨(R u43 Z1789 43),Z5760,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),(R Z7120 u31 31),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4004 u8 8),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1139,(R (R Z5236 u26 26) u90 90),Z1139,Z1139⟩,⟨(R Z1991 u70 70),(R Z6318 u31 31),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2827,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u43 Z525 43),(R Z4379 u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1395,(R (R Z5431 u26 26) u90 90),Z1395,Z1395⟩,⟨Z2205,(R Z6792 u64 64),Z2205,Z2205⟩,⟨(R u124 Z3101 124),(R Z7445 u31 31),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4704 u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1601,(R (R Z5602 u26 26) u90 90),Z1601,Z1601⟩,⟨Z2329,(R (R Z6945 u64 64) u70 70),Z2329,Z2329⟩,⟨Z3432,Z7600,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R Z7822 u64 64),(R u65 Z70 65)⟩,⟨Z1040,(R (R Z4977 u87 87) u126 126),Z1040,Z1040⟩,⟨Z1863,(R Z5794 u126 126),Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z317,(R Z4116 u126 126),Z317,Z317⟩,⟨Z1167,(R Z5266 u126 126),Z1167,Z1167⟩,⟨Z2041,Z6477,Z2041,Z2041⟩,⟨(R u56 Z2856 56),(R (R (R Z7370 u16 16) u31 31) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4434 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1435 u26 26) u60 60),Z5481,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u107 Z2230 107),Z6839,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3176,Z7474,Z3176,Z3176⟩⟩,⟨⟨Z921,(R (R Z4782 u8 8) u126 126),Z921,Z921⟩,⟨Z1636,(R (R Z5624 u26 26) u90 90),Z1636,Z1636⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6970 u64 64) u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3501,Z7646,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨(R Z1094 u87 87),(R Z5010 u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1884,(R Z5868 u126 126),Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R (R Z7313 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z385,(R Z4259 u87 87),Z385,Z385⟩,⟨Z1239,(R (R Z5314 u26 26) u90 90),Z1239,Z1239⟩,⟨(R u56 Z2066 56),(R Z6650 u64 64),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R Z2970 u26 26) u60 60),(R (R Z7389 u16 16) u80 80),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨Z618,(R (R Z4466 u26 26) u90 90),Z618,Z618⟩,⟨(R Z1489 u31 31),(R Z5536 u87 87),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u107 Z2269 107),(R Z6877 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3260,(R Z7521 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R Z983 u87 87),(R (R (R Z4826 u8 8) u26 26) u90 90),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1669,Z5653,Z1669,Z1669⟩,⟨(R u49 Z2495 49),(R (R Z7010 u31 31) u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3578,Z7674,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R Z7753 u64 64),(R u65 Z21 65)⟩,⟨Z1004,(R Z4876 u8 8),Z1004,Z1004⟩,⟨Z1769,Z5716,Z1769,Z1769⟩,⟨(R u49 Z2525 49),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z187,Z3886,Z187,Z187⟩,⟨Z1114,(R (R Z5195 u26 26) u90 90),Z1114,Z1114⟩,⟨Z1959,(R (R Z6254 u16 16) u80 80),Z1959,Z1959⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7334 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4340,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1362,Z5368,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6774 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3083 124),Z7418,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4592,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1521,(R (R Z5588 u26 26) u90 90),Z1521,Z1521⟩,⟨(R u109 Z2313 109),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3357,Z7561,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R Z7786 u64 64),(R u1 Z38 1)⟩,⟨Z1027,(R (R Z4939 u26 26) u90 90),Z1027,Z1027⟩,⟨(R u107 Z1819 107),Z5767,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),Z7140,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4042 u8 8) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1145 u70 70),(R (R Z5240 u26 26) u90 90),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z1995 u70 70),Z6354,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7357 u16 16) u80 80),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4404 u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1404,(R (R Z5436 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u43 Z2214 43),Z6801,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3105,(R Z7452 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4737 u8 8) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1608,(R (R Z5608 u26 26) u90 90),Z1608,Z1608⟩,⟨(R u45 Z2334 45),(R Z6953 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3462,(R Z7608 u31 31),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R Z7831 u64 64),(R u1 Z91 1)⟩,⟨Z1056,(R (R Z4982 u26 26) u90 90),Z1056,Z1056⟩,⟨Z1869,(R Z5816 u126 126),Z1869,Z1869⟩,⟨(R u56 Z2634 56),(R (R Z7298 u16 16) u80 80),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z328,(R (R Z4202 u26 26) u90 90),Z328,Z328⟩,⟨Z1201,Z5271,Z1201,Z1201⟩,⟨Z2047,Z6574,Z2047,Z2047⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z593,(R (R Z4442 u26 26) u90 90),Z593,Z593⟩,⟨(R u124 Z1446 124),(R (R (R Z5509 u26 26) u87 87) u90 90),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2237 107),(R Z6847 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3182 u64 64),Z7480,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z932,(R (R Z4797 u8 8) u126 126),Z932,Z932⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z5630 u26 26) u90 90) u126 126),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6978 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3519,Z7656,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3861,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1098,Z5015,Z1098,Z1098⟩,⟨Z1888,Z5996,Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4284,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5331 u87 87),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2080,(R Z6697 u64 64),Z2080,Z2080⟩,⟨Z2999,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u45 Z637 45),Z4484,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1496,(R Z5544 u87 87),Z1496,Z1496⟩,⟨(R u107 Z2273 107),(R Z6883 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3296 124),Z7526,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z988 u87 87),(R (R (R Z4830 u8 8) u26 26) u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1675 u80 80),Z5664,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2507 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,(R Z7681 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R Z7765 u64 64),(R u65 Z25 65)⟩,⟨Z1008,(R (R Z4903 u8 8) u126 126),Z1008,Z1008⟩,⟨Z1773,(R Z5736 u126 126),Z1773,Z1773⟩,⟨(R u49 Z2529 49),(R Z7081 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z191,(R Z3984 u8 8),Z191,Z191⟩,⟨Z1123,(R (R Z5209 u26 26) u90 90),Z1123,Z1123⟩,⟨Z1967,(R (R Z6272 u16 16) u80 80),Z1967,Z1967⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7338 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z496 78),Z4352,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1387,(R Z5380 u126 126),Z1387,Z1387⟩,⟨Z2177,Z6780,Z2177,Z2177⟩,⟨(R u124 Z3093 124),Z7424,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4620,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5592 u26 26) u90 90),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2317 109),(R Z6936 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3375,(R Z7570 u31 31),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z7795 u64 64),(R u1 Z42 1)⟩,⟨Z1031,(R (R Z4953 u26 26) u90 90),Z1031,Z1031⟩,⟨Z1837,Z5773,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z7154,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4064,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1151,(R (R Z5246 u26 26) u90 90),Z1151,Z1151⟩,⟨Z2017,Z6404,Z2017,Z2017⟩,⟨(R u56 Z2841 56),(R (R (R Z7362 u16 16) u31 31) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4421 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1410,(R (R Z5442 u26 26) u90 90),Z1410,Z1410⟩,⟨(R u43 Z2222 43),Z6806,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3121 45),Z7457,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4743 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1617,(R (R Z5612 u26 26) u90 90),Z1617,Z1617⟩,⟨(R u109 Z2357 109),(R Z6959 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3467,(R Z7622 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R Z7841 u64 64),(R u65 Z117 65)⟩,⟨Z1067,(R (R Z4986 u26 26) u90 90),Z1067,Z1067⟩,⟨Z1875,(R Z5837 u126 126),Z1875,Z1875⟩,⟨(R u124 Z2662 124),(R (R Z7303 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z335,Z4216,Z335,Z335⟩,⟨Z1206,(R Z5283 u126 126),Z1206,Z1206⟩,⟨Z2051,Z6582,Z2051,Z2051⟩,⟨(R u113 Z2924 113),(R (R Z7380 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z606,(R (R Z4447 u26 26) u90 90),Z606,Z606⟩,⟨Z1456,(R (R (R Z5513 u26 26) u87 87) u90 90),Z1456,Z1456⟩,⟨(R u107 Z2241 107),Z6851,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7500 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z941,(R Z4805 u8 8),Z941,Z941⟩,⟨Z1653,(R (R (R Z5636 u26 26) u90 90) u126 126),Z1653,Z1653⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7000 u64 64) u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3536,(R Z7663 u31 31),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z174,Z3874,Z174,Z174⟩,⟨Z1102,Z5021,Z1102,Z1102⟩,⟨(R u45 Z1898 45),(R Z6052 u70 70),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2720 113),(R (R Z7322 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4295,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1254,(R (R Z5340 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2088,(R Z6718 u70 70),Z2088,Z2088⟩,⟨(R u43 Z3018 43),Z7401,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4512,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1501,(R Z5550 u87 87),Z1501,Z1501⟩,⟨(R u107 Z2277 107),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7533,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z992,(R (R (R (R Z4836 u8 8) u26 26) u90 90) u126 126),Z992,Z992⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5678 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3603,(R Z7687 u64 64),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,(R Z7772 u31 31),(R u65 Z29 65)⟩,⟨Z1017,Z4925,Z1017,Z1017⟩,⟨Z1779,(R Z5752 u126 126),Z1779,Z1779⟩,⟨(R u113 Z2549 113),(R Z7099 u31 31),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z3998 u8 8) u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1130,(R Z5223 u87 87),Z1130,Z1130⟩,⟨Z1980,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1980,Z1980⟩,⟨(R u56 Z2795 56),(R (R (R Z7345 u16 16) u31 31) u80 80),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z509 u90 90),(R (R (R Z4370 u26 26) u87 87) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1391,(R Z5406 u126 126),Z1391,Z1391⟩,⟨Z2201,Z6786,Z2201,Z2201⟩,⟨(R u124 Z3097 124),Z7429,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z767,Z4656,Z767,Z767⟩,⟨(R u78 Z1553 78),(R (R Z5598 u26 26) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2325 109),(R Z6940 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3388,(R Z7577 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R Z7812 u31 31),(R u65 Z63 65)⟩,⟨Z1036,Z4959,Z1036,Z1036⟩,⟨Z1856,(R Z5781 u126 126),Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4080,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1158,Z5253,Z1158,Z1158⟩,⟨Z2022,Z6454,Z2022,Z2022⟩,⟨(R u56 Z2847 56),(R (R Z7366 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z565,(R (R Z4426 u26 26) u90 90),Z565,Z565⟩,⟨Z1418,Z5473,Z1418,Z1418⟩,⟨(R u107 Z2226 107),Z6822,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3150 109),(R (R Z7467 u31 31) u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4770 u8 8) u87 87),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1622 u87 87),(R (R Z5618 u26 26) u90 90),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6965 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3495,(R Z7631 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R Z7848 u64 64),(R u65 Z127 65)⟩,⟨(R Z1089 u87 87),Z4996,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1879,Z5846,Z1879,Z1879⟩,⟨(R u124 Z2674 124),(R (R Z7308 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z349 u87 87),Z4236,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 Z1216 56),(R Z5296 u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2057 56),(R Z6620 u31 31),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2942,(R (R Z7385 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4451 u26 26) u90 90),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1460 u90 90),(R (R (R (R Z5519 u26 26) u87 87) u90 90) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2246 43),Z6865,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3242,Z7506,Z3242,Z3242⟩⟩,⟨⟨Z960,(R (R Z4814 u8 8) u87 87),Z960,Z960⟩,⟨Z1660,(R (R Z5642 u26 26) u90 90),Z1660,Z1660⟩,⟨(R Z2483 u80 80),(R Z7004 u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3557,Z7668,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z178,Z3878,Z178,Z178⟩,⟨Z1106,Z5031,Z1106,Z1106⟩,⟨(R u109 Z1930 109),(R Z6068 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2748 56),(R (R Z7326 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4314 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1292,(R (R Z5344 u26 26) u90 90),Z1292,Z1292⟩,⟨(R Z2098 u120 120),Z6733,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7407,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4548 u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1509,(R (R Z5570 u87 87) u126 126),Z1509,Z1509⟩,⟨(R u45 Z2301 45),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3322,(R (R Z7545 u31 31) u64 64),Z3322,Z3322⟩⟩,⟨⟨Z996,(R (R Z4847 u8 8) u126 126),Z996,Z996⟩,⟨Z1731,(R Z5696 u126 126),Z1731,Z1731⟩,⟨(R u113 Z2515 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3616,(R Z7733 u31 31),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31335 ok31335)
