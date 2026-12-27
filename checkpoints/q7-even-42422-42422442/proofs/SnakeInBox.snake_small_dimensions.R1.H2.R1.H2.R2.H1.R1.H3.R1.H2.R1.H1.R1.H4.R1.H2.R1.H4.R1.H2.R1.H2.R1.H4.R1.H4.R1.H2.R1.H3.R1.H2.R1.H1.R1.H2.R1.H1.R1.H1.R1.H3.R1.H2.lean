import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s26313 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1008913531129298998) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 7822347323339725979692) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679437) (lf 855765297222058004) (lf 1679437) (lf 1679437)) (lf 17114718439)) (node (node (lf 92919001391241) (lf 9371765723749927010320) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915460010125) (lf 116561923440716) (lf 103915460010125) (lf 103915460010125)) (node (lf 729159) (lf 127554489745446) (lf 729159) (lf 729159)) (lf 136905708437720)) (node (node (lf 10035389073414974177288) (lf 9150512885654113337368) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 34638441930803) (lf 134155384815672) (lf 34638441930803) (lf 34638441930803)) (lf 2056347) (lf 3326247)) (node (node (lf 88520954929289) (lf 6715425577628246376478) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819292319) (lf 129751768203276) (lf 12819292319) (lf 12819292319)) (lf 16443547813) (lf 3228021))) (node (node (node (lf 1409359877) (lf 14228676692) (lf 1409359877) (lf 1409359877)) (node (lf 819747502366670982) (lf 13422362670) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1062970472097464460) (lf 11409817642) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16846348531)) (node (node (lf 13624254603) (lf 819738698689249304) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 1004379691844468744) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1826967) (lf 846770193803214890) (lf 1826967) (lf 1826967)) (lf 1148553160883421374)) (node (node (lf 7748434236364146507923) (lf 810740295393411100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 91268592222216) (lf 66524279136281) (lf 66524279136281)) (lf 1843423) (lf 3244349)) (node (node (lf 1269907) (lf 123155906297886) (lf 1269907) (lf 1269907)) (node (lf 97926681079912863791333380) (lf 855771899660582926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13282196222757368004680) (lf 878294295977984016))) (node (node (node (lf 11074183301) (lf 1008885487810871312) (lf 11074183301) (lf 11074183301)) (node (lf 92919941079177) (lf 109963242962996) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092016033906830) (lf 134151156957240) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1117027414004498644)) (node (node (lf 112709673787525) (lf 7822176175558769311768) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864371) (lf 1099000914557960212) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101272277) (lf 127555966140476) (lf 15101272277) (lf 15101272277)) (lf 3293455)) (node (node (lf 810731505810817156) (lf 1008906378532012060) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16845873323) (lf 720654015100207116) (lf 16845873323) (lf 16845873323)) (lf 1925349) (lf 3457357)) (node (node (lf 88521357582479) (lf 7822320299542938452008) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490512007) (lf 738678309751390228) (lf 13490512007) (lf 13490512007)) (lf 15638012073) (lf 1144021517937393688))) (node (node (node (lf 13356032135) (lf 6715389541134645952528) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (node (lf 1990867) (lf 130852890460196) (lf 1990867) (lf 1990867)) (lf 17114783975)) (node (node (lf 87420906365063) (lf 7822230218754297856024) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987297813) (lf 14966734898) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007691) (lf 103359462211640) (lf 1007691) (lf 1007691)) (lf 3522845)) (node (node (lf 12282159251) (lf 17046683676) (lf 12282159251) (lf 12282159251)) (node (lf 1423171020843745308) (lf 1062937482385784844) (lf 1423171020843745308) (lf 1423171020843745308)) (lf 7047258181) (lf 3440993)) (node (node (lf 15100813465) (lf 11543101484) (lf 15100813465) (lf 15100813465)) (node (lf 128106595147913) (lf 93468420816916) (lf 128106595147913) (lf 128106595147913)) (lf 9224444023324234301610) (lf 1008913530189774888)))) (node (node (node (node (lf 1597573) (lf 918844288233209928) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 8265096202707324796972) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928551661581) (lf 1098959680723943444) (lf 59928551661581) (lf 59928551661581)) (lf 16040960233)) (node (node (lf 6198790635083801870468) (lf 109960827043856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062952877763674276) (lf 116562057658446) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 974871) (lf 846767994779959334) (lf 974871) (lf 974871)) (lf 17114816755)) (node (node (lf 79724190736521) (lf 116558433779736) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642841255) (lf 7231754255613330292744) (lf 105015642841255) (lf 105015642841255)) (lf 6510321693) (lf 3309867)) (node (node (lf 119307817394313) (lf 9371756724247253647390) (lf 119307817394313) (lf 119307817394313)) (node (lf 12752224416) (lf 9002812825677532119052) (lf 12752224416) (lf 12752224416)) (lf 7047274535) (lf 3252619))) (node (node (node (lf 2483134469) (lf 16644595832) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 1117005965339246638) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028331806735) (lf 1310776) (lf 61028331806735) (lf 61028331806735)) (lf 66528306045013)) (node (node (lf 11476885643) (lf 6198817661073102192664) (lf 11476885643) (lf 11476885643)) (node (lf 11289920812058490978322) (lf 1004396184787566604) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9076798002143725928598) (lf 107764085456946) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3252619)) (node (node (lf 46731190542357) (lf 927836086473162780) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279021593) (lf 97865662087176) (lf 66524279021593) (lf 66524279021593)) (lf 1843297) (lf 3547567)) (node (node (lf 10478020865789331144716) (lf 94569274638376) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125907840344261) (lf 6936723447322287325198) (lf 125907840344261) (lf 125907840344261)) (lf 13282196222757367775272) (lf 1008913528579162128))) (node (node (node (lf 1006706695) (lf 6346391609265000529936) (lf 1006706695) (lf 1006706695)) (node (lf 92919873962120) (lf 113261777895476) (lf 92919873962120) (lf 92919873962120)) (node (lf 53331750412361) (lf 1099005863165591656) (lf 53331750412361) (lf 53331750412361)) (lf 1103514964915290292)) (node (node (lf 7527046280383705464964) (lf 7527046284777389129752) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 29140480991253) (lf 14966587448) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272265) (lf 129755123646526) (lf 15101272265) (lf 15101272265)) (lf 3178773)) (node (node (lf 954862087049461892) (lf 918844280247222300) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819194011) (lf 6567707499954620760076) (lf 12819194011) (lf 12819194011)) (lf 1925351) (lf 3539279)) (node (node (lf 8191075032088930599054) (lf 112161460944936) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 846764700808478740) (lf 1646665) (lf 1646665)) (lf 7449976939) (lf 116559171977244))) (node (node (node (lf 40134926016521) (lf 9150359758868735950864) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124898317) (lf 112163608428616) (lf 33538124898317) (lf 33538124898317)) (node (lf 102762974726248130400632900) (lf 9002812838871671652388) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2039929)) (node (node (lf 711647915559436422) (lf 7379517368183718068248) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 99517816152213) (lf 14161576004) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810643) (lf 8781505966376422457404) (lf 1810643) (lf 1810643)) (lf 3473695)) (node (node (lf 6715326495144419672198) (lf 8264898036627138740254) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058221) (lf 8781388846397831544844) (lf 12685058221) (lf 12685058221)) (lf 7315693605) (lf 3178857)) (node (node (lf 319523) (lf 7600878308063751618604) (lf 319523) (lf 319523)) (node (lf 972888033719779464) (lf 103364025614356) (lf 972888033719779464) (lf 972888033719779464)) (lf 1639370194458083372) (lf 11544059948)))) (node (node (node (node (lf 1204363) (lf 13423370312) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 136350985551916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871693) (lf 9002893894868871446548) (lf 130305886871693) (lf 130305886871693)) (lf 1949932)) (node (node (lf 7379454317793767399558) (lf 112159850332176) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 34637770743847) (lf 9150593983432754987092) (lf 34637770743847) (lf 34637770743847)) (node (lf 1777863) (lf 103365502009386) (lf 1777863) (lf 1777863)) (lf 2056427)) (node (node (lf 79724123619464) (lf 9371954879332323426328) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974220161174) (lf 81372987424776) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15101305045) (lf 3391797)) (node (node (lf 972861642219094152) (lf 109961766567966) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1556640) (lf 7231970430594467725324) (lf 1556640) (lf 1556640)) (lf 15638257863) (lf 3219847))) (node (node (node (lf 4630814725) (lf 5829855753602429288464) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 1117015860944044078) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929432590) (lf 1310800) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13724904574675183108148)) (node (node (lf 24740957921293) (lf 7379409281792660979736) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308936883) (lf 1044957718492545036) (lf 16308936883) (lf 16308936883)) (node (lf 8120901717) (lf 12616958008) (lf 8120901717) (lf 8120901717)) (lf 3547567)) (node (node (lf 83418980840616371454885892) (lf 112155286683676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819341491) (lf 107761266884616) (lf 12819341491) (lf 12819341491)) (lf 1013431976714764448) (lf 3260741)) (node (node (lf 85837127663780156267462668) (lf 1144006672784932904) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7822338331541218279556) (lf 103363622961166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257833) (lf 107212584484888))) (node (node (node (lf 9597689991) (lf 9150296708473952649232) (lf 9597689991) (lf 9597689991)) (node (lf 127554691563656) (lf 136351522422836) (lf 127554691563656) (lf 127554691563656)) (node (lf 44535388905489) (lf 93469494558756) (lf 44535388905489) (lf 44535388905489)) (lf 8121147447)) (node (node (lf 1171471) (lf 9150359763266782461976) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 1004400584444756004) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564270233) (lf 134156257230956) (lf 14564270233) (lf 14564270233)) (lf 3408153)) (node (node (lf 3691192343) (lf 1117004865827602460) (lf 3691192343) (lf 3691192343)) (node (lf 1126004373065187482) (lf 8781316788803793485836) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 1990891) (lf 3424597)) (node (node (lf 8191210140077751713934) (lf 9371873823335123632168) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874309) (lf 90169885884436) (lf 57729796874309) (lf 57729796874309)) (lf 16846266603) (lf 1597468))) (node (node (node (lf 79791760605864921497911300) (lf 1008885487811018768) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59927477723173) (lf 8265096218100487585864) (lf 59927477723173) (lf 59927477723173)) (node (lf 134704738771093) (lf 1098968476816965668) (lf 134704738771093) (lf 134704738771093)) (lf 66528306077753)) (node (node (lf 927828394321764486) (lf 8265042148516679974936) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134702859460773) (lf 15839420524) (lf 134702859460773) (lf 134702859460773)) (lf 1827019) (lf 3227941)) (node (node (lf 10330428896601853558792) (lf 6715389548831227346974) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823216672799) (lf 93467883945996) (lf 69823216672799) (lf 69823216672799)) (lf 15906709733) (lf 3342697)) (node (node (lf 1368227) (lf 7600959372857044434988) (lf 1368227) (lf 1368227)) (node (lf 1044953874296242312) (lf 129752305074196) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 15906676909) (lf 109964249595950)))) (node (node (node (node (lf 1597587) (lf 13691805772) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1116991671687872558) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306960629901) (lf 90170691354660) (lf 130306960629901) (lf 130306960629901)) (lf 7852679219)) (node (node (lf 2885804043) (lf 123154966773776) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810447) (lf 136354475212896) (lf 61026049810447) (lf 61026049810447)) (node (lf 2023635) (lf 127554758180906) (lf 2023635) (lf 2023635)) (lf 115457101795695841518534718)) (node (node (lf 3422724115) (lf 819741997224149020) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 90169080578056) (lf 31339772813337) (lf 31339772813337)) (lf 794719) (lf 3277113)) (node (node (lf 2080612379) (lf 9150512888952648220702) (lf 2080612379) (lf 2080612379)) (node (lf 1630403) (lf 9003056020057410568204) (lf 1630403) (lf 1630403)) (lf 16577781927) (lf 3441023))) (node (node (node (lf 13221568645) (lf 83572547584016) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 17046683694) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998051014) (lf 16375873652) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 136905641205973)) (node (node (lf 80999653353768227677749252) (lf 9150296712871999160344) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 1099000914021089292) (lf 1482805) (lf 1482805)) (node (lf 6510288921) (lf 15838576696) (lf 6510288921) (lf 6510288921)) (lf 3326217)) (node (node (lf 99516071190661) (lf 376860) (lf 99516071190661) (lf 99516071190661)) (node (lf 12685041835) (lf 846751500763332616) (lf 12685041835) (lf 12685041835)) (lf 876645) (lf 3408201)) (node (node (lf 10551960982613777399830) (lf 7379517376979811090472) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 846754800640425998) (lf 1630279) (lf 1630279)) (lf 15638241449) (lf 107212584632344))) (node (node (node (lf 10134610055) (lf 7822176171160722800656) (lf 10134610055) (lf 10134610055)) (node (lf 11611234443) (lf 112162400469046) (lf 11611234443) (lf 11611234443)) (node (lf 12396644407632368042000) (lf 104464611000356) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16712130791)) (node (node (lf 43433863667727) (lf 10200924184) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864341) (lf 14966636582) (lf 64325255864341) (lf 64325255864341)) (node (lf 761883) (lf 1098976173398360114) (lf 761883) (lf 761883)) (lf 3522841)) (node (node (lf 10671562903) (lf 1144030862041055260) (lf 10671562903) (lf 10671562903)) (node (lf 1548349) (lf 801728703997820940) (lf 1548349) (lf 1548349)) (lf 1990819) (lf 3424599)) (node (node (lf 123705863954577) (lf 136350717116456) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729796874249) (lf 7010501419716539875348) (lf 57729796874249) (lf 57729796874249)) (lf 16040943819) (lf 10940039198))) (node (node (node (lf 92919001325703) (lf 8264952072126085890064) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739125925) (lf 139651399532616) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117540287063797563540) (lf 6936741474914936373286) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905775554793)) (node (node (lf 44531361898509) (lf 8265060162915189489688) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098981675319574692) (lf 16376389748) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 2056403) (lf 3162407)) (node (node (lf 10330573028832560988168) (lf 9371720695450234617886) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2089151) (lf 104463000387596) (lf 2089151) (lf 2089151)) (lf 16443613413) (lf 3285391)) (node (node (lf 88253503491431971867082756) (lf 7822338316140471222316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980235) (lf 6936777493816350752788) (lf 13758980235) (lf 13758980235)) (lf 69826438094895) (lf 1597486))))) (node (node (node (node (node (lf 1138821) (lf 12215148598) (lf 1138821) (lf 1138821)) (node (lf 99517145063557) (lf 8265069181109560524844) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928820162629) (lf 1044916484390191124) (lf 59928820162629) (lf 59928820162629)) (lf 16040911055)) (node (node (lf 110511187435657) (lf 7527172381168909221904) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812884133) (lf 123158993305676) (lf 130304812884133) (lf 130304812884133)) (node (lf 974937) (lf 1044926379994841126) (lf 974937) (lf 974937)) (lf 1121531563521933528)) (node (node (lf 1225023080250851340) (lf 113259898847256) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339772796967) (lf 76974940848136) (lf 31339772796967) (lf 31339772796967)) (lf 9224371956932425629850) (lf 3162411)) (node (node (lf 88520954912905) (lf 7527082316872943042590) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325175) (lf 130851279847436) (lf 17114325175) (lf 17114325175)) (lf 15369543845) (lf 3277173))) (node (node (node (lf 2483101701) (lf 15033720928) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981128999074) (lf 954875276826345518) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1062970472097415308) (lf 846770199171924010) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16577880243)) (node (node (lf 10403045515) (lf 918817891967795224) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 14966390792) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 8781496949281563050026) (lf 2023623) (lf 2023623)) (lf 8523817057)) (node (node (lf 1220629) (lf 11274616860) (lf 1220629) (lf 1220629)) (node (lf 31339638497305) (lf 6936723444023752441864) (lf 31339638497305) (lf 31339638497305)) (lf 1827023) (lf 3277117)) (node (node (lf 1269899) (lf 9371954882630858309662) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 1071944681774759950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13282196222757368004648) (lf 107212047761424))) (node (node (node (lf 13221666949) (lf 1116971880478375952) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402149) (lf 9371846808334429126708) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523156041) (lf 1062952876890751036) (lf 44535523156041) (lf 44535523156041)) (lf 1117027414004498612)) (node (node (lf 112711552868493) (lf 8264898033328603856920) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538661834789) (lf 122606553661476) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564368585) (lf 129754989428796) (lf 14564368585) (lf 14564368585)) (lf 3375377)) (node (node (lf 954846693886673028) (lf 1116992771199516700) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819259563) (lf 78074720927756) (lf 12819259563) (lf 12819259563)) (lf 1990885) (lf 3359055)) (node (node (lf 105014166282383) (lf 8265042157312772997160) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503843527) (lf 10738630676) (lf 15503843527) (lf 15503843527)) (lf 136904835670185) (lf 107212987154460))) (node (node (node (lf 1122313) (lf 7379472327789397770256) (lf 1122313) (lf 1122313)) (node (lf 33538124898341) (lf 9371954895824997842998) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728659) (lf 134151425392676) (lf 1728659) (lf 1728659)) (lf 17114783927)) (node (node (lf 113809185431687) (lf 8264952076524132401176) (lf 113809185431687) (lf 113809185431687)) (node (lf 93091568025198314593222676) (lf 1826872) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 614427) (lf 1044938474622779448) (lf 614427) (lf 614427)) (lf 3359007)) (node (node (lf 10671546503) (lf 756691601904173086) (lf 10671546503) (lf 10671546503)) (node (lf 1548469) (lf 90169349013516) (lf 1548469) (lf 1548469)) (lf 7047258149) (lf 3473761)) (node (node (lf 15100813457) (lf 1144008871808188460) (lf 15100813457) (lf 15100813457)) (node (lf 128106595131529) (lf 8707628896098669903892) (lf 128106595131529) (lf 128106595131529)) (lf 1941613) (lf 11275624488)))) (node (node (node (node (lf 1138823) (lf 927851487487967304) (lf 1138823) (lf 1138823)) (node (lf 8412526040113757855906) (lf 9150539918246993887276) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 100344827939109294114947140) (lf 9002857866071852417044) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15973843176)) (node (node (lf 7379382255801213173892) (lf 9371846788543219826704) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062944631225090188) (lf 123159127523406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038938879508502) (lf 8781496947082539794470) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114816747)) (node (node (lf 88520417992845) (lf 9371900836136794882072) (lf 88520417992845) (lf 88520417992845)) (node (lf 100617327796375) (lf 630578719991365640) (lf 100617327796375) (lf 100617327796375)) (lf 6241820749) (lf 3457327)) (node (node (lf 720660063086346376) (lf 100066161770526) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1556668) (lf 846753699786588172) (lf 1556668) (lf 1556668)) (lf 7449927719) (lf 3424633))) (node (node (node (lf 4630618117) (lf 17046986878) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 13825065006) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465414) (lf 12617777212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 66528305913909)) (node (node (lf 13624500363) (lf 6346391613663047041048) (lf 13624500363) (lf 13624500363)) (node (lf 12282405043) (lf 14161117196) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 127555295051826) (lf 1777753) (lf 1777753)) (lf 3285391)) (node (node (lf 46732801155093) (lf 1116987273641295900) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511025036863824265240) (lf 9127264264) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 12986944728738600517712) (lf 3178821)) (node (node (lf 10478164980977407000588) (lf 819747494782418984) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377247941) (lf 7010510423617259749390) (lf 125908377247941) (lf 125908377247941)) (lf 13282196222757233557544) (lf 10939924496))) (node (node (node (lf 2617319431) (lf 711647909048991760) (lf 2617319431) (lf 2617319431)) (node (lf 127554691580068) (lf 116560312827956) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535523123217) (lf 91270471270436) (lf 44535523123217) (lf 44535523123217)) (lf 1117027413064843444)) (node (node (lf 918828891648401546) (lf 7600833261072361553944) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987412517) (lf 1004396186398179364) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711950553) (lf 134153170223166) (lf 16711950553) (lf 16711950553)) (lf 3277077)) (node (node (lf 954862087250813060) (lf 1008916274136809500) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16845889707) (lf 666609714423037964) (lf 16845889707) (lf 16845889707)) (lf 1990887) (lf 3211601)) (node (node (lf 8191210140627843104918) (lf 9371864816135868874792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453701) (lf 855771900063236116) (lf 44535120453701) (lf 44535120453701)) (lf 7315742763) (lf 116561319460892))) (node (node (node (lf 40134926082057) (lf 94567664025616) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723179) (lf 8265069196502723313736) (lf 59927477723179) (lf 59927477723179)) (node (lf 102762089264516544363790356) (lf 846766893926121508) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8121147509)) (node (node (lf 7600770206283894702214) (lf 7527091320773662916632) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702322573477) (lf 14966882372) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810635) (lf 8560172059089269456956) (lf 1810635) (lf 1810635)) (lf 3490079)) (node (node (lf 1253401) (lf 92369580261406) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 9002749775282748817420) (lf 1564735) (lf 1564735)) (lf 7852564549) (lf 3211625)) (node (node (lf 352291) (lf 7822239236948668891180) (lf 352291) (lf 352291)) (node (lf 1044945627757707400) (lf 104463537258516) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906726093) (lf 13087637548)))) (node (node (node (node (lf 1335435) (lf 1144024267454660680) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 130306960629957) (lf 9003074038853966594068) (lf 130306960629957) (lf 130306960629957)) (lf 1949928)) (node (node (lf 7379454317793767399556) (lf 9150512881256066826256) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 25841409253391) (lf 123159530176596) (lf 25841409253391) (lf 25841409253391)) (node (lf 2023641) (lf 104465013653546) (lf 2023641) (lf 2023641)) (lf 2089087)) (node (node (lf 87970662170764) (lf 136349643374616) (lf 87970662170764) (lf 87970662170764)) (node (lf 1107986125593821334) (lf 666607515399782408) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15101305037) (lf 3359031)) (node (node (lf 972865490711134344) (lf 9371846796239801221150) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1540256) (lf 9002857861673805905932) (lf 1540256) (lf 1540256)) (lf 15638257831) (lf 3416479))) (node (node (node (lf 9463472261) (lf 7526956208386795044880) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 15033172014) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644899552838074382) (lf 15570567272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 136905641320661)) (node (node (lf 42333143965709) (lf 7526983234382605828120) (lf 42333143965709) (lf 42333143965709)) (node (lf 133602810945683) (lf 1062972117002059788) (lf 133602810945683) (lf 133602810945683)) (node (lf 5973385241) (lf 12751192120) (lf 5973385241) (lf 5973385241)) (lf 3178761)) (node (node (lf 99516071190675) (lf 113254932529180) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819341483) (lf 9127460872) (lf 12819341483) (lf 12819341483)) (lf 123709958095008) (lf 3293509)) (node (node (lf 10478164998020038557708) (lf 8264952085320225423400) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8412634141899923931268) (lf 9530114062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136904835915945) (lf 734173610880778264))) (node (node (node (lf 10134560903) (lf 86871082516496) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 139650057355316) (lf 1400875) (lf 1400875)) (node (lf 53331750395921) (lf 97867541135396) (lf 53331750395921) (lf 53331750395921)) (lf 8523800631)) (node (node (lf 25840603766799) (lf 94568200896536) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325524332597) (lf 122606552809508) (lf 64325524332597) (lf 64325524332597)) (node (lf 16711884953) (lf 134156391448686) (lf 16711884953) (lf 16711884953)) (lf 3424537)) (node (node (lf 3691241495) (lf 13690830876) (lf 3691241495) (lf 3691241495)) (node (lf 1126004373065121946) (lf 9002677717688710758412) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 1925315) (lf 3473749)) (node (node (lf 88521357598865) (lf 116559507521576) (lf 88521357598865) (lf 88521357598865)) (node (lf 44535120437257) (lf 6567779561946705330196) (lf 44535120437257) (lf 44535120437257)) (lf 15906726091) (lf 139651063988252))) (node (node (node (lf 79791760605869319544422404) (lf 1116971880478523408) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 116561655005256) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007206549) (lf 8560136017098110894116) (lf 134705007206549) (lf 134705007206549)) (lf 8121032761)) (node (node (lf 927828394254614662) (lf 9150485864056349065240) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702859460757) (lf 15839518828) (lf 134702859460757) (lf 134702859460757)) (lf 2056415) (lf 3260709)) (node (node (lf 10330573011789929414664) (lf 7600833264370896437278) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216607263) (lf 97865930522636) (lf 69823216607263) (lf 69823216607263)) (lf 16443580645) (lf 3178861)) (node (node (lf 1400995) (lf 8265042159511796252716) (lf 1400995) (lf 1400995)) (node (lf 5302231115) (lf 130851816718356) (lf 5302231115) (lf 5302231115)) (lf 15906480301) (lf 112163272884270)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144026468625399884) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 12080021550) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097464516) (lf 1098968479770247204) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16577896691)) (node (node (lf 9597722763) (lf 9371954874934276915216) (lf 9597722763) (lf 9597722763)) (node (lf 61027123585063) (lf 9372063005305799114848) (lf 61027123585063) (lf 61027123585063)) (node (lf 1728663) (lf 129753781469226) (lf 1728663) (lf 1728663)) (lf 1148555360443678942)) (node (node (lf 10134659219) (lf 1116979577059786780) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 738665109437841416) (lf 66524279136309) (lf 66524279136309)) (lf 778319) (lf 3326265)) (node (node (lf 10671579283) (lf 113260301500446) (lf 10671579283) (lf 10671579283)) (node (lf 1663171) (lf 81373390077966) (lf 1663171) (lf 1663171)) (lf 15503777959) (lf 3473791))) (node (node (node (lf 10000375941) (lf 774698303697944592) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 7822239241346715402292) (lf 57728185999397) (lf 57728185999397)) (node (lf 999912930287337614) (lf 97867272749106) (lf 999912930287337614) (lf 999912930287337614)) (lf 136905641205941)) (node (node (lf 81000834017446539126980612) (lf 86871619387416) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538930286643) (lf 14966439950) (lf 33538930286643) (lf 33538930286643)) (node (lf 8120901705) (lf 16375513144) (lf 8120901705) (lf 8120901705)) (lf 3244301)) (node (node (lf 117108257235077) (lf 139646432821276) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685041819) (lf 1044909887320424456) (lf 12685041819) (lf 12685041819)) (lf 876647) (lf 3424585)) (node (node (lf 10551960982613777399822) (lf 8264961092519480180776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 8781496933888400261134) (lf 5302198343) (lf 5302198343)) (lf 136904835899561) (lf 1008913529116033048))) (node (node (node (lf 11208351879) (lf 8264898028930557345808) (lf 11208351879) (lf 11208351879)) (node (lf 15772000427) (lf 113261912113206) (lf 15772000427) (lf 15772000427)) (node (lf 696403) (lf 11006509092) (lf 696403) (lf 696403)) (lf 16712130743)) (node (node (lf 81605370723237347941498886) (lf 7379508360984463310872) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538661720085) (lf 14161362986) (lf 33538661720085) (lf 33538661720085)) (node (lf 680011) (lf 9002857882564526833714) (lf 680011) (lf 680011)) (lf 3375389)) (node (node (lf 10268893319) (lf 15033171996) (lf 10268893319) (lf 10268893319)) (node (lf 33538661785629) (lf 87970325921804) (lf 33538661785629) (lf 33538661785629)) (lf 8929278100447367282850) (lf 3318163)) (node (node (lf 15100813471) (lf 139649252048936) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485877828) (lf 8781388850795878055956) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040943787) (lf 13087522846))) (node (node (node (lf 110511187370119) (lf 98965710602256) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915460059277) (lf 8265069198701746569292) (lf 103915460059277) (lf 103915460059277)) (node (lf 9003002018649834406036) (lf 11140530214) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905641238745)) (node (node (lf 44531361898505) (lf 9150503878454858579992) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098981675319574676) (lf 122607492333618) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1728667) (lf 3211559)) (node (node (lf 10330573028832560971784) (lf 1008893184392413214) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819292319) (lf 107761535320076) (lf 12819292319) (lf 12819292319)) (lf 15906676933) (lf 3342703)) (node (node (lf 88255274414894044227608610) (lf 9150503889449974857772) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15772278987) (lf 8707664924895688933396) (lf 15772278987) (lf 15772278987)) (lf 13503584176538450182190) (lf 139651063988270))))) (node (node (node (node (node (lf 1204357) (lf 13087719478) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 9150512896649229615148) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388872717) (lf 1062930883168108564) (lf 44535388872717) (lf 44535388872717)) (lf 17114718415)) (node (node (lf 110512261177481) (lf 7822320286348798918672) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739076749) (lf 136353133035596) (lf 130303739076749) (lf 130303739076749)) (node (lf 729111) (lf 7010609516003201613862) (lf 729111) (lf 729111)) (lf 136905708339416)) (node (node (lf 1225023080250851336) (lf 8265096191712208519192) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104730989123407855638) (lf 630578718380752904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510321749) (lf 3195179)) (node (node (lf 119307817394325) (lf 9150395795362336374814) (lf 119307817394325) (lf 119307817394325)) (node (lf 17114325151) (lf 134149814779916) (lf 17114325151) (lf 17114325151)) (lf 1892455) (lf 3309941))) (node (node (node (lf 4630585349) (lf 15033983072) (lf 4630585349) (lf 4630585349)) (node (lf 1035920284480454790) (lf 1117004865827602478) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 61028331806791) (lf 1062942981286101034) (lf 61028331806791) (lf 61028331806791)) (lf 9224480056519836713138)) (node (node (lf 11476787339) (lf 10200776728) (lf 11476787339) (lf 11476787339)) (node (lf 11289920813158069854242) (lf 1004380791624548364) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1630359) (lf 11945836594) (lf 1630359) (lf 1630359)) (lf 25770786912)) (node (node (lf 15944596496389) (lf 819749693805658140) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279119913) (lf 8560036922513145774088) (lf 66524279119913) (lf 66524279119913)) (lf 2089183) (lf 3309885)) (node (node (lf 33537051025421) (lf 136350046027806) (lf 33537051025421) (lf 33537051025421)) (node (lf 97926681115943859833552900) (lf 90169483231246) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13282128667113555558440) (lf 900827137522073616))) (node (node (node (lf 13221798021) (lf 9663905808) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402121) (lf 7822338320538517733428) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412365) (lf 1098981673909780540) (lf 53331750412365) (lf 53331750412365)) (lf 1117027414004367540)) (node (node (lf 774698310208405636) (lf 9150341748868272947224) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661834773) (lf 1826976) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711885013) (lf 130854501072956) (lf 16711885013) (lf 16711885013)) (lf 3457297)) (node (node (lf 954862087250813074) (lf 12214255644) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819259547) (lf 639588118269378572) (lf 12819259547) (lf 12819259547)) (lf 1876163) (lf 3440975)) (node (node (lf 105014032031887) (lf 109962437656616) (lf 105014032031887) (lf 105014032031887)) (node (lf 13893165191) (lf 801728704534691860) (lf 13893165191) (lf 13893165191)) (lf 9150634525732254580904) (lf 13086605340))) (node (node (node (lf 22541666230281) (lf 7600833256674315042832) (lf 22541666230281) (lf 22541666230281)) (node (lf 24741897609229) (lf 136351656640566) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 801730897383931940) (lf 1744981) (lf 1744981)) (lf 16577781943)) (node (node (lf 113810124972175) (lf 9150395792063801491480) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915996995749) (lf 14161510460) (lf 103915996995749) (lf 103915996995749)) (node (lf 1007643) (lf 1098981670956531768) (lf 1007643) (lf 1007643)) (lf 3408159)) (node (node (lf 12282224791) (lf 6715371534432717832222) (lf 12282224791) (lf 12282224791)) (node (lf 1548461) (lf 6567779557548658819084) (lf 1548461) (lf 1548461)) (lf 7852630117) (lf 3514795)) (node (node (lf 1008894837821472912) (lf 98967589650476) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107668906121) (lf 97866467393556) (lf 128107668906121) (lf 128107668906121)) (lf 1639370194860933164) (lf 13087604776)))) (node (node (node (node (lf 1204359) (lf 954873085252239432) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 116559775957036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344237589254090412032012) (lf 882786896194338836) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15973843176)) (node (node (lf 7379454313395251101828) (lf 8265060158517142978576) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062952877763674252) (lf 136353267253326) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1777875) (lf 97867943788586) (lf 1777875) (lf 1777875)) (lf 2089211)) (node (node (lf 88520417992841) (lf 9150593950447406153752) (lf 88520417992841) (lf 88520417992841)) (node (lf 855784546461073558) (lf 78074452492296) (lf 855784546461073558) (lf 855784546461073558)) (lf 6241820701) (lf 3162419)) (node (node (lf 7969714099905612644488) (lf 9371765731446508404766) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12752224416) (lf 1044912086343680012) (lf 12752224416) (lf 12752224416)) (lf 16040927463) (lf 3449251))) (node (node (node (lf 2483200005) (lf 17047249022) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174565) (lf 1117009263874179118) (lf 31338833174565) (lf 31338833174565)) (node (lf 100948774286038799349235726) (lf 12751994942) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13724918087124272316468)) (node (node (lf 7453250302387237781643) (lf 711652307095502872) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 14966423564) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510288981) (lf 129754318340146) (lf 6510288981) (lf 6510288981)) (lf 3318163)) (node (node (lf 46732801187861) (lf 11543085084) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511308765289750364200) (lf 103363220307976) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 123709958095064) (lf 3195205)) (node (node (lf 10478164998020038606868) (lf 1008898681950552104) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 117111747289221) (lf 93468018163726) (lf 117111747289221) (lf 117111747289221)) (lf 16712016103) (lf 13087408144))) (node (node (node (lf 2617368583) (lf 6715326490739862650896) (lf 2617368583) (lf 2617368583)) (node (lf 1044928033423917192) (lf 9371900851529957670964) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750412305) (lf 8560036937906308562980) (lf 53331750412305) (lf 53331750412305)) (lf 2023543)) (node (node (lf 918828891447050372) (lf 7822194189957278826520) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412501) (lf 14161313828) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101272217) (lf 129755526299716) (lf 15101272217) (lf 15101272217)) (lf 3293461)) (node (node (lf 1237015) (lf 13422362652) (lf 1237015) (lf 1237015)) (node (lf 855787295240175770) (lf 6936642381429482881036) (lf 855787295240175770) (lf 855787295240175770)) (lf 1892547) (lf 3375445)) (node (node (lf 8191210140627843104910) (lf 8265069178910537269288) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 40136939708425) (lf 882793497827508244) (lf 40136939708425) (lf 40136939708425)) (lf 7449960491) (lf 123158389325852))) (node (node (node (lf 79790579942186610048679940) (lf 9371720687753653223440) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403964941) (lf 9150512912042392404040) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632852) (lf 855774093315080228) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121131113)) (node (node (lf 927820697673220230) (lf 100065759117336) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702322573461) (lf 1826896) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056413) (lf 1044938474622943292) (lf 2056413) (lf 2056413)) (lf 3522847)) (node (node (lf 31337759301641) (lf 9371702681051725103134) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638307647519) (lf 91268860657676) (lf 34638307647519) (lf 34638307647519)) (lf 7852564517) (lf 3260777)) (node (node (lf 417827) (lf 100067101294636) (lf 417827) (lf 417827)) (node (lf 8560262138234951729288) (lf 107762072190996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726061) (lf 107214463729710)))) (node (node (node (node (lf 1597579) (lf 1144024269602144328) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 819754091852234798) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793800333) (lf 11007164452) (lf 121509793800333) (lf 121509793800333)) (lf 1933544)) (node (node (lf 1006739467) (lf 113259361976336) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 136353669906516) (lf 61026049810471) (lf 61026049810471)) (node (lf 1777815) (lf 107763548586026) (lf 1777815) (lf 1777815)) (lf 8523800639)) (node (node (lf 87970662170760) (lf 9372062965723380514840) (lf 87970662170760) (lf 87970662170760)) (node (lf 1107989974220062870) (lf 10738532360) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 14832804045) (lf 3424567)) (node (node (lf 972865490711117960) (lf 9150503881753393463326) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 565315) (lf 882782498147827724) (lf 565315) (lf 565315)) (lf 16040911047) (lf 3359103))) (node (node (node (lf 10000343173) (lf 7822104113566684741648) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 1144037459110920238) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717199) (lf 15839002732) (lf 131405532717199) (lf 131405532717199)) (lf 136905641320629)) (node (node (lf 42334217707533) (lf 7600770210677578252312) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308953267) (lf 1071979316256817164) (lf 16308953267) (lf 16308953267)) (node (lf 6510288969) (lf 655416) (lf 6510288969) (lf 6510288969)) (lf 3227913)) (node (node (lf 117108257235091) (lf 123151745138716) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819341467) (lf 127552476479496) (lf 12819341467) (lf 12819341467)) (lf 123709958062240) (lf 3342661)) (node (node (lf 1302559) (lf 9150395800859894513704) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 129751902421006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16712016101) (lf 878288798956634136))) (node (node (node (lf 11208302727) (lf 9371657637358869921808) (lf 11208302727) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 9150485880549023481910) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750363153) (lf 11006312484) (lf 53331750363153) (lf 53331750363153)) (lf 16712130803)) (node (node (lf 43432789811215) (lf 819738698689396760) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638464533) (lf 1062972118612672548) (lf 31339638464533) (lf 31339638464533)) (node (lf 9150593986187708924056) (lf 846774590507515954) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3473689)) (node (node (lf 3691175943) (lf 13825064988) (lf 3691175943) (lf 3691175943)) (node (lf 1126003272882405530) (lf 765699906978791436) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 1925283) (lf 3539285)) (node (node (lf 10805829785) (lf 123156577386536) (lf 10805829785) (lf 10805829785)) (node (lf 48933166948361) (lf 738671706507608084) (lf 48933166948361) (lf 48933166948361)) (lf 15906726059) (lf 900827138461597726))) (node (node (node (lf 84122371432583) (lf 9664053264) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723149) (lf 123158724870216) (lf 59927477723149) (lf 59927477723149)) (node (lf 134704470204565) (lf 9002857874867945439268) (lf 134704470204565) (lf 134704470204565)) (lf 8120901689)) (node (node (lf 1187857) (lf 109961363914776) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 15973736558) (lf 134702322458773) (lf 134702322458773)) (lf 1826971) (lf 3309861)) (node (node (lf 10330573028832560988180) (lf 9150359766565317345310) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564855) (lf 9395699724) (lf 1564855) (lf 1564855)) (lf 15638241477) (lf 3244397)) (node (node (lf 1466531) (lf 9150485875051465343020) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 134150351650836) (lf 13893214411) (lf 13893214411)) (lf 1067481769849749676) (lf 123158389325870)))) (node (node (node (node (lf 1089541) (lf 13826023502) (lf 1089541) (lf 1089541)) (node (lf 100616656707719) (lf 1144013269854748718) (lf 100616656707719) (lf 100616656707719)) (node (lf 990904631520952460) (lf 11141382182) (lf 990904631520952460) (lf 990904631520952460)) (lf 16846332147)) (node (node (lf 10403029131) (lf 136349106503696) (lf 10403029131) (lf 10403029131)) (node (lf 61026049777679) (lf 139653010145376) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827015) (lf 134151828045866) (lf 1827015) (lf 1827015)) (lf 1148555360443547838)) (node (node (lf 10403094675) (lf 10603446300) (lf 10403094675) (lf 10403094675)) (node (lf 31339772715033) (lf 6936714436824497684488) (lf 31339772715033) (lf 31339772715033)) (lf 1040479) (lf 3178813)) (node (node (lf 10671579275) (lf 116558836432926) (lf 10671579275) (lf 10671579275)) (node (lf 1613893) (lf 9002677718788222386190) (lf 1613893) (lf 1613893)) (lf 9076870068535266164902) (lf 3211649))) (node (node (node (lf 11074117765) (lf 79167924437008) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 100067638165556) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998050958) (lf 103364830920760) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 136905641074869)) (node (node (lf 112709673787531) (lf 9371657641756916432920) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638579237) (lf 14161182740) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973286937) (lf 107764756545596) (lf 5973286937) (lf 5973286937)) (lf 3293453)) (node (node (lf 117110136316053) (lf 819754091852234780) (lf 117110136316053) (lf 117110136316053)) (node (lf 16845873331) (lf 7231970428395444469768) (lf 16845873331) (lf 16845873331)) (lf 942183) (lf 3457353)) (node (node (lf 10551960982613777367054) (lf 100066832859176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893181639) (lf 9002866869972572291086) (lf 13893181639) (lf 13893181639)) (lf 16712016073) (lf 10939990040))) (node (node (node (lf 13355835527) (lf 92368640737296) (lf 13355835527) (lf 13355835527)) (node (lf 15771984011) (lf 116560447045686) (lf 15771984011) (lf 15771984011)) (node (lf 1745107) (lf 127554355527716) (lf 1745107) (lf 1745107)) (lf 17114783987)) (node (node (lf 87420906365067) (lf 7527082313574408159256) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325524299813) (lf 14966669354) (lf 64325524299813) (lf 64325524299813)) (node (lf 1007699) (lf 9003074055346641010738) (lf 1007699) (lf 1007699)) (lf 3391773)) (node (node (lf 12282175639) (lf 1144037459110920220) (lf 12282175639) (lf 12282175639)) (node (lf 1423171020843745308) (lf 846764700271607820) (lf 1423171020843745308) (lf 1423171020843745308)) (lf 7315726437) (lf 3375457)) (node (node (lf 10805780625) (lf 819749693805674540) (lf 10805780625) (lf 10805780625)) (node (lf 99135164195684672269221896) (lf 9002749779680795328532) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16846250155) (lf 1144021518340046878))) (node (node (node (lf 84122371432581) (lf 8264961079325340647440) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304812884139) (lf 9150512914241415659596) (lf 130304812884139) (lf 130304812884139)) (node (lf 9002984002601856041108) (lf 103365233573926) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1121531563521933528)) (node (node (lf 44531361882121) (lf 112160387203096) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675319459988) (lf 1062972119552196658) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 2056395) (lf 3227943)) (node (node (lf 88520954929301) (lf 1116979577059917854) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114325175) (lf 9395896332) (lf 17114325175) (lf 17114325175)) (lf 15906676901) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 112161729380396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893197963) (lf 9002812830075578630164) (lf 13893197963) (lf 13893197963)) (lf 17114718443) (lf 12080930868))))) (node (node (node (node (node (lf 1335429) (lf 1144021519950659638) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 113261241024556) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162573) (lf 1071938082557067284) (lf 59928820162573) (lf 59928820162573)) (lf 1144045712696983758)) (node (node (lf 110512261243017) (lf 9150485859658302554128) (lf 110512261243017) (lf 110512261243017)) (node (lf 846771849111306380) (lf 139651667968076) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 581655) (lf 7231970444888118886438) (lf 581655) (lf 581655)) (lf 136905574121688)) (node (node (lf 1225023080250834952) (lf 9150539907251877609496) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93696104730989123407757334) (lf 6936606350433440595976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6510321741) (lf 3244331)) (node (node (lf 119307280490633) (lf 98966650126366) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819341473) (lf 801717703244398604) (lf 12819341473) (lf 12819341473)) (lf 7449944167) (lf 3342709))) (node (node (node (lf 1409392645) (lf 1144037463741677664) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 13690830894) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523106831) (lf 11946688562) (lf 44535523106831) (lf 44535523106831)) (lf 2007157)) (node (node (lf 13624270987) (lf 1143997876691763224) (lf 13624270987) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 1004392886252634124) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023575) (lf 103366038880306) (lf 2023575) (lf 2023575)) (lf 3187075)) (node (node (lf 29139004497941) (lf 918828887084204060) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119897) (lf 93467615510536) (lf 66524279119897) (lf 66524279119897)) (lf 1826975) (lf 3350935)) (node (node (lf 33537050976269) (lf 139648580960286) (lf 33537050976269) (lf 33537050976269)) (node (lf 117111747322053) (lf 91268994875406) (lf 117111747322053) (lf 117111747322053)) (lf 108807751456828358694338600) (lf 918841536031588368))) (node (node (node (lf 1105927) (lf 1143993478645252112) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 112162266251316) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523155985) (lf 1071961175657136190) (lf 44535523155985) (lf 44535523155985)) (lf 9150688575524852891828)) (node (node (lf 918813498284261508) (lf 92369177608216) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325524299827) (lf 122607493185586) (lf 64325524299827) (lf 64325524299827)) (node (lf 14564368537) (lf 134153036005436) (lf 14564368537) (lf 14564368537)) (lf 3522833)) (node (node (lf 7822230218758660702340) (lf 1144014369366392860) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16845889715) (lf 81373255860236) (lf 16845889715) (lf 16845889715)) (lf 1876131) (lf 3457359)) (node (node (lf 105014031999119) (lf 9371846801737359360040) (lf 105014031999119) (lf 105014031999119)) (node (lf 8486430125394151096454) (lf 87970862792724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1925227) (lf 109964249595932))) (node (node (node (lf 40133852274697) (lf 8264916043329066860560) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964965) (lf 139650191573046) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135043605) (lf 6936777502612443775012) (lf 64327135043605) (lf 64327135043605)) (lf 9372063017957968363702)) (node (node (lf 113810124955783) (lf 98966247473176) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702859460787) (lf 14966816828) (lf 134702859460787) (lf 134702859460787)) (node (lf 1827037) (lf 1099008059235991608) (lf 1827037) (lf 1827037)) (lf 3440927)) (node (node (lf 12282159239) (lf 7379454321087469649950) (lf 12282159239) (lf 12282159239)) (node (lf 12685058221) (lf 738667308461096972) (lf 12685058221) (lf 12685058221)) (lf 7315693637) (lf 3539297)) (node (node (lf 303139) (lf 7379517379178834346028) (lf 303139) (lf 303139)) (node (lf 1044953874296258756) (lf 9932570644) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 13429720636300764741676) (lf 1008913530458210348)))) (node (node (node (node (lf 1597575) (lf 1008916280780783688) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 123156845821996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130305886871749) (lf 8560172037099036901396) (lf 130305886871749) (lf 130305886871749)) (lf 15973843176)) (node (node (lf 7379454317793297612932) (lf 9150503874056812068880) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062952877763625100) (lf 139651802185806) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1827033) (lf 11408965674) (lf 1827033) (lf 1827033)) (lf 2056435)) (node (node (lf 88520417976457) (lf 123155503644696) (lf 88520417976457) (lf 88520417976457)) (node (lf 1107989974220161190) (lf 720657313366704136) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 6241755165) (lf 3195187)) (node (node (lf 972865490711134356) (lf 9150485867354883948574) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12752224416) (lf 1098955282677432332) (lf 12752224416) (lf 12752224416)) (lf 16577798375) (lf 3187075))) (node (node (node (lf 4630683653) (lf 684626310076760080) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 14227767342) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 13154648132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 112434528969722038816768052)) (node (node (lf 1155085) (lf 6641539518842936737816) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 122604942393356) (lf 12148170899) (lf 12148170899)) (node (lf 5973385289) (lf 134152364916786) (lf 5973385289) (lf 5973385289)) (lf 3350935)) (node (node (lf 83418980840614172431630340) (lf 109955994992668) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511308765289616048152) (lf 104462731952136) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1013431976714764448) (lf 3227973)) (node (node (lf 10478164998020038606860) (lf 11274666024) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8412670172896167502018) (lf 6936741461720796839950) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638257865) (lf 1144021517400522768))) (node (node (node (lf 4764852231) (lf 8264852992934283558928) (lf 4764852231) (lf 4764852231)) (node (lf 127554691580040) (lf 123157382692916) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750395977) (lf 9002758795676143108132) (lf 53331750395977) (lf 53331750395977)) (lf 8523817079)) (node (node (lf 918828891648401540) (lf 8264916047727113371672) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538930286629) (lf 14966620196) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711885001) (lf 129757942218856) (lf 16711885001) (lf 16711885001)) (lf 3375385)) (node (node (lf 2080579607) (lf 1008918473160097820) (lf 2080579607) (lf 2080579607)) (node (lf 1126004373065187498) (lf 7010429357724455305228) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 1892515) (lf 3391829)) (node (node (lf 8191210140627843072142) (lf 113260972589096) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120453641) (lf 1098966279941685268) (lf 44535120453641) (lf 44535120453641)) (lf 16040960235) (lf 1335324))) (node (node (node (lf 79791760533807327459983364) (lf 819734300642885648) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538124849165) (lf 113263120072776) (lf 33538124849165) (lf 33538124849165)) (node (lf 134704738771141) (lf 1044925280483213348) (lf 134704738771141) (lf 134704738771141)) (lf 8121131065)) (node (node (lf 927828394321764490) (lf 7822320290746845429784) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 103915996881045) (lf 15571083368) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810587) (lf 1071960072789819452) (lf 1810587) (lf 1810587)) (lf 3178789)) (node (node (lf 31337759285257) (lf 774706000413687838) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216672815) (lf 6936723446222775697420) (lf 69823216672815) (lf 69823216672815)) (lf 6778560549) (lf 3309929)) (node (node (lf 1351843) (lf 9371765739143089799212) (lf 1351843) (lf 1351843)) (node (lf 1044953874296258696) (lf 127553281785876) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 15906676941) (lf 107214597963822)))) (node (node (node (node (lf 1335443) (lf 927853686511222860) (lf 1335443) (lf 1335443)) (node (lf 30239724199943) (lf 954862082686615598) (lf 30239724199943) (lf 30239724199943)) (node (lf 130305886822541) (lf 801730904363253796) (lf 130305886822541) (lf 130305886822541)) (lf 1990771)) (node (node (lf 2885787659) (lf 116557896908816) (lf 2885787659) (lf 2885787659)) (node (lf 61027123585067) (lf 139652204838996) (lf 61027123585067) (lf 61027123585067)) (node (lf 1728711) (lf 11409162282) (lf 1728711) (lf 1728711)) (lf 8523735103)) (node (node (lf 87970662154376) (lf 139648178307096) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339772813353) (lf 87970057682952) (lf 31339772813353) (lf 31339772813353)) (lf 123160135106764) (lf 3506487)) (node (node (lf 1269787) (lf 112160789856286) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1071933684510752780) (lf 1614019) (lf 1614019)) (lf 16040911015) (lf 3383707))) (node (node (node (lf 11074084997) (lf 9150269686876188377104) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 16643981358) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532684431) (lf 15973220462) (lf 131405532684431) (lf 131405532684431)) (lf 134706483601589)) (node (node (lf 42334217805837) (lf 7822131139562495524888) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929043885775664726162) (lf 1098994316951322636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120967257) (lf 15570108472) (lf 8120967257) (lf 8120967257)) (lf 3293449)) (node (node (lf 117110136283283) (lf 136347495284764) (lf 117110136283283) (lf 117110136283283)) (node (lf 16845889725) (lf 129751499767816) (lf 16845889725) (lf 16845889725)) (lf 843877) (lf 3375433)) (node (node (lf 10551960965571011592206) (lf 98967321215016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 78070694739982) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638241481) (lf 878294296514854936))) (node (node (node (lf 13355786375) (lf 7527028265980833103888) (lf 13355786375) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 109963377180726) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396576851988690042896) (lf 103365099356196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17114800375)) (node (node (lf 43433863553039) (lf 954846689523777560) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325255864357) (lf 1099000915631702052) (lf 64325255864357) (lf 64325255864357)) (node (lf 761931) (lf 1062947375842525234) (lf 761931) (lf 761931)) (lf 3490073)) (node (node (lf 10268893331) (lf 14227767324) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372394033306) (lf 10738565132) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 1990851) (lf 3359063)) (node (node (lf 10805829777) (lf 9371954888128416448552) (lf 10805829777) (lf 10805829777)) (node (lf 57729259970569) (lf 6936714443421567451156) (lf 57729259970569) (lf 57729259970569)) (lf 16846282987) (lf 954870333990141982))) (node (node (node (lf 92918464454791) (lf 1143993478645399568) (lf 92918464454791) (lf 92918464454791)) (node (lf 95119232770189) (lf 136352864600136) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406084) (lf 93469628776486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 113643491687329514818043960)) (node (node (lf 9346855575561) (lf 9371846792941266337816) (lf 9346855575561) (lf 9346855575561)) (node (lf 846776247694688404) (lf 16376291444) (lf 846776247694688404) (lf 846776247694688404)) (lf 1728715) (lf 3326245)) (node (node (lf 84628054252196339615170568) (lf 94568603549726) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564831) (lf 103363488743436) (lf 1564831) (lf 1564831)) (lf 15638241445) (lf 3260781)) (node (node (lf 29140078370853) (lf 109962706092076) (lf 29140078370853) (lf 29140078370853)) (node (lf 15772262603) (lf 801722101290909716) (lf 15772262603) (lf 15772262603)) (lf 1957999) (lf 1335342)))) (node (node (node (node (lf 872488965) (lf 14228414548) (lf 872488965) (lf 872488965)) (node (lf 127005875314855) (lf 12214255662) (lf 127005875314855) (lf 127005875314855)) (node (lf 1062962225558880396) (lf 91270202982438) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16443662515)) (node (node (lf 11476770955) (lf 139647641436176) (lf 11476770955) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 139654620758136) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 2023647) (lf 7010609518202224869418) (lf 2023647) (lf 2023647)) (lf 1148555359906676926)) (node (node (lf 12013707411) (lf 1144001175226662940) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 8560027915313891016712) (lf 66524279136297) (lf 66524279136297)) (lf 778271) (lf 3195197)) (node (node (lf 1302683) (lf 9150593953745941037086) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 10738581518) (lf 46734412161093) (lf 46734412161093)) (lf 1908841) (lf 878285499884830736))) (node (node (node (lf 13221601413) (lf 819734300642738192) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999369) (lf 9371765743541136310324) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998018190) (lf 127554087092280) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 134705544077493)) (node (node (lf 112711552835723) (lf 6715371531134182948888) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638579221) (lf 14966489108) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901657) (lf 12617121852) (lf 8120901657) (lf 8120901657)) (lf 3211535)) (node (node (lf 117110136283269) (lf 12080021532) (lf 117110136283269) (lf 117110136283269)) (node (lf 12684976283) (lf 8560136001704948105224) (lf 12684976283) (lf 12684976283)) (lf 1892581) (lf 3391821)) (node (node (lf 86441664369572064459407374) (lf 9371765736944066543656) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503794375) (lf 1071934784022380558) (lf 15503794375) (lf 15503794375)) (lf 16712016041) (lf 13087473688))) (node (node (node (lf 11208417415) (lf 774698303832293392) (lf 11208417415) (lf 11208417415)) (node (lf 1053936882281627786) (lf 9371900852629469298742) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728707) (lf 129753378816036) (lf 1728707) (lf 1728707)) (lf 16577880247)) (node (node (lf 113809185431691) (lf 7600869289869380583448) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325524299797) (lf 1062972119015325738) (lf 64325524299797) (lf 64325524299797)) (node (lf 679963) (lf 882808885621522488) (lf 679963) (lf 679963)) (lf 3440925)) (node (node (lf 10671546515) (lf 16643981340) (lf 10671546515) (lf 10671546515)) (node (lf 173726931255340) (lf 87970326118412) (lf 173726931255340) (lf 173726931255340)) (lf 7852597349) (lf 3408225)) (node (node (lf 123705863905425) (lf 927836086473179180) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135754527527676485877768) (lf 91269397528596) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15772246187) (lf 900827139132686376))) (node (node (node (lf 92918464454789) (lf 100065222246416) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739125901) (lf 113263388508236) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002017000365523092) (lf 11140726822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905708437736)) (node (node (lf 1224988445433233416) (lf 8265069170114444247064) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1499191) (lf 1099000916571226162) (lf 1499191) (lf 1499191)) (lf 1663131) (lf 3260711)) (node (node (lf 84122774184073) (lf 10603577374) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325151) (lf 127552744914956) (lf 17114325151) (lf 17114325151)) (lf 16443547845) (lf 3195253)) (node (node (lf 99517413531813) (lf 9371864818334892130348) (lf 99517413531813) (lf 99517413531813)) (node (lf 8634004080183119200394) (lf 846758097833099284) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943823) (lf 13087703092))))))
set_option maxRecDepth 524288 in
private def p26313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdb467c418d877a370a041c4d10106045c08a809b019a00fc01d83e9094a06323cbc0b316d91b1e39486c68e871e5c3a1417b83e635a20b8c17b090a05c270cc36f1c21120e2428483060d385e22d84b1025a18ac286846c88ef117423b4e158166111c0814d8d88ba3632709c495094e1a0233ec6590b5a19f26fcc4b31bf1341e640823f1a0d384610a83068e171df43854e0f825206b223dc45d08f504fe09f8137003538362938165033e0742705c3f50a05362e096850d0c56367a187c3750a42362a186c30d094e0c3a704c50d0252053c6d44e0789da13bc1a84daf8a4e36ba298c5210a6136fe27784e71b7d381629085329c0701f403a801a9c03116c1cf84688e271e5c3894531899a14c23abc7970eae122a6ffc65d0cc2156a6fec521099214b23cdc79b0e8f1df43a34dfb80ce05e2582c0b300ce2c126fcc12902e937de1bf85270d1a37a434e447b827a11ea6fac4610a0537ce67b801a9be3196c3404def80ce05ca6f6c577041533f62938cfc9bd712d422a852a9bd3127c2538cfd86ee33f26c0c45d1b011bb639486ec9bcf1b9c18287158f1a1c526f2c7610da71e343694de38cb219542ad47818f121e026e1c60508711b8e292837f0396140434e468b9b861b8a344c68b0d12156a6f0c03b028200440664ddf853233126eec0e50875376e22e851508f5376622e847a88ef0e9c23b4dd788ba11da6eac1ad1ba71b743684dd18332053c6cc81b88127340c0ba4091812200040494d9b8b6a366a6e7c6350c76156a6e6c1291b3f116c6cf4dcb85560d326e4c2ab06a1371e2fe86010ab53716269818e9b871e5c3ae4dc18a4e0dec6dfc16503951d9626987649b5312cc22d8da89b7b196c6ddc4cf0b7a1a123cac7970f2936e62de86149b6f03dc0d54db58cb605946d9c2ab062136c61bb838c9b5f0e040b28cfc9b5b16f430943838706362a6d5c3bd07dd1d3e3a787398f261ce23a8c78d0ea10b9e17383109b5311b40ba8da78e9e1e4c3684da58d1a195c6d1c52506f21a726d0c74f0f261b926cfc46d1b3b1d443c686df0359366e32b85250b5a156c34585fd0d351d960ae818e8dd71d9437546dd8f261b726ccc1ad1b2f1b8c3cb86da9a8314846a04d958cae364e31e8d91898a1a026c7c4b90a5507f601881fc9b1b14541d384789a87027c6a1459b8b3616642544d8b8d1a198c34e4d898ae217d26c3c03b01991b5e3b286d69afb027c0624d71899e1a026a5c5931ae1033e2bc85f48197032c00180ce8f1f134c0c847058b2e176c6a582288df3173414c809904a914e6026829303ce14e410c85370a7607ec6be8d828a73079c37c86fb0f1e1e44377870503f614e46c14d8581d201642544d378922124c69b47238ef21c8a6c1c099052609526c0c51108f535fe26785c30d0535f638186ee8e671d6c3994d7b882210642814d79823e35de01d81409aeb163c2ad43c18782006a693c39508ce0e8a2b6c1e70ada0b740fd45e58b9217923c3c5ed0ab51abe0218d268d0f1abc3c3467f8cfe124c3434d738346068400d4d7180b608a26b7c7070b2a34fa6b6c5db0c1d35ae0d08350854b07a418182a4838f071c0744d698baa097a6b3c7811acb1e243ba47858efe1e443b543b7872e105c1db43a5872a15ac23383a48e1b07bc02082ef0421103e209840f0a051b663c7870c8d631ac436c46ad8d5a1e126b1c397076d1aa6337862c8bd31cbc35487750bd11e0e39887790f051c7638e835e9ac315dc30a472b8aee15f430a46ab8baa17d2353c1190c3207b439587310d4e1aac38686cb0f060a9c3178321025d357e0f7803d050208226aec05b0449356e12186149ab31e3c37c46fd83de01142c1820e8b2b1aa437e405d8732017421b8595078d355e2e885d30a0535560f785810c3e084400282b69aa71bec6a8c7910e091c76381871c9a9f0e5c022858307651b361cb80450b060ed2356c6ad0d991c0e3c787028e1f1e443874d4d8df21a9c3b485a29a97002c12f4423892a0c5220fc42309d6107a35ec75b0d79352635d8d478f121cba6a2c1ef008a160c10646f18f121bc26a1c5db04bd350628884c10a5d34fe0f5804d0526086269ec7970dc503c624586e70f1a1d62077c0ef001603c2323c61f05d6191a597cb2716420a445974d3b8b2e34e62e786069a6f148434d84fd08711cf63be873c9a6b1484264852e9a67148426585309a2b148468a4d138a46344a698caeb15d212a22eec5dd04bd34be25485030c42156c34586669a5b0d54695c6910d1e156a694c19d00350fc61df83c104510fae1f8849107d5349e1cb84750afe0eda692c5d90bae140a691c4d1032122b645680d7116916ae3c9874e8b5316ac29b85a89a43143423581ab1a3f1d443c686de9a3b14240d5852b1a371b743c9875e881b0fcc2064d118992148468884eb0a59346609e81909a2f148c1de8d1587ea10ea689c3bd087d34461de85210875343e346869e9a1b14444ce4d0b8a42144c2964d0987ea106a683cb21165608d459a4d0582f2340e37187970d9d1d2e2698192832b177c281418b832a12540c5445987a60e8422c834f8e5a1e443a5434d869e14041a64d018b96179267fc15f0336074267ec19f039533ee251849307db021c1f64cf982a606e267bc09d0142140a67ac5550a8201041084cf3823e0ada678c1e703f9) (q (ReplayFast.packedGroup 6 0x3c6625381d09e2f0db478ac0d303793c4e24a849306ea36ca6d4c14f02560c640ba8da90d9e136469e8cf89e2300f41084f0f8af23c362e7855a9e171a341a84ec581aa3b142174f098b861a12504c0d5036d233e46788cd09722822467c4b3095a233a783c7350ded3c162bd83b29e070e7c096877e9e0313346854eff833233e277ec19903713b1e36d8d3d0e863b1c0db4efb8a96190a77cc57f075d3bde30e86429deb026c0624ef382ba064a778c3bd08713bbe0cc81ac9ddb01e40ad878e9dd7129c0c74ee989fe1082773c03f1dcb15fc1da4e5b8776396a771c4d31dc316fc3424edf876a15ec2104edd80b608a2756c3bb1d593b6e345852a9db302040c54ed78cae1a6a76ac08103253b4e15a86248b7716ec2ad4ed18b06358a691c0871a453b3e25381929d9b05640c94ec99d9211b2765c46b1d9316ac3af852a9d8f121c2164ec589c606da761c05504953b0626485349d7f1b740d54d338a2634ca6f2cde51cad3af60a883211bf13aee01f83b29d73053c06a81731d1f1b4c7474eb7894e072a75ac5bf0cfd3ace1dd80d51d663a3a735ce6b08d93ace39483de9d6301440454eaf829e3ab606a87929d570e147514ea981163a9e00681409d4b18f43404ea38d1a1a72750c7470dd1386e3138e1a9d3f106c01f83b49d3b00ec06242ad8cbe0ab43124e9b8ab63a661fd85ff08713a5e0cf81d09d2b00d40454e9380220502748c54b0c813a3e37387450f253a366ff869a9d170e7420f44359a4a10d41ff4e8987f21072743c151064205e2742c03907613a0e2bc86829d030fdc2814167813603320b0c16702c139fe265852c9cfb053c0cc81b68e830bc4128442b8f3610aa205c39f08d6102c3a0875287b7142c1cf83db08d539ee0af801a9cf31bdc3ac85a29bd715fc1d9471b8b561ca4369846d02e6189c2438dea8d0f18b419686870e35192e1fa84388c8b192c2a186449cef132c29a4e7589c610b2739c15f02411d3e3a783dc9ce3165c1144e198a1e04a46fc839f1c3139be331869c9cdb17041f54e6b9b4e05ca734c09f0199399e28884c10a59399602285830421396e1f9842a9caf14247304e5585560c32726c4a30d09010e02183b29c9318f433f4e199b4e11aa6f5ce5b07bd37462f1860c9b9b15d41d74d9f840a080c6b14d83877a0f9a6b2c31d1ca9348601a803908f1015e02b84a89a3b0eac6eb4d19808211f20b0c16100351e4e28d8e5688b3131c6b24395872a11623c8c4d31c911e362868d9e8f17147c6e847898a1a3732353c2c10d4d1dfe22d8d208efb146468e477b8ca638623bcc2df1c991c1628c8dea83fb15bc0fe45e58aba17920f4c1e91b050aa60f98704854f131c68c41bb8a3e06ea0f6c1ed054d09560f682a8843307a410c41eb83d6095212bc1eb04ad0e861ca83a087470e541d141fb83ce07ea216c51b085911b622d846c88d3116c23441bf8a3e06fa0dbc51f036d06f628f81bc8d33147434c44338a3610ca218c51b086110ae28d842a885f146c21741f983ce07e235ac7890d691dc63c8877e8e5b1e44396471f8f221c7a3a0c77d0e811b163be86c489171e34245475b8f1a1e2a388c7930e211c9e393877a8eb31c9c3b847358e4e1cd2360c75b0d811ade3ad86b68e331de438c46cb8ef21b2a245c7590915086e0f4821a9cc7054c0dcc51f0371398625c852b8a3214aa23bc4c30a2a11da71ec4d31c79397e0f18e04874b00bc1d24d4b83e2352a37cc1eb0df135760f88d5c9a8707cc6a146478b02191a6aac2eb1aa90fc60f883f08bbb07cc2ee4d0f8a4a343a108c1ef0421083e0f7820e875f0e5c1d743b5872e0ed2312c4610c4904862318120841707bc105420d83de0832104c1ef0411089e0f88226845307c4114452f8a4214ba112c1f10449088e0f88222844307c4110447f88ba11fa23cc45d08f111f622e847c87ff0e6c1ff43b1872e0ec21d9c397076510ee291843a8a6b148429a43c787320f1a12fc1f304bd10f6291843c8873148c21c443f8a4610fa220c52308811a6e292869a8d3f149434f42b783ea0ada679c1f519e51d2e0ae874a839f149c0e741c98a4e07220e5c5270395073629381cc8d3b149434e46a18a4a1a82706c3811c1939762648d0a99ff149c67f4e5b8b3e19fa0e8c52703a139661b58e409caf06dc271842c9cab05446c7c4b90a3205e46f28d8e9ca70fd42104e5182a20c1a727c5111bf9393616c82e118d5380e32b86810d0a18cc6cd4d65831e064c09a8e0295ef0e040b283108e7f119c57b472f8bce359439747398c4e19fa206c3bb081a0f7439c873e9c9705740c84e498cae1a0434286351b350f6e3a783da9c8f0374070801a9c8b37540b84e4387ea144c20d4e418a3e053c0dc4ded889238b239dc1ef1bd91ca63c6873a8dc31ca43704e3f8dbe1b4c0b84e3d8cb61a125afc0b316bd14ce29081d90a65377629383bd1bb938ee10a8c1c9c73030400d446b88b611aa71bc0b3035d38d6093850d0c5636a2296c5210a5938ce28681291b5138c603481069c5f2fbc5bf81a7198138b61dd83de9c571d0c3614e2989a61a02713c6850b2212a26cfc12d1b3d389632b86809c4704b40d64dc385f2370c17d4e218dce1c541834e1f8ae2156a70ec14f02e933e628f837119f10e0e29283829c37116c091846c9b8701041064d698a3e) (ReplayFast.packedGroup 6 0x334a80bc66d15dd405611e8b2aa0270be423a82f6a023029412f500f80c2016c21d500d805233c229bc5370a76179a805c0710e6a1ae25fbd00b17ee0b6c632500b858a0b0c5ea5009877611242165007899a07840c750058c3e0ada7e2c03302123f12801c2d5057e314a800c05302fe3fc27ffc603078610e27fec51507ea17bc1d5841a9ff70f8c2ba803907693a0e2b88e8299070474051801a98df2ddc62b82731985313601c857507c60eca59dc10f08392c9613c8fd2918b2c9418b831911892c96472831d13692c7e5928c6f189a08cc58f4b25967608b411c8b2496772cec1178c829fbb001c00980c496433f7411e823116413f767ee8b189ff3318c1378b849fef33047facc5d04c632627f9ccc116fe09bc62e4ff1806a023a7f7c0030022050a7f6c001001a050a7f5c23118ad3fa600a800901993f9e0c180889fcb15f41064ec9895a3b227f1c6c70ecd072e0ea81ca8d1712b434541078166041a7f0c58104153f3e2e7857d1f9e08427efccf71d39346e2958d1b035d3f7611b8c4a983f0c5c10a8c1e9fb73234656826718a53f6600881489faf33dc69480c497fb3f5c5fe8c6905b22f4a5fec2d705aa2ff27ebccd917ee0b846324fd59faa2dca6c5c4b11b153f561328c529fa715f41054fd1807605227e7c007001237fa76ec50f016e06c20d9c5971db906a60d484d903653f3621784d789ae14aa7e5c69f0d4219843444fc98b8236aa26dc4db09153f1e01f8fc58136031a7e1c04108fd3f06020804508f13efe1d38e6c9f7b1ba43a386e70a3e03541dd848b09b610b275fcebf0dc93eee37280b30a1e3afa7dcc4bf02e93ede30f8fb58af2190a7d9c51508fd3ec60cf81e486a713b427783529f5f166c1144fad87fa006a6c6c4c31b193e8626183ee9c8f097c2ed85d50c2134a601d803f08f110ae2fc83bb07e610ac34c41639f42058a0e6c5710499058e7238fa1039e07340b18d289f5701fc03b801a9edf00f47b74bbd86da2ef26f2cde51bf1363e22a8d8e9f5318143094da38d1a368a7d3c7590ded36c60eb8db09f4b170430946bf86ee067c1a8404f82a21944282845b097214640948ebd03323e3c36786d10da60db469e87570dba16ac3b081b7035611ac7918427009e025401580f90796101406d83a10e5a1afa071c3c501c610ea7d1c5730c2939b60428e6c9f43066c0af81ca9f3f0dac1c74f9d858e0c12783cf07074139ce0cd8e729f37057c67e4f99895a14243728d3d0dba16ac3ae81ab08d610142954f9784e62fc27cac6b70edd3e4e0cd85029f2300cc0634e7b82c639ea7c7c12909660664049491982a2053c48c4f8d9d6e14bc24984950dc53ade27784ed06fe3adc7c5c37f0d393e262898e049f0f06647204f85897e019c7434f838dd61c5a79dcf3b037d024e0a980931cc53ae61dd8eb89f032e141328c9c8d771bc435d4f7f8ca2193c5334f7d9efa3dfc648826f16e13dfe131826516ed3df662b8b6304d231427bdc26304ce330a7bcccc7170a09a464e4f7780823dd62c08210920b12dc4824f73829e024c7204d8f80ce363a75cc0671d71241625884bf12093dc6282846c952312b425984af11e1241e48384b915213dbe2be828504213db652e899d06e22a5a7b5ca9f06e226927b4c39f08d53d9e315887a9ecb193c3288a629ec7227c35188989ec3000c12f4f5f84fe05ea7aec62b12110c3e1878a0c9eb716f46dd867f094618ec1f78f4d9e620f9a7a2c1271e690c3e18788d28e370dd41b182ab1c0d0c3e38d81db03c624b41878977029e066425981290a1a21ac7a68e410dca1b9c36e86d3035605cc05980671e893d361b989e093bb0dc41b989dc861f3d341878a129e9b3d347a78a109e9b25dc4f6814f1d7a1b3c69e886b1e2e2782345c68b1e453cae194814b80ca05c20a2c14b000a0512793c45301661df2467c32112e11c6e4968f2711a6233c5078f5b13da3cac50781290a1a196c6dd89f70e3621ac0eb89771ebe06640a78f4d06d6189c0dc867f0dce16fc7ae471b80ce1c1422a871a9ebf04a428689770332053c7a6838b0c4e0d6433f81ad0b7e1b7c7aec9a90da601ac0b94f5b941e14743298f2b02a204a42868f5b02e637e40318319063a27944d485bf0cfe094431382f11e9a0e2c1bb89769eb7116c36786d10da61d5c2d58761077211ac295839d079627dc7acc4cf0b7a0f9a7abc3751ea53d561bb838a9e4f234c793838314253c9e4968129119e143422d8f4f141e284450989ed0a32194475e852502a21b3c36886d31a7a1d5c2d5876108d614ac1e589f71eaa25dc0eb8f2710d53d560cc8d6913c13d4e1b1838a9ea3164c1144f4f9b4a284a7a6c1990252143423687890e9a0d6469e8e599cb20e2a7a5c2b5055619227a4c00301153d1e2658df09b6f053c0cc84b302521434735846d0e9a1d5469e86e11b6e06da205c4af081536860dc8da108d93d164fe8e5d13ed340e6818efe9e8700f40624f4186ea0e2a79fc5db04bd3cf61ac838a9e773a842184f3989d614b279bc5c10c291c6e3af871b0ec13cd618c81749e671c4c3674f318072358a796cf2d141d3cbe2c086409e5b284c795c6a314213ca606c81b69e4f114c22689fd140e0fd40c64f2586d60e2a78ac3731e293c8e282852a9e43181421c4f1f8a0a1c1278ecd3d0eba1c1278dc58d0d11))) (q (q (ReplayFast.packedGroup 6 0x574254468b8d1606e24bcc12d033236824b8c4cf1e1121b6186821d043e35cc433cd2b06a10ff61b381ff05f1037e06f83fd0875217e28884788b7716cc2dd478989661e22424c58d0bae156a41dc83b13be034c432483b81b2035442f46f7814a3cfa184c527061203d41c9852103ca007c24e897113c626a2184c01f12e20c244bc83928613007c24e897113521484184886703ba334a184c01f12e212842478309032607744354309803e12744b889a90a4614942938063010e02044f7886310da219442483bb096a0e4c0c1883b05ee14240cc852b0eba1d8469e872919f20f7c430859f04960c2437b885f01b206ea4f7c5230a4227bc4f88a03089627ca4f8c44d08aa27c24f7c5230a42219c432844910c5278e2928a13093e148450786a31dc628424bcc49f091e0c3c752897893bb2b9c567826315b925e629285211e590ede01f857b076d25c655a8ae7159e098c1388add15de2bca4b7c001000603ca3fbc7f70ff2156a37bc01f0a4a149c4b8896f13c61bdc4ee4971803e25e437b897092f3007c292837306da1bdc4f749718a4a149c4bc896f06de25c2669c4a1091e3b5257ac0d713350d761ae89da95df027c7af4aed8c4a156a56fc54904bd2b6600380cc95ab00f47f24acb8aee2ace01e820c95532b2c554826715652b2e132827315bd2b165538acb04da2b5255dc5930445095630c8254956b2ab4567826f15cd2a962bb8247154700dc106471d848a1c7237ac6b70de9273e35189608f032b8c567823915451dde41686a310491d6618e8f8e8e4b2b3c551823d15dd1c8e5718acf045a2b6238ec59300aa089a00fc367003d1be64af89610d46256a35ecf6311391abe2cb82228bcb28e4519855d8d4628da05cca6514c21a8c533402d86e2287a00fcae70eb200b413082b9157612745528af5003e2bbc37c8add204609e457985e50aba1dd43bb87810e460d840d38abf05d20bd45708af9202e1aba00fcaa515ea00b424e87591576273c11582610572164c112805515461be48118095003e03dc38e836101721af4392471d954a2bd4571802d093a148c24f8525091e069c55f82f515f21a043378a9f146e17e454646f98e3a1be2552c9cf005a08ac5528597205a088a4e7c759005a2aec5718ad9046a2bbc4e7829d05262bd44e58adc939f2b8c0168ad9046a2bbc1198aa30a4614844e78af5139618241c9828d15da28ac519810f089a21d24e7c759157600b424e826105721c7437c9023139e2afc0d38938939f2b64571849f09420ba457083130606287a3acc02d0a46149c06880ef139e2b6457182330eb12ac602d822093a30ac431249cf8456148c2938abb01de35742c98aef15c608fc3accaa3021a2b1237bc4f509e63722379c5930ad912765678ae3045a08e41158cd315b21274551458580aa089229cc0550441127602a806d8b260892016c585005a1274036849f091e248c0d38539157d16161b38ae68a730bd43408521205e0d764ec86a313a901b65358367005a02bc13085230a4e0a1c2c280ef014a03cc29c8343008e03d415c8acf15ce2a8c014901f0de61bd439186b706ba01b403881a702d62afc7f682f915da11d41e98aea8b0b0d9c01680af050e0a3c2ea849d04c20ae42918525157602544e88af51396181c56785850052407c37a86f70d7a1d645768aef01f2158c2d280bb0886273a4e8cabb13a226bc29185f9139d274629185250a4e25b44e880d9136112761b3802d015e098415c81ff051e0a1c24e8ab1156a2aea698c04900e12ad6567901f0dea1adc3778d59005202bc290852715ea07ec56c8aa1154603dc024806d02d62b1408881e495634074052853904912a861228612937f2a844b6836d137d2a861b9836f12c929ae1b3838a893b182424e46af8c3218b22b6c225001e156a2b4c04b156100b61b3802c8437012c10d45398a46149c02880f28503114c223845114d507ee026829d156100b6550828104c20ae42918527155a2b9c0fd828915ba00b437786f71ab21c0c3ac853915ea1be455d809b01e6016c0238ad9052a2ac229cc5230a4a149c30485cf1a76181c5778ad90b0a158c2d28aed0a720f6455d8aa3021203ba0fdcaad1542098413f82b915e615a40fd86f30e460d7c573449d954a092a016c1e7093a127c250848f03fa07e42b68d31005a2be420b86af157d2ac62c58218955f043c1284aa58a4614944e64aa185022b3a4e6c5db2051272e29185250bb6163430349ad821e0922140c28104ee2b140ff8523093a14942908527091e272c4eb89cd12d2096c4d685f901b22ad4552860701de16340868ab115420fbc55783d91385272e140827704f207fc12d852309e21494273903313a22abc2108445139540ce0f786a30fca40cc4ec502b833214240d54281955a0a0456281ff0a46149c81c903b206e043c4b5902b10b940ee27a84f306a940de55184a1091e40da81ccac50a46149c55d810b01dd40de1748ae303222afc0b788c6a06b1d74791502d89ea13cc8165033893e123c818c6850d0216b46e7502f8a4a276a791c4ad1e4540b61558354a05703544e750298b2e181a813c5a5204b1d64380502395ba09dc55650218b2e357280fc02903f140762918527014a016c0794cd399a62b8a80dc4d30d09406616882d518e9334e577823b159d332e6658c9d052e) (ReplayFast.packedGroup 6 0xe56012839489af12d422a80d509ad445e1fb85e0a22b0bac889c61f0c9139362488e4c945303540698a28a06b113473a90349daf1a3476b44d78776135a888c5b50d0539d62268e74a21f1124544510d82563b22885c5ef0c291e4e22680d5096a1c141dd875d09ae1d0c3c951098b021922883c28d20c20a1a4e0c6590d09216642c8067138144162bb910380820842880c5790c9143fe2df8250a1fb118c23082b687870f0c21d50fb863a1dea51fc065147d43e62628dda9acb01ac6b24a3f863a05e250aca3f06e6285287bc00f002a0e64074843aa1eb16d433f4e758e8634f406a81bd0376121c73a503f896e40fa879c5b70b5e156a84dc1ff010e426a06fc0df003543c62248a06a1df060c1274f2f9e5e0bda820c1f5208143b61238614a07f141481f44698a0a11a2875c5f70c2543a62e083e6a127117429183f51ffe424a705c5231c150eb61d68478a1cf036444a50e58d46245a871c72d0ed53b1606a8ec5090e10c2870c3f51de1437e033810489af1ba469e87470eba135c21650dd8a463ffc6fa50939ffa424a684c3f51ffe148c1de8e991bea17bc1d48d089beb156c6958df489b3136429546638cc60df435050db80ce04027e6c6e91a7a1d1c3ae8fcc831b0fd40c64df38936056c6f950d986da066473150d786b21492767c4931d9d4356094846c9c6b053c1938e349f1f0dc47c750d399ee0332868cdd908fe130c6a750cf9b8e1a72866c11f00820522865c2731869432612782490b720842393c58307691c063938700a18f010410441a1826606826f3c2a31bcd43160cc81271ee5430e0fa81f306991cf639e8762a18317cc14750bf8a460fd47fe8fff1a56140c0718d729c23054c1b68e10a17b15ec2bc8dd69c43054c1b68d69042a388285dc03b028542e66e98e1ca113170484450b78102045a85ac3cb0ead42ce5ba826d191d42c61d6841c9a0b053c68281b6a15f0e9c20e4d9f810a17046cf8e6ca15b053c0a988eca157255c4a6839f12a540b644b8889073e22420d0c1a120593b7e76f841ca153143c05b81aea14f28ac06a88748ea70e7c3a98e5aa14b34a406350a39a6e181427584ed08724286251869a9cb7110c72d509f8186045a84ecd730a050eae32284fd09da3bdc1d5857908353b1e06a83f31d8e06ba3a9c7530962142c234509b8b82094284cc12100353f260438fc8a12b425452750978af60eba84ac62b15250ffe2ef83fea12734ac281509180c642426c0c4c11b01424626483bd07d10f061cc83c09e9b13046948dea9b570ef42648f4d1b55423e2bd857107cd34de3028d370a594236331869aa11717043074093829e024c73182c51bcd422604283ee8ea71d1c3a950878c0a10f2842c5470ab2190a841c06b02f1420601e90529df714fc77d42db99ca0b6c6384bf797ee31ac66a82c917fd41fe2a285570c8541f62cb824e8ccf15342ab8667205d352e1248d4b04a1298e04d88c0946b298c1b68a34918301440744835918201a441a507b808a3b4283cc327064228f283bc041041d41d60209054a0e707fc17e5071813603a2837cd4f1b4141b6110822300be166a6f5c4c11b0237ac42f506b844a017c188506983de07cc143506799620b14652506582a60c12831c1ff051d41862be820ea0bf124c24a8310a0bb15042a88642a0b701440444e6f86fa39ba4d9c5410aa21902471c9b311c60c94461448f891e140a82cc61f2085415e2bc857b08fd29c625884bb14e13ea612c8fa8a0ab15f410850538b02083a4d9c327065226ca828c5790c813a363028e8c9f53087400d4dd18b3e3742746c18d1f5213f41fd85b71d19413e1bc8d0e9d873b0c128504d9eba239a825c37d0715108e24984229d873b0c045504986f20e32823c0d3020541161bc838aa0871604321504183de0bda81fc62b08d940f6000800301d136ae2648daaa0770fcc06a81b71d4210b281cc5b10b721a2281bcc5f1ef6326a819c1ff049140be1cc845f0951367e6cf8250a05b0abc090502998c633441338c9ca0472e142338b468243055c0904eeb89263baa80fc1f503e20c4a80eccbd198e119c5f44d63997a32fc2018cc28f970fbc1f485751ac51f263e487cb003540660ae8ed4a02f1f643ed801aa02b198c32e82b68a5f14bc2488495087613fc0e44f698a163da22b6c1f10ad91bce0f886f29c6f143c71b4f4582a23d1221ac4eb08690f6e25783da9eb312fc7ac4fe7806a3f9a78bc23b20293b262828ec89ddf0b6480c4907920a241a743c1531e2d389625f8e868a4b142477741cb82b2072a0fec4cb1c490636292818c83cf079c0fe4ecb895a14147654fe582b23f9242fc4c110bd3e360ed8f8c9eef0bd47bb500782ba401a7d6c43f087a0f147d6486d85560814101886ca01307846a04fe583aa33f26e3c6610cba1a246e3869e9ec7140c21ac0a708693d7e17e82f70c3e19027acc651064219da752c3f3201137263ff862b1041368626085111bad33e61b4839299a70e5c2ab8545098e11e46eb813d0c8505fe0bf84a896432ff460482bd17b92c7e5908b1e95e716fc1274a0381a62d0a4f9c3490a0525e61338cb883631b840d843ed89a20e5c1cc85c107d9205e28689789017205c222844f1015205e40b8449101127c61cd83991e4127be1cb83991eb1278e262847893bf134c22f83990cb6)) (q (ReplayFast.packedGroup 6 0x17d2013d17b22ee09846108b5704d209946158c150afa1c345e180270bea173c61b8561187204c46a78d45008a3b441e485c1045641542328c3305720b942af8587184e30a42d286190ce21dac3b8862e826309841348c2b04ca30542be870d1786009c2fa85611872173c61b85c70a9230bc2338595112e02c405a83a50e621b2c0988a4505b230a2098c2b905ca04c408c8c268b2b30e4617856b04ca30541348c2b04c215f43868bc308ce009c04b847d092a130c262859520aa0b946138c290d4e0e9405a80b70cde210a2cac56b0afa1c345e18467006e2c542ca82e50406309c61485c50d4e30cc1eb8d268b2b00dc58a856b0afa1c345e18fd3045633f48bf82570e0e16546a385691a4e30741eb8243186545fe0018001053203a45cf45618aa20bc47f0917920ba19241158045006e19a42df8465185e2c54619856107ae0e8c871d0e30b5145f62a885f488df1c3417891790c9244bc2378fc0a2f70984065517784c245dc0658b56a2f30bc47ba5177986a09b461051759a8a11f2778c4c91e723bc2824c1e120913c26267865b1e1145b68b68f689f8701147e1459188ba131425483150d0a16442df8d5ca2e739ec25441bf82a6194c1b881bea2e30eec2258430a2df04a4235516d8e9a1d0c72d516b8cae3a8a86ac50d21a938fe0938e3f035143e631e90f8a2d300cc04591678016031a0d5c50d025206aa8b2c5c307dd458e26581db0a6945862fc8698a2bf195c75541df83be45428aec0d3223f0dcc0dd4ec7833202cc2238ec6a0930d8c82440ff81a203fa72cc1991cb10fbe26783ee98eb160463a4d5983ea07c41864d4d8ac2447a29dcd590e0634fc29d81e88a3f353410c44db8a2a0e9c20d44338dd21d1c373851f0776036426d8432a2b7196c2698e3d0d0215cc889438986ea0e228acc0f702e53ef635c89868e6b07d40f98356837f3ef40df46b9934a18ac4ce406f8e6a1ae4037515782b6015a7b3cf6718293dee1368c509ecf30841328b569be722747b388969b6b055c6f94c658cb63b8a1c0c3811b692ffe62b8f7b19211de6259814f033204b43c58f7305a6205a16dcbff0ef20b6a16ec2dd18c9455616382c299ab335416082d718cd335663582cb19a9415e2ff8ef09c471434711486789a63c223a4c0210abe0f5c23383a321c6169a3a2c65b06210e361ba8db302ba395432d82ab1e260d8c6f8838d0d0a18ec7d8859310cd1bb63b2874b006a052226ec65b06ea057418884d31be238f42b98f4a839f14fc2c986490d05063e18b8e1082b30dfc0ea81590396063c0e7442b8a3e0eec06c84dd0855137e28f87450e92122c37684de9bd73a042ad4db38cb636ca6b7c061044905d60a8832102e934862f7855a988b14446908dea987b15c433f4bc99ade07a2350c6570d4123be82b847f1bb2105c2618eba910b21645e48c4505b230f242cc859178e0b4c5e7485985a20b7c6204835906a21640358065110920d641a88ee876b15d41da515388060f4c1d05151899a14d23c1c4671a4e1e0c317514f8be6107a8a6c3e31bf5452e61b8b9f053a30728a4c00b00060232872c27915491c2687289128deb002c00180888d83009437a807081b7036c36087088dc70c0c3714fc79f8e3f141f4514781b206f60a981bc9bf715d42e243c1897a37ea03dc4d10782006c03d83e8a28b141c2298e608337066c0e446ad83c214c2318c11908ce186409786ad0c61032600a80090191450e1768cf2a28315cc33c8642a27f0fec220513d801a004407641b183621d5289dc1dd072144e60ee9134a26f07bc0f882488deb1bd40f3506d8a1e2a0a392d06d0446164c392513586ca0e4a081cfe3020544a6128824b20ef01541144c83870a067c7518d0f094e1bdc0e846e39ab21b6410d853d03d9063e37184930326063c028803519053d8e01b8f198aee083a672ced901021c341244cdb88c611740a44cd98d46294a63ac2f520ed31be70b812d0eaa1b840d44c6998de44a2243cf631e310f7e242848707bd21b62288b3288f7131c23d421d86ea21b4155834d061a0bdc17c821f043a04fc31f863704ba156a436c37510d90b0e1618c6919b60b3c66c42c3858631d415e8ce485870aec1618c70a2670dec1c642a1842a0a82898c439087a0f14074512f8c92278c321512d812a02ea895cbd5059a31c2637d12b170209bc637512b84e209cc5bb512998be2d8c13a8c6e8f17049c3c54e1587e6111c06b842f1c563852893c11d0281449622e84610c91437e22a90de8f37114c76d8e868a5f194418f8e1089c7039429781d909d613bc21d84a50391137e26f81be89bb139426e80f1037d12260de81bb090e122427184e508661e6c34c5123889a39d424091218eba136288fc3d70741447613c905497ff2ffc60482dd17a9446e096835b1699177e2ef825ea23304a47b9501983ba4062797cf2f05f541ae186854b0cbe41aa80fc1290f153f360ae865b203d13660de81bb090a1362762c7431a7a3b12240c6e91f9a1d1c24084309a3b18e42628d1c8a5f0764297443589fe10d27b8c4ad1ee111a625684689da7197c7694a71896e29c27b4c4af1ed121b60f7886c9faf11747eb404f8642013a7adc4cf1eb53ef62258fbc8857110c2154ead88963ab270cc4b31c3136a62598da89e0712bc7814e6b896639aa206c4430819) (ReplayFast.packedGroup 6 0x113c22489fd140e0fd406f80e313c23ffc179822513ca307c1ba89ec8cfb0e4c3f487eb09a638a433f8df10cfa128c32a8eeb1d9e16d42ad870d0e3a3a648788bc2962b27dc4d484d308aa01a460e867f0cfa2c5260ec7e90fd63074330901a983b26a44fb806908aa16b458acb1518392f0e65a8bc318b530764d48b33196a316c2c28bc3845a31fa58acaa51665284e3f487eb02b23cb43cdcdbb0b7a196432a85050cfd1b5e3f487eb02b23cb41738ee31d6a16fc330c6590caa141630a8f0f0c25037e0ee8dc5031612940ab815b00fa037a173c159141e234c79686d71426279417389ed0a0a25dc3308b5c8e830ddc522466182a20c3c0eb863d125a21ac33f8eb50a1216f44d489f7063a363a282c2e713da194c0a887e906e20d8c1c9830f0c7a19fc75a892d0b6a26a477f8dc3063a379a173c65b1b7a364c4fb8a0d061e1414173866112ee1e6c58a466180c601ac4d48eb50b7e1d041c942e78cb6364c187837b02ca44cc1738660962b053c73586271e2637c23bdcdd302e51b5e0ac8a1302b2283c4698f2d178626a458a85bd13ee01ac19186d7125a142409381710da21b4c1ba86dd0ec21c144358a450716435c4bb46d7941e278446989a9064627b40a8877b0e2e1b5c359892c962b234c5e18b1513512d860a890fa962b19fc19182b9125a049c58a84c50d0a196c5b089ec962b0c3c58a4bc391a63ad42df892d16c227b432d8685098a0c3c5cfc37507212d863f487eb0c4e054418c8e33141a131431986390d0a196430a8f0d0c251c4638886d08cc3196c1bd8d910cc12d761b1839296ab0dec1c54b15828a2f1a522c1d70721254601a8ea8906707741c9418d828a30020acca0f02b206323cdc129125905662328159061e1e6c6fb89768f371e6c4358383106627b23cdc46502b20c3c46985050f360e4c1b5837f06b225dc80f892c82b30e0c4f687e90fd605644bb883310d6228e1bc913a906703d482785f70c0a278441d8a0706da448a3cdc39122760c3a330c30f072106361c18a0f125a28343f487eb13da1e6c4bb837f02b220cc4698d951422368c24986611b8e18fc451858703ae21ac0c689a9040a44a2451c5750b72375c4d48eb7031a075c435483393ca27b449685090fd21fac1bf815911a612e435986d30ec21a347558de91906067c32e81d706ae21ac67988328f371e6c421c379072120ce382852b13ee114c6c689fc8f3728344f6879b098e1fa43f58e030f3624b45078a11096e0774435904f0c0a2784503844d0f051e6e507892d0a12234c82289e106b20d8c1b6878b13c91e16283879a8f0714240cc8edb1ad11dc66e98df88edf00946a6476b83ba3b522dbc5b722151da623c87498c7a0502399c4c50d091cc603383bb01ae112c0828e2b08611cb61b691468e4f06dc3ae8485890a14aa350c6570d423c6c34e470f98fa2ec41498c90881b0e7c20646e39d8237f4364c511061d1ade0cc84b322311ace25c8f448d4f054451f46318a2a424a316c15121f63e0c78a46199c223e0c74345a7a10e10fc27e90a0831b14240a884b9147e1b4c3b0914513fa395c382844d13ee063450345a5825640fa2d0c0651c8914f6286901e8747143c76342e583323dca12ac5070a5507b62fc8e14838b01241eb80711f2a16a2097c335066e35ea051c1c50146046689880ee803b1cc400e8c1481b715d475d407381320a6421480db04ad007600e8c2f0e6609842c180451a8a1c34108917904560ae41728c2918722f0c6138119186207b4619824704862c5460e816f00421b8c02586b30d9201cc09783c908ca1c9a0f6c1190c321594115867104aa2c541208c1d0b120c0c2d181ed0e1e1daa12ac67107b216a43b486d904a90076398801d182901be02480250ace0f4c8a980fb00dd007600e8c3307461ccc610826d16ae09842bb870d004a159c01e8f1122f20ae41728c29178630e4613816f0c610e8e00e83a3162a09845528c3287471cc460a430b898e375a00ec01d07a230c200ec733184209b43988261003a30545ab803d1abe45e415c82ef18722f0c61486710b4100763998c210e620c2c00e80250456159c1368261182a2c548bc82410ee230e460e8c290ce216243538d3e86171ccc610826d0e6209841d1853d0b1230545ab8c1d007a09048bc8c29162a30e431682b905b20b047888bc3184e150c08f8cf3061605240a084c703250e8e11587330ace3084136873104c2169460a8b570ee200f458a9179185230e433887490b4e2f0c3b582ef0745169611587830ace308469f85a50ed61dbc39686b7074210041158731182a3074013824101ea34c458a45a5845616923c1c567204d1dc61308c1516ae2e7c01b87708b4b159c2d24733984209ac61545a1805e159c41987830e6614f43b785a08c5b19c42b3823f0c5a1e142d44833805e349a371c1190dc50e8e39683a2905f14547e143a3804a0f5c1d18d4d08ca10040a480111b0d1dc60848ef48e63099c61047078016031212ac11904a916562ca8b5d16aa09ac5b0451f8b12147a01cc0391e091b2e20280fd11051a9e81285a68c5f18bc05a80b7105d18be41980b11145171e82e85f4874b0e9405880b512a116562ca8c2504d2310a2cac27504da308a2c3c587188219cc62445878cde19b461f4561816e22421d2c88f016e210a098c2610afa)))) (q (q (ReplayFast.packedGroup 6 0x137e25c84df0252208226fc151147e137c40687df21aa1ce62df87388fab27bc41447c38fba14a440e8a0d0ed227bc25c844d0a561d7469e80090032050c29481e5001e022c3e1814f14121e4c0cc87c68f871f543e187d700ce04a45874bbf86d63bf25a0c0d9223d281e28a89e28fbb30c440e8553002a153400780f31b4a181c5038b410ff61f7406c8bb2940f005400780f3103a154c2ab854d0a8a1f6c3fb80d90bf2281c5df4c31903a154c2a681d71b5e457c3038377100a155c2a285530a9a310c5a08c3098871fdc1b785f9188d30fe1b1838e9877053c0cc8f2898730ddc7a947278a12066422680d509023b143934c3783c63502585c1e31f111eee3d487bb0012003c045880f00ce2c2a619c3970736145420e4bcd82522f323dbcbb70f6d30be061914e984b14546694c238be6136a42fc85f1eee368260fc397073213248744c1d872e00241cd80150a26342c72e84c11dbe106c2f980c497fb08a45794bb780ce01943ef4b958f7e019c4084b41889227bc40a49fb93f62ff416082cb22552c863ae8254962b16f404649e193c2316216ec2c3162a0b7466a4b1585860b4c66a4a139db63bf2508c2d51875283e0048019002a003c80b476b89a63b8c253876a941b209428487d0915703544554a0b83c639da3d3c1e30f4d281e40e844913de20423b4c3970012006426285150ed2375a12ac44504a928162658d0a8e930e5c004801910be1d246d04a018332375470e49f98cb627e24ffc63d081527f6263847886fb07840048019200e0df40a4440b898e102a4fdcbfd16420afc1648c7093f31484265902e93ef091c7b149f583ae36ba4f5c1991f323bfa4f4c1991f763bf24f3c4f909e612a24f2c4b51bd927865bc8265192525de2ea90108207040c29549739fc6437a496c36901bd24ae0fb8c54925342e40d44927971e19cc5cc47878be21e1a492c04105de0822469c581222923461c58393021a233e0e188c0919b04f46c648cb82a23cd2435cb6d16ea08b45b148698632049c5e3455d8aba28e2432c5f30c21218e1248f5104a120ee2df86148e6f08b465b46c98cb60f72298c4ff083510c636983c0885b197c15a8310881704f423e43f3827a43e21eec4cb1dc10df61b1838881bf24ac06f837d07ba05ac46643dd86fa037c0f088d286fb21a41ee840b01be24b41be8a070a2635041f9886b09c60e441c9836b06b225dc29e8a0c87e703d406583f28817219406f43f388a22d7a1eece0501bd0f6e03384bb029e3acc33989e686fb0eec36484bb06fa037c298886907b6112c03383dd0e6e34f43a18eaf08163e244f080d7086210b42fc83f313fd102e43180de87b721a406f892d10d6078c6a0883b141a110c28783f3077604a48b683db081617dc6e8486991a2234a298c0df1cce14c2431c1db12ed14c64318531073e2832298c0df03c2037c29888658a2627f2431ca0d073e0c3c41dc0df1f1227f23a7c50d097a1d3c8b746e396163a145ca41d983b239da364c6c9142106fe06a81be87df132c6fe85bd1b76144433f84a307dd1b2606f86c903c239da364c0df1cce0c3c73b46758cb63b8226fc4bd1bdd0df606f84df06fa181436481e1119d137e41d80df09be078c0f086e310c5137e06f8ec113ed0df606f8f8d12ee037c43088651076037c1be81e310d50df641d886b01be3e246a0886909760f2433a8e5f0a6a0e44276849306d60df44f0869b01b217dc46988cb124a249c32884de919706641dd814f0d6e3cec22189f890cb20ec06f8f8d10ca078c29a83911a820e4c49484cd06d60d644f2483b90d219d406f8f8d01ea2344364892b097627840778973107627a446580671a0a066449449e981ea234436480df1f1a19d449589e101de27a44b9c9730896035c5db49e991a224ac33a88d313cf035422583bb029e3a3c1e0492b81be234437189f691a3218406f486981be21843498f4f125621a406f8f8d12ea19d437188d113ea053c1e086cf1a7a1d0c7568a050d931814364492b81be3e343498f4f12ea19d40f18f891d8214d46a089fb13ea24ac2668a0b11a2053c70c46758cea413a364c0df1a6e1b24467cd3709da14d4249869a89bf03640a989f70776137c72d48cd9cce0c3a455c0b3168119d606f867510c307848a8467581be3e344f586931e9e19d4232830f07220e4c1b5837d06b22804455467581be19d473388cc8ceb037c3498f4f0cea399c505467581be1b8c7c686050d263d3c33986750642218473784ed119d218645589e713d221840a7806708963aca4f5c0df1f1a1a4c7a781e31a820e441c9836b06fa0d6429a84cd1156280450588cd064227aa500c8d30a7a24ac1908924919f037c733830f1c0922ae4ba88cf115527b60f881ef0495279646589730a7a28023f5c50d1c1d1fa65d8857f838603ba1f7c3e707de15fc798474b8946195474d46d783321e220dcc1990a4a365c0dc446388c63e4a33ec1990166194c77f815306e21b9437386dd0e2a40ac71b82c505a20c1226bc6551c5106560ca835681bf037c50742e78c3e450a0acc15d0b0a064a06fc15905ce3cb436b8a1301bd0bce06a84d71cea448206fc4d30e3a27dc4d48b1510d6077406f83930cfa0bcc1788bc28e3b19642d6868485e7077411185850e950bc61788fe081bf26a44fb81dd0cfa0e441c987e90fd6) (q (ReplayFast.packedGroup 6 0x15d42b98dd6941b049c17286b9181128263938605151127e66ac880292e725cc4d849f3800a02324f8c1e5072126c628487049353078c1c94963898a051249ec5730d0924861498299191522ae14388839efa037a0e6c57d0399215e1448bff01bd08de5968237198120761fa8e9f1ca5206e2698df0901f26c41b8896288bf07cc230845f0baa387a406c24b046226a2405c2410b09123e0ff80de85170a2c06f448d8076336a22bc48d091d0d3e1d0834f08ad20261e9840510ae17044414807900e20245b8826b16ed202613a826d1921201e5c08c9b04d2330a400d0b319711fee6a78c751bad1fde2bc91248d97003c00a80e88ad307ac19889fa895f12bc70042dd87a61b2a16dc0a501d107ae16d81eb1dde2f5c16b8c0a85870b7466a82c285bb455416e41eb85b63bbc16782d317b9025e2e68295012e15a46a981ea8feb0d2c4f947f38cbe35d23f8d02316f51fbe5ba8c5504ca323a3f6c19f1e151de685380d321cd146e2868778806300c428d4175897e05d23d1c4bd0f451f9e259916e8fc3130462247df8ace454a06ac0d522451f760848a628fab12cc86a47cd87f6415a3e4c61b22811ede284906c89ef0e6c3db443589ee10d23e3c28515a90ffe05583fe8bbf02ac2ef47c58a2a34723ddc9f1009d024e18c80928f73030c86047b7a1ee013a3d7c515215d1ea62888f4c85df0bbc02081408f4b365c71b479f8cb2164c80d47338a7e152c32c85b30e6619223a3c5091425136636186c51a7a1d8c26c473780663bd2343c68f1da519062b2866f0d0d15b6634828f01bd146e2b78f0703cd122e01f83b7082e3e8478243ad8a2a0eb2240c4811a0e31ec240c481165608dc65b4481846a08cc59a4231890208c462a823518b912066258c7b04763202118c2310e6d111e2ea80ce87fb2d2c5a982c116910fb66258c61053a2e921f4c2c914210df6490821512790bce15e8c14829b134c0ea8ecc81e7052400d815b08b103ae1b185530aae00542a6854506ea395438d82ab19a60d34320856d05560ff412f404f81d605343bb904f0bee0de41c1854d009e0fa43e88199036a207400a800f05e6200407982290fea03641b68d6917422eac37481dd042a1d1c3d487e122e20fb2179c0eb029a1ddc82785f706f20e0c02787d107d206d440e85530aae00542a68545001e1c9c40287f70f5a03cc06c836d03ba2e82027c14d07d21f440758669009e1ddc6d1849309020d8c8228776809f013c1be82f30f7d0df61c1877685e720843cf8804809f002400c81430cd2155c6e487bf104a0bcc41088050c52013a179c36305e505362ab854501d619a40a68e670c8105360a683971b4220841cb8da10fa2207407583e9088e0df428d845b096220441dd88050ca2054c3ab848b0e9a1b9c70b8eff0ffe412441644479022111c0ec8818888f0e5c6d08401001200640a1839710420e7c22387bf03c62f323d1c44b1d710fb61f6880e8f3f0c8470443e98f3e0fa441244478f7e1eb43e88821103220445ca844707760e7c3a7479f8fb61e7c0ed84950a691e7e3ed81db19f90fa61f487da8f27375c17a847889bf0ba4175847e89030e5c0048019028241fc23e43e981d61a8c4168377033e00540078df71d56075c25380ed03a10bce1558f2e83b3144c72f8c1c829b13241cb80090732003c7608c1f07d2078c0f0808881d7076450780eb05e620a440e8da50fa606640a68a0513de206c3c98815077640ec50587ae829b05340a989f9100d03ae179882909be03ac28885570a8a3d1c38d864881d720a426f84810faa1ee4004800f05e6078404580150a260764075881d0f2615341148af316661e843d1879f01aa2eca3d1cbb700d61e923d0c7b70f41120617984df0012005428987b9018e003c0ec80eb10521a4c40e87bb0bf212043d188ab0f891eee40e87bb1746035406c87a28f77154c2a686068f730bcc50588288f4f078c760479389960e5c0048399001e39dc0f181e10f4e0f9c3c983e88f4f1ee43d3844b10111ee622384430f49137e4148e7f05e5120650287f284ab06640dd401d803a30d20ecc82922c60ddc24482550f9a0ddc7f281d90f52002400a87e7018a02c42408e97094e09543d48829103a36ec407844b0f7512060ec8015001e03b20ecc82903b20bce412825589be1d04507881d10520bcc26f89ef101636944f787c9096a120412a875d0ebe34f43a186dd1d4a03643e387fb0f8a1ee477f913b06ea1fba3e3c14f0f8a1f1c77e87ed0faf0dac7a94481903612043f947c9902a12043f847c7824e435c72c47c3896a396c3a18b2089bf20a440e87ad09be1f0c2fb881d0fae283a3e1c44d0aa6155c2a685450fb63b5c41684810fed137e17988191fca1efc1bb881d0f5a11342838e610ec21b4c26f88051ea61ffc35987d08f27170c04444df802a003c3e3448986ca0e2a240c0d90bf20dcc240848885e720a43ee87ad103a20a429484df1b4a1f0c50687c9089a153400789ef102a0bcc3c9836b029a054c403865b062a3b8c11247c98f8620744f787c90faf1c9c3e847c9889a1a5c17988108f873f9450744df8f7e20a43ea87dd001e1f0c00a84df0f8f03b470644df903a1da43e18805097211342948a0d0a561d84369875f0b561d7428d800900320054007815109be1f243e3845b0776457c3ab86530fa5) (ReplayFast.packedGroup 6 0x37de000803310c5035620080d51bee3c045494df79c163e246fb4e0b9bee39740f181db112e28147058a891212267453983db1529382e68584911cba144c1fa8e099a2a40f476f8ef50be600fa6fbc40101aa2a4a6c7c31f1c4134860688e7c807f185420d803f0841345e2f98c2f1ff61852504ca09112d34260f28392990717cc6dc40d581aa255a5e5cf1d22b92ede2f58d2095ab021c8b24441a2b60c420e0c653062e38820c7c441009d03560e0818f01aa297e1c18a0c831f137406acfe5031e283482785f70c0a26744e989bf03ba225c06a8a8893a729741b68a2e831f369454b8fe50a12297440f8821133a194c77f86e71a7a1c543ae818f06c620cc44b87050f3629ca0c7ca4b09a61c7452e8a2f031e274c7718eb50b7e195456a86488383255c48481c114be2edc1c18a96976f36bc70681d70d26283444b865b01a236ec4b98a72969714fc7a5867e94bf0704484890586ea3d4c4824a0d952e1a8c54a490587060dd454b8509133a292c51783731e7a1e2a0e0c1c11501210e05e8e388383210c0e0890506c6411454b4905886e075c1bb819f152e3aac82784a70c0a3a5c89e90150fda2edc274c365190510de0a28529152e3694482864512122a5483c8a5d12ae292c4ce8a2f06da28320e0c8430d462a5452e8957121207045258363145e3d5448484b912ae208440f899d1dfe1e0c373871516c2274c2df8eb51076184c5ca85790c6a17ac267855b14e6180c88741c18a120544410881f06321acc36786d31a7a1d8477f8e57133a149c0eb819f112e363c2268a731512133c2de8d8321c2342468b84371d320ea427481c1149b378c25449598da61aca434cde31b75210e4218b4b108625640a28df710d1256652e83771696255c48481451496049c5e5836f145d242e05881a8908738244218a9690d3242c52f895910d22932704c693133a42b47b68a5d12ae242477e86e70da61acc5ae8a4a8127194c1b880930f15380e058835b035d38060588b768d871d9c36386c2890f1a342434def8b7e2e521edc44b07b5340e6818e24890f067c29383851d56121c6874ded897a3dca3fdcded0ff50ffe1ff87f49bdb353c3c947fb9f821fec82990d08087151c84280429bd300dc8834de7807a3c626eccc5f1f5604526ebc0e307ea35d2652c2cd1949374e511822f1abd374627783549b933fe46634dc7992e316c1318cbe985b30b47ed4a3b83ba3b62470ca3b064223826e1cfd5191936068148d811fb530b64bc82bf1859365615f89789b030b044bc4d758002002c0664d6b821e0e4a6afcb2d04c62c9a6a9cb2d17d205bc6584d4d968e2c0c0b78b7492530d5427f89291ae5071601281c498bf0e6c4944b7b997a2dec1348c9488730e641cd8439009d2ffe06f827197fe09c462f826b18a109c65ff8271206d201e40380de9a6f32c45ba8275197134c61578d6a9a4f0e641cd804f1a3b10e437b85df0875341e30682a9049532d665a80de977f053c3ea874d071634f45df44af8a1612ba682c4bf218931de6588c8f04c63152516c6110b1a1852511cc7d04c631da039c5cd00e524a61cc843b009d235e1ad8a2d1446235c05b892899e3001c00b814320811dc60cc814f0ee206aa56cc01315b13396227874697cb33945f28be699cb419c5f2cbe505a20afc6534be597d20aec5f24cd595ce2ab41348adc99a7004400280cc985b2f846168bd098370b6460d41879ece037a0bfc18719b605fa0d8c12d0a1a06c470b497992f2315265bc03b007a27ea492c209124a01f265acc1521962d5a64dc0e50879324e01b8aa51eea19fa640cbe517ea0b045f34c71968e09b45f84c5da0aa20025c0cfe10e7619fa57ec65b1c260c52571c0331af9099e5c0826704e63dea133cb6304ce2dc2570cc5d18b12a9e57e8aa715c60af45704afd95c62b3c15e827315f9310e0938c42859331c46408be705923292640c2d5057a2f92638cc5520062f42630c011000a031262eccc904ce324a624c0031fb1311e04f8d86985b094c6164c4585c22f9a386c5770e19310e1918bd4987f16047884c35806e0822618c39f089e3b2a616c97905aa309e5f0826717e125e64bc8c8e807f00fc1da4c1f816231ba494c327024e12fc4944c1d8a7e3a42605c36501bd26fe1bc8c2c92cf053c25c87468397019c4b3419d800a0222076c05101de03b40ce81cb0de926ae4b589af06e6276a407c9bf101e26aa03ec1dd00fa062a3d2c7a51dfd2f7634690ce979b07740408ce5049215dc12747638002080c43146c3816238c2242c1530e8d06de36186c51a7a1d8c24281b6976f1a341ab4b8198be326c1328b809757034c57a450384be177c0d18502974b33dc6c344878932121a5d1cba3174a32bc15e8c62974b0b5c1608c52974732ec62a82cb19492e8624c8d251bc52e5675a86610d092d2e1bb8c3e8b7716ec33f40439b42010c6c04b499a3e3da23f6c3850fd92cd62b3802b07412c862b1823d19e12bb60f9834315d9243628a8e0a920f131425441c78a2a394a02cc059038d0a0e2be82830e1918fe31f8dd8920b241c48284ad09662432587c31b11712b5675a85812251298e0008ea68b43049c19185a085e730a41798c26947f17cc06184209427134c38e421f843e0c52508c0031d25283e821906e927b0c9c095862b181115d649e8df08ae7))) (q (q (ReplayFast.packedGroup 6 0x342a74fc9a50d46269a74dc6892119201e733907a851b0a344034e97811a024426991569d27330411d8cb09263043c61548b7880632f2018c40300610096012900b0fbd22b62bd8eba915324c44998443125d072e0e588b100d222a20e5c065039520c64568830911f22cc45b839f1161221e447839f110d15860588560984f309c5e84e9198c242ea747c3f704bd3a360198ec29d1700ec01a81169d0311cc6ab4e7f986a0824020818a952b3f8454a82089ceb12744704e5b8a8645f272ccf5d1225394e15e8b7288b3047c7e8415b817a11640ab815b1085096e09d825a9b33366473e4e398d96297c30a438986ca0e224c0c321130138ce09480929c630c8c18c89ba9c570d946d84e1f8252255a57bc3651e81197e32f82b515ed38763158a9e843f199410f4e1b8b0a044270cc1ff0499385610088de9c232cb465f83d31979183e121860e8f9b1f342ad46778402037a25dc59f0b8219dc25d8a749c1f013c0728c5e8e032cb407b8bb08bf71734025858b052a086610c87010bf537ae223809b1e860922446c0b11119377e06585151fad36d60ff824a842f376c6a74155842e05541834da791d20e7c4754d2987ea181a623c50d0a1e2a0228ec1290a3925465db841a86cf0d9c3c381ff04b20a223f0c9510fc11ea626085111a52031c50887a8966b10e47d64b2182163bd22bac65b0ae920d6346883484f709ec62349d180462c82204c40916691cde34789d0888f042439b427d84fa111a6cec2eb20b11f9e28687e68fbf00943ef413b898e04ea21ac4f10869360e30085fd0c0a013c2ad45918cb616420e7c54b039d234605288d08e9719643a544a1894236d2237c58108dd171e2bc85c6814713fc0514d6f8cd23ef2147c51109820a3c144809f214928a6732885e92fb28a42f0c97d01ae2662157c2af1ce5136e2fc85e084b701ec26d4135889229da06ac5ff04b6035203dc3f91b1a0e9c09a807a831f0e641cd818e9acb34ac0ca855a97572eac50d468389a618f409e83f313fe062c77586829a33131431c9110996f131433a4bff8f6e1e2a5a8c63d16a104ee09d83ac96a3384c5a84bdf9b9e3ad25cdd13d19fd2d7e0fb8b6296a318f45a84683989a1a0a5a8c3f3027a27fc3c78c4d0cfd2d2622e87c50a2a2d166958dea962f17fc89f4ad58cb2378c6958e808243048400d4a97889e3592090c13502412a567328d188a3b143428e41a58be6037a07fc197034a03fc0e84905920a0be2410c4d11f91081e2ad825b104104e609c820705ed2a262f987b9185e183c2de86cc86230ccc19c831094e7378c8184a5f8cb219543c34a5d9df243d41d743dd89961c742df83dd1d6a27b432a85bf0f7e14124abc0b312ad292e2518ad4911b02dc4464a2f815e3a2a50bc36720c5283661780de94131a5c5a849d388a201a4083496f8b7a360a4abcb4903510fbe0348b32832728141f7407582b601d40c9490982e603f40d543df8e520f7a40ec5131039241670d82f691c312a42cd8d6e8a3b36747b440f18ca6147477f815301e1110632d815d0881237e29f85b92251236e2868df91b4e1f9a46bc25f00060832436cbb11bbe3242149cb9b17c20a4c5ef4835870a067c1ab48218512379c14647cb85122ffa145c26705151f0e46f88db0f8623722f0c0d722e1024e049895681ab0fec2f0409381aa024c7f2899c836f411c06981b681ab1f2c04980d5150220d44368da514ba235c44b8821149619f454b48219b4a0664540850f152e28bc5e5882091af20d452e819903ba0e4c1c8835906ca0dac06f8e631b2e42a2436c0930f9620d4506904f13a617dc4df81dd141120d626e8a5e8f97024c4308a928e6b16fc0ff91288b0f0c5c495407d827201f20f6c1dd19f1024e4ab8909012607b421bc37703b60e420f6c587012607b476080d5112e2a0421b8a728b0f07b41c9809303da1cd4505836306ca0ccc3e58645152a037c7b38117154a161a3e5c09303da14d42488e5f09d61f2c21d8735141603541b18365066219140b38cb714951f2e39a837506d6024c0f685350956282c4ce814f1f0e1b9c36987cb02f205cc093839306c6238454a47cb81aa018c08a811712de44d40b34735872207b604980d503c61cd41ba81ed106a13246fe8ef1077a13ac21d903d03661f2c82d85c11b0641ec12548358126078c06a88351502225c059886d112e2a048b488d714e611445a28a2f01a6267246bd03d1d6121b64368a72906b225c0338a7283db1cd41bc81ed152d207e1f383bf0c0d07b604981e3112e03545408a2f03da2a2239ac4890126078c18784f707161cd406a8a810126078c44b80b30a1e0d641b1899d033206bc36d8d3d1cfa034c46b8a168e6b024c26580d503c6032c540889701660fbc73f84ed09de1cd46f7883501222c0a243c00122cd10ae0a7864f06e610aa21bc45100ce2d7c8b48b168127255c049890882970c8c0a5409381aa2a0428b8a9301260ddc2438741112e02cc22991450ec21d9c36986c7086e29743598f53149510de5068e0d1b7a034486d8a7281272a4c25c80d51502143c482881f133a29740cc8e0f086e024c5254e0f9c1e3d4c1b58966903f12e4506899d029e274c40f8746920b2414549435189fa13fc1a84e0f9502113c410cf5b14e5207e40f8821089e11145398e8d1511382e3538f3316c1) (ReplayFast.packedGroup 6 0x159c3ef85cb0e5d01be0178393071600f476685b90b8243247a18deb165a0054387837703ca05ac05d806f076a105423d82a70c6e212425040bb8b72179481c80ba80df330c65f8cbd00de2ec21e4c3c90c29100e25a8ce4879300bc2e080db05490e8681c869a854b358c7088a688063330c62b8b2d197e32f41e98030846b027c72340bb8d36445c6ff408f9dc232fa046c249005d01661eb90e30edd00be30a8059046a00bc30885b50b5a16f4766808d106626bc152803713ee023c1c5800f00a21c3c2ed80ba854b35ac2b6408d80b208d401786110b6a16b42de8ecd01224524269839303aa13dc4d788c1011a27dc53985db0e1d023604884d31d9a15b442b80330bb6272c0468de31d5505b601b905280b3185401782350c2201641528b2d07160dac4198cb10726075c463816d02de27540dc896a80b33b34596885d18560e2c65f8ae515ce16f407e80fb16ee2ec404d805d038615fc02c8e9903ca13dc3774235805e41141ae41e984c2031205dc34b1bc6373c576402f805e31f204aca47024e23f2017c935005e24bc07a8ecd1986315c6588235198215dc55289f704c20e4c086810f18be2ec41468b77145a184465f80950bb6101c2ad80bb1bc63aca05dd14d0b8a32f41e4802b0812352405d402f98fa24cc0178ae515ce24d401b8393196208d466089f70b7a024474b8b51030619e40498ffb203900be4998935005e2ddc7838cc30aee2a941308a2d197e45342e28407197a0f242b385e9081100be49a89331e0e330c56582771922172c1308577006e0e4c5168cbf229a171465e83c90ace100c2f387730eea1c0c6a381e907422ec4017905b03062fa249acb2d046632c2298c4ef0a6124ce63e8c57125f08b4658422f845e315a490cb6f171608cc583420b841608242a08f60920f131426786cc916f13bc77448a99912338411a8cec903b001c06347fb87061aba3f4c685099e02423c8ceaf1b091b661fa900e8d431a8436c46ef8b6a134c52646d987b22cf2354cceb190e08d466f46a187a20f4c59f45a388a2114c4e143af8b120eba11ec23b18ce0afc5eb423b857a0b545fc4239847231cc58e823f18d508e611e823904762cfa11ecce3047a2ce22b1c18511c1147e2c485630b463e9c80642218442088c0058ade87671de44bf43af8ac608f473c89d085371174483429785360a5c645829119450a6e64f8ce9052a321214bc29b052e31e21cac6bd14d21154541437d99122c8c07d8ba885330df46458c7905322ea21bec37d12420a545dd437d99460a745d74281850229a422a844b14f50a961528614855b13043fd42a5855a330c7668611197e399c1d985fd0c0a1eec15284cb140a16d42de86a1075e22a41be8cbd1d96100c4fb894907a62cb2152c2a507660e0c55d8c7d12463be449c42a58c220ab41d987bb0c0a399c65f852919863b342dc85c117ba0a943668247197a2cb42b3840307a60e544a480f501f61fa47c442a59d9a16e46c186170f762f742e09039045632fc66188570ada315c76a8ea91a86329c3228ee704c20ae465e81e700621bbc1e986d9165a091465882a518f90ece1568e67076628142da85bd075e42ac65e43b38c220ab466183b31cce32fc28f89e71cba201c65e840312a5147e2e082470d9a2cb465e83d312990ece30882ad1cce163442b856d103a176c30383b31cba13243d38d11077a3f1a1d9cdfb197a390c85542ad8c2a18441d986051bee16f41568cbf126a24bc22489328767184428f88b712460ecc6608cb1046a08fc63e8ea516590ece45b851f1bee330c76686110b1a16f4354838b19620ecc1c946a9997e330c5bb828d080e176c4a986070acb071c20f43b38b6a16343e8803d1d5a2b2c6f38c9104c20ae42b285ff0f22030c1d989528acb3ac42ad8cc70c2e15943548d671a0122de41d8df68f23211449c857f1762035c4aa451f9bee184462b851f124632c41c5822d06ea1abc63e451f8b7e0ffe75d838a855b37dc3088ecd0c0a013c32b8ae515ce16d42de86a11b360df4156828d1d8a1b341ff42ad8c02181402785b50d12366c2df85fd1d62379c1568791114a248c4a2831d19610df676686010c0a013c2da86890b7e195c2fe885718ae3b545768383194e373c3578cb118fa0af41be404d976231f4387804d0a3d1db63b68f091d190ece2da85bd197e0ecc45b422f845e2cb2380c70116ed3c1e6608f05846a32c277cc21512893bbe6588c7d0606329a775c605009e17f46ff8da29dc303ec5d84edb997e17043028cc7196219bc5468a7708922a6276ac34310ad3b4e1bb81e49da306240c084a89d9b07bc0f988569d9707bc5394ec78016000c04741c79a9e071c36643ff883e145c1ff4ec58c66364275dc3751d1937de82286f8935314542b9481d90ae15b44d4809f0bb618542c685c10b72181c733881d0716031c1ba8df6919f093c1c588cf072518ee5658209041a18ec33f4eb98e6619fa75bcf410d5d3ace6e787369d6307bc6e790809d5f149c8b94ead84ee350a755c55b08c2455a3b6c76d1c7a3a32754c605009e18042fe8dff15da2f72753c38305513a962cb880a93cf16342bb85c48c4318844f34e8d8496165c894476d9d1a0942197c76d0e3208ac15c82eb065e0cb4653816f06062cb41208c7c82c3058418942198b160862325c64b0922)) (q (ReplayFast.packedGroup 6 0x9404685cf0c1201f41da819b0bde0d7449880331fba02ac062419b8bea092c2bc867f06b901f6012808d0c12093c012808d0b9e066c2be8609079207340f782371fa608341ae885d071601f40048de30222045c0e18536833700940468609046e037c126819b1efa073437b811110b9066e04680250c12093411b80df0336105c1f5837d004a0234304824d046e26bc577870e86fb1bdc7fb8dc70d4227120cdc025011a173c2fa8609049a08dc1eb835c82bf057c0cd408da09e023214ccb77176203e465f422f84f215f42ea88d683cf002c7a440bf876a31f462b851f1981023604686128157005405f86f4811b0234055802521ca09e42ea843915de07340b484150d7905a62b885d503e616fc2d68de3164a3acc2ad40ab845e023401280ab04c209fc2f98c4d02d208ac2df85c111a22ddc0c480f50053315c1ff8bb1197a00a40f386bb225906261ff8395197d05a60b48833011a07cc01285d5087215c40b481890b5a156c6f1839307163b140eb836b012624cc46384a112450626499835c82d3009405585f3011a09fc5bb893310ba248c05989c88157009421c822f0ae202342ea81f301be0a642df85b10b8223441c9838b08be156c577825f06ea2ad40058003002202ac0548b35078e062404081d70bea05a41be84a91a5e186c28a84130126050c80e437d81be2ad40f984d50a2a37d20c4c0250baa0e2c12f80a90156000c00580df15de2ad41ba81f30ae2156c22f8393011606240c181811da234bc30d8d890a2a104c35e86f9012602c41be4299804a023423d8aef02f6029408981dd08f600940468aef045e05ec052811303ae02ac0088003001607cc21c829901be2b9455a85d51d8e0f841f283e321e61ebc04981430a7612a430d901c8a773d040b4447b804a037c117808d0baa2b8c19785bd2292097a197c6bd1c021be214cc0250ae21aac046422f845e0cbc0128571011a17540f985bf0b5a10e46f1855b053209fc0e6885d1066045c0eb85371246231c7628093028a14ea14cc08d065e08bc01285d505322bbc20ad01102210a6604680250b7e0a6442e432f849208bc1ae42998baa2bbc12f80a50e010a5e80d8971011502360468612812f08ac6608cb117d20cbc2d4408d811a009404b829913ee2a940f785ad0bda10e43c38dcf14be1cda04bc025011a0a6457987c7082a20cc23d8261052e08dc63e8c91198a2cb404b8b76852f023414c8af3004a105441987c7087207bc23d8a5f022e075c29b9061008216b43c382971d8a231c49180930a7704a45f4453795e60e2c1b582971b26231c4918093094314f44b5447b95e615f41068041052e354c4634415804a023414c8af30f8e073414b885c881316fc58a4237846e31f21ffccbd080a32fa1e4c24f0f8d0a66827829886fb2d345c8846717250a661e485e4852f24d463e42818d7a02c437c41fb8df20e4c7f38c7d1e0a38ba0e6cb2d16ee03f465f408d87fe22ac04689ad0725026e38785e481333f14126408d811a00941ff88ab013217ac2f785f30c2610e414c409987fe092c04d808d07fe22ac11585c1071607ec1bf88750fba02642d382808137023401283ff0d2622ac115824d039a10e41be809b019617b414b437d8e1e21d41be8c91198a17ec59643a18b7e184a14ccfdd04ad0a5e40e82579bfe0e82046c3ff011a0ffc45585e503f71c3c14b83770fba092204cc299191232846778bb90b9a07ec04c86fb1aa2095a203c1c3090e41c21ffc933079226ba1ebc57918790f2663e8c91052a33121dacc7d1fd63302117c22f18f9091e0858246872f186c82142dd955e0e4a153c7fb209d0a9680d81e4848f016c0e1907081b73304658823f165900c67498c56804b00943088597048e00c42b6880b1ab640840884031848e184401282a51ab63cdc42b8d4301860984115839307fe043c06d8030854b009475b8610848f091c30a429d86ea0aa213bcbb1198232c406986731349091e12380250c22090c75b4247804a18442b688570b2e0e2c8228375139a08a436c848684332b9473a40bb98ae2cb465e80bb0d8107165968bb1196232f46608673038902fe6f1901a817732f41eb8cc0811f023c596405d9c7a1e7c114404b80021c1a012c02518f900be04d88ce804b00942b6802f21da00bc12780250ada00bc025828d0b62170408880a50c22391c82285db0c0e071c61782a4809700bc012856d21da00bc5798615004a15b4017838b07261704025857f0aca009401785c10ada353c1238b2d16ee32f416e8cbe809700bc0128ecd0ada15dc123822b19862cb45bb8bb1009603dc35e86931dd6331414e85c904310096017805d21da00bc012808d8b7e092a02ec02f15e600960128d6b004a1854019802f048e215c1c9838b013e215c766834306920ddc27b81e500f2060c84c4025805e093c1e4802f011a00f41c9805d01ea030c05e810b0c223cfc86485c10b723b34115870f165a012c01283b50bca360c31b8eda804b330c65f8cbd1c22009202ec08d00ba01be04f82771e850176017808d07160e4c01e83c90b7216c42e08401045601bc13080bf165a02ec1cb83b50c2211747668ae7198632c464882a7176201740e1857f03ca17fc263855b0f22185c311861b194e331c18182c10c810a9e2e5853b17921dcc29b40bb84c2330c65f8cbd1922) (ReplayFast.packedGroup 6 0x5c433887d481b7024c1b18645028a02fe49e8a408177257c68584c10157024c1b180618c8a051403040a98776019c225874e814f2aac1328acc8063214c4ce8991132e266c25880b50061026e62e87ee813312cc094877b0351025e25987eb02521dea03ed07900f9023e0a2893c811b1334779407d91ce0c6c47640779086107a039c93f12be0c6c4a24061927e24f4452405d82d602c45ad8e91178d01560a781990a1a04a46ea8df88093194472840318a161032017c0fd168500960248072804700bc01180252042016c03686128053141c54b4025805e008c012802900463d046a54029805e008c12180290715009612080248053184c1ba81b2804b0e2c4688393048e22aa011c02f005201842c2859700aa01b429c8023004a198c02e85e506ba21b4117803080bb16142cc805500da01743f44061805200bc122861300c200bc014824504823a34011904b16aa066a030cc5f005e00a412282411d1a165c0f88eb50cea141415a805f86ea417a014c025004600a402f806100ee0a9c01740618bca018435e40518a7e014202fc029005e00940118077011e063c0f8885d10ea21b42ea822f15ce08e42c9857100da2aec379845f0fe6017c470867b0d0d00a603b8023004a1824047802880ef009403b8aef00fa21b4011808f10e901f60128077004600bc03e808d0c12412c1288e71050a012a046c08f0d7901f60178597004a173c03b802303e2182462f8bdf1ede1db203bc0230e0201dc03e904f0d7901f61d080778e02008c01280770c12330444e8673196101de01780250e0208ac0f8860904a2317c5ca8907038901863808aef10d9011e2be82850be900e61eb88688053036c42e40238072184c01c8c5f004600bc0f880250b2615c455d8e9b007200a40128aef10da1794011802f1576196c012806d00be0184006803900522bbc43687c7106626bc24e8219053619ec1db80932176407201cc023005e1abc82580250052008c01785970b0a182411280610916011c3e3823901ea34ec05d82611bad00a60148023005e00e430940518a9217d201cc5931c3500a6011802f0b2e386a011c029005e2a840148613004a00bc12180510072037c01480f515de371c03b8401082e32f46628c5717622cb470880230ade10a41a74077805e0094577886d0b7e164c6ba82290cc61792028c029005e2a840884039805200bc55080250bda17c40148c5f005e07c4088828504fe094412b85bf10da1792014d045004a00bc11580f507160144577829d04f2044413085f3010a00e40144051871600bc0128d3b0c12165c03b824100a204440ff8dd706ea08a203bc2dd115501461208f6f0221013600180110c7a050a019c49109463a0a017d045005d00a60148b76805f02340128609005e00cc0268af3049627b433f803704f207fc3998051012e01dc62f87870c3a187c4944051804a18241258af3006e0e2c4f6839300fa01440e18e39052d01f6012838b13da0e4c62f8a5f06ee0a92026c033004a0234304804d00fa025e1c9810d049d01f6012808d005e00cc026807d0be60e4c1c581c30d7a07345bb81e5010e00e40c4407d8be618241428098809b00cc1158025005e17cc130807d05321af45bb8111010a00e4026802880fb00cc012802f011a1824142824a8067009401785f30be202343048033013601f4419809701a2231c0538cf9071e26dc1b58e2b12d62ffc49140a783ae248c3db896b1cfa066437286dd035a049c09489b71c92024a04bc237014e043467c407d81360094046802f012e41a42f98033086a17c430485cf00fa029c42e81cd11a237a445540a7876a08dc01b820e813700cc012808d0c120d7411b809b021a30aa04dc025011a025c304835d046e00cc02881fa812f00cc012802f04c2023430487c7076a0d743348097021231f462b8cc1075e2cb204bc025005e17cc0198393080e0e2a03eca6b072619fc2bf81c30c6a3ffc27b855a80670094017803303de023462f807d14be09e438782850be618243428907135e289c4548b77080a1aa203ec025005e00cc026c279013500ce012802f04c2023430483b506ba19a401980bf16ed00ce04680250c120ed4017827f0e1e26ba017c025011a18242e7807d006607bc2be803720aa08341158393071617d40178085021a317c026825f06ea02a405386691d6a29cc7bb8907198232fc04b83d11979029e1a1834b15ce2b946608cbf19623bbc2078cbd0ce60f4452a404d857231f45d88cc1192232c42c48d3f0ce61bfc02687190abe0cb466382eb1ddd00be012808d0b9e00cc2be802f00fa00dc106905507160e4c0f780df015601440e180e90afe13dc0538fff17be0cba055c025011a00cc2be807d006e08341c581ef0c12173c62f80ab04be002c1bb819b1bc60a5a0cdc6bd04ee1792055c02f0e1e0a6443a402f804a0234019857d00fa00dc10686091ad600bc012808d0b9e00cc2be807d071635ac1c981ef0c12317c1bb80ab1bc60a92055c02515de026a019c025011a18241258025011a037c0198f7d0dee317c0f98609076a01f42e7835d015620cc491819b0bde378c12f8dbb1d8d066e1da80df139202dc5bb40ab811a009430483b506ba037c0198f7d03e601f42e7885d033617bc055817a83370ed406f89c9016a2dda019c033004a0234304824a8067))))) (q (q (q (ReplayFast.packedGroup 6 0x24c0a2823703c61e9c29a84930d3617dc06d86690c8a05146b78219116a1d4c45842378cd2051411b80db81b602a671a80a8846f03bc3348645028a35bc10c8831115e04b45ce42198cd204a40d98981181106c60cb805d03363e3404c8219186e06c404942198cd201740cb819b0d1a39bc0188f8d2146013c04c81b10126350426085110087393c3f08043070e2f7429f85430ae6283c128822306ca20320d8c1b1046e23f20d8c669130606cc45941ad8332388c6cb8254833724b4018c05d1b4a0d8c02e90a3032e0d640cd8031035a08643468e6f1cce024c489805580aa14f4532836d063228620d6c861033202dc3468e6f1f1a399c04981b1015206b2018c05d1f1a26940cb819b00ba0d8c04c83591b460de48278493093200c443085fd016e1a347c682612146013c29087b3115e2f7463780930a2230dc5148e4f0f5242f41204031831e05ac05b8f8d04c2119401881290c8a3ef40a287a701962d4a120c50304cd08de71a8a46836705ac23281b28433077c54683a3113900c628790a3025200c412b823914de036451040319f1a428c09480311cbe078c276853509261a6c2fb899b22da2642018c46502d619a401841fd8332428c36b86270fd61b6c0fe8d3d14fa30ec51240b3a2d60e1c73b40319176214c4c889a500ce00c204bc0b5108901864af8955108a25341ed88a480bb08dc0cb80610432017404c835903c609041b1889f03c22a1c12280b30332091c04b818e848b02cc0f084cb117a26240338e3f06320c8c4c6867512d909060f181e1032e018410c805d06b209041b1850f0996064c40a899311ee204c4458a43033216846f789c680c3017473b8197049a078c0f08363048a143c0308359107221ec3c5827786e621d2126c1e30499095e0cc851c849b08640308852848b018402e80991416224204bcf0311cd018602e8e77012e065c122806100ba0d640f0825703321e94126818f1c6e1b7c3a8845101ea132c25786271be23ad404883ef117d095e0f082191176093604b8197048a0d64123ce1f031d025e02e8e77048a065c030821900ba132c1ac81e1070e0d8c04b88b103321e944748df10aea19d473386490c3e41aa04bc05d099609140cb806106b2091c0cc87a51c6e1b7c3a8818f0faa025c31380651be23ad44dc424780c208644c8424580ba39dc120818f03c2065c04c88fd043202641ac8067012e265a120c061013229a20cbc05d032e282c422419780ba065c73b420f9cce024c0a2812b017d065e030809912a62534228824103c2065c49f8e67041e024c8558145025630320cbc09912a603d41b48e670196037c05a81968483078445242398332366211bce7700b908668b1805c841f373484b861483f70c7484141c586e214f20bcc31d00d62d847998178811f10c44a640618326017602e808f03be244c030805d03be30dc1b1814503c614d42488e5f09d6066c04980990f4e023c0948a77017e3da43a68d3d151a138c21d8d211349066e04c808f15090176047805d113903a60938a00817f110c1cf846522da30342fb8dcd212e182a047c08f03be01840478c370126078c3d3809906b203a41b18645028a02fc473904d035a23d409680af073e045c7428c10817f018404780e90f4e0d8c05f8061011e30dc0498129028a19141ac8365086e037c0cd81991ade2fd205fcc37028a191405f809281d330dc049809911fa0d8c21b8a471c6a265a047c05d011e399c44b408f80ba119407483630c8a454443d8465011e20e2074c06100ba0784074883883670514322893c83370e7c09487e71a3e3b72030c95f00ba211461b809300ba21141b181df00c102ae25f8127064e0b9202ece6710c201744af809906b20d8c0498c4712262a145288129096602cc0d489570dbe29dc36987511e8a1f542358a65073a02ac7de81db06f636fc69a40ab8252255c53b83a3012e4244546405d90c2017405580b301260d641b18145033606b60498c6f11cd066e0598359025206a463789570dbe290436987511e561f544db866d0cde17046014197929a42ac03384510dc501760d6809915020d6402e81991b160d8c523405d813206b454080f506b223f44cb812903b63b0453480670336065c6e08a5906ca0c8402e80de835b02644a9419b8126311c09487890cde39120c7ce670125063626d8ea1168102667808b0b140a02620c4c0b1181502ee232812b0319026628980991c0a076c68584911a2a399c2898e0507ea397401f903d0be62c8476f40998132244c05d8099107102ee73380ba81b71914473904d00fa04b460440bb8126026405d836306b20d9406f8c1f11cd02a64c3907900a9026673380bb013202a44498e5d14da019c1ac8093012e04244cc40978332053c04b40a99cce026405d80a901b604260ed8f8881b7024c1ac88510dae0d8c6f940a98176024c04c81291cba0d647c481db06c602a43aa86e10fd606a40cc80b106ca25d2054c1290faa3ef43d18a76813302ec0548895017602a47338e5d1f12024c1ac81db01b6019c04c80b1061e0da43228145127a292204cc099029e266a054ce6701523e24074c09306b2076c1b18645028a37cc49e86d7130d02a672e83591f12342c26080930252036c054806708960e7407486df035202bc058841f0be60c3a074c129097e1ca436987511c5a) (q (ReplayFast.packedGroup 6 0x3d4c1ba807f012612b422d883307a20dac85687471dfa1b942d586e70da608dc07886e90e161b7429480230a1210041e7902b08da11ac01586270ad60f2c75a867f069e16f4212842714420a844e243cf87720d8c41983d10126048c09481a70f7e1e6c47a83cf08920f2c481846907ea10ec313810d02160bf43668b08846f12b440288ed0f3604a43f38a5707a605ca03fc05b0a12269c1b1883307a2024c11b898b06c620cc45d81510fb625fc256879b132205e44b58eb50b7e01fc3138ee50c263a347358ec905ea0f4c1ec8c0e83630dd40d8430f83ea07bc18743f9a15a23b46f2877111b60e7420283f887ff04a45df866f1f710fe66178a5887e7112430885ff11290fc647a840311f90eae5df873907fd062e63a816d03150e166f288db216a1b3a0e7c2d71781058626981dd00ea40647e686ed0cb61d9400880050032047c0b081cf044908063c380d504010dfe096846480f7233403d42859496219a06bc44d01ae17e4791875d0e861e5421784e10709091e38e873480f7134428a83a708ee01ec20e83ab1846377a0cfc515074e11dc03d863312a1062609e863d13fe0fcc6a782fc820307d40f782f881e7142422a86c30e09016e7f2805a8177000400680f280b71d0461c805b0d1a0dfc228405b889612e43a0852906ee0404093805b01761af407f819f1e8903fe1238a668177016c225810106ee30e405d8189024e12e407f819f8da21b7422f41659442320c513414b94ae320c52c40ff824e3d140a589bc8177016c2258101024e0ddc25c8741187221fc7a283190d9e1c4c43f87ad0f56227c43a840706de37bc4b18c0080b7112c08081270e8230e405d805b01fd041e3518a8c81ff38340688165024e0ddc0cf84b90a1214a407f835d043e0e2c6ac865f06ca037c058846502061b7c4b9844d08a61d441f88829150a29dc54685b70f9903fe0938377033e14a4032814b0da21b5408386dd0b561b14232810501be11341b290c3004603fc14283f18eee1a8c2d28a8f07f22a1a142c829150a2a342f9863107e2024a02dce0d02ca112c09383771872149c32f865b062a1d142c8814500b63ad41c588d322020a1202dc05b1aba01b45a540bb9c1a05941bb85270a521af432f85910a521af432d83151b7a22243a287ad0f56024c0a28c31112202ec10f8eb507162edc469828586ca0c4461380de8177227c42e848b06461a5c05d410186ee112c25c8741187221ec20a8101147a294c50d8e0b136e062675a828507160d9424641018a1238346de80d11482019c22a87050ece1b1c5aa81890201123675a85bf225216041088c9300022ff2100c2010ab5122e42e90210646301a23dc69716d1117e22f846586b6242a225c3770e8230e4225868d08a339bc7c5869f0cba18145cd82b7106a13a43f6444b86ee1d0461c88e70e1220e422589170f7a1efc46c88ed06de1194244837701be02c422880cb16f1119647688d906de0ddc0498145025a2faa22fc48901bd11460cf85270861112e3a088390e1230e447383770a4e0594706865b062a016c6de8591012604b447a84551d92189c75a806d0cfd10d622e890c886313141da871d169110a61ad8022882b336452843858ca60dbc8b042a78f760d8c2f980c3185e18545169069142e37ec1d4838517b90866262845d043221943e28515054e3494818441386c636c2206ca65146e227470589d8880f21d442e8b6110fd0ffe533831d13b5041e8a28fe3020d0fe6318809287e316ac36e81ab145e1f9a083c453020d0fbe74a886287d70fe474743e5807a18ea1f1c5b31d710b3e2328e5880f70e6c03d404986420122012c0fb00490ab628882ac84770b3c11d40d58d22035209cc36302710f861b1907287a30d8c67843cd86c6171a1e4c03107250eee1b19012876b195476243af86c6372a17dc36305f50bf61b182fc85f30d8c17c42f786c60bda1d1c41711590e861b187f6872b0d8c246437d86c64102184c363061103ce079814086d3126456a40fd81fa2022197c6790cc101ee09d807a861f0d8c482417f806a05fa16ec363124906563488194854f127c5d042a585ae311214dc6591c4d073e32c81ce843b0d8c10e429986c63d7a14bca2318950a163998efa84f30d8c5aa4257897a1fac36d86df0da61d4422d81290fce1d5c1e6817284a317e4398424d88d2189c0fe42478d462992122c0310df109062df8054846f247409488ba843317cc06188b6841f0c7465941fd9c5219fc2da874a836305746d9407f80fe1d8a0cdc5970c25065e30886130b5a2eda06dc44913ca1cf473040bf97e233342338cd08167360c76b40a9870e007204cc4c3010a42242e083f11c3101766ea817480ab3a34309404381520152018c861016601740cd868d1cde00c4851804f0132010c06d80b300ba065c0cd868d1cde3e34851809906b2024c0a281b10f4e07f402a88fb11ca2404479812d017d07f63d38995130a266445c820f131d06c60cb819b028a024c06d80b300ba1a347378f8d21460d640d881fd00aa20dc1d1890083fb261409681fc816702cc02e41fd81de19144288fbd0bc22e720d8c1970126026406d805d00623e341ac899703fa0d9446440db80ba065c0cd868d1cde00c4851804f01320d6433481b101b6010e6a084c10a2230dc02140db8cd21a347378f8d2146) (ReplayFast.packedGroup 6 0x52e7de8ec91d3e113482786051335035e04984ad008604b401580d703323c9c284823702c211b4764878d0e9a11541ad8d3d01be052c743816482c307f428480930056369406b82370332010c29486271c5219fc75a864d0b3e16f412b80df06ca1224011836b05a60b1c0b080d303761b9c69e87150eba1c148328a5684af066409684ad01620dfc3be86db08aa34f452b8eff14f107f604984ad0056369406b8237008604b415c80f500b614a40f2814503fa42b46db881711da0dc448b41fd978e0ae431382d70cfe3ad44428bc106ca1cea06bcda500b6269c3ec87db0126010c096802b12fe08dc4c5865301ae095c4cd81fd0c4e3b2422a879b132107f602d87d90fb607f211bc02b01ea016c294837509ba27c203fc2b90c8a016c29481e5028a216403f410386ea1102021c02b012612b402d80430206261c1878a3d1436034c743878306da1e143748455089a291c3858a41149220848708237136d0c3e1c184dd0829040e1b1904501e3010c0158093095a14242948f57020606641a780f10bca034c74387830f0a0db437386e908aa113438a870b020e09dc351852f14f220841ae4277950a09dc53b40f1812612b401584d301e220ac4168a390f0611542268a7906222a3a078c4d30e3a054c01580f5012612b422d805b0a120dc477f80f1206a1d1c37283b908aa16ac27b830f070a3a641d5438589ee1e6c537434f94ce200c40280ff143e0dcc5e584d3206a295c1888a5a8207024c256802b00b61f6c3ec89a71d3e25fc4c580d709a6266c38e83111322115408180df0e6a25ac111821518fd040e22a805b0fb21f6c28480b101e6040c4b580d10b7e2f7c7268b16862336ec4b78f5b07521d2a13bd0e1104217dc150835c820f041c54742378bee0a820e2ca770d4629e20b0c9af144201a438284550ec20f7c34540438056024c25681610332010c473814f038a395c11b8e7d01a6286a11bc1290dca1b9c36e86d3121107163b086d30ebe1b743ae8d3d033204a40a78e7d22b206aa0b0c05b130e010e01583630a52016c07a8d0880570714021802b012614a46f98161033208dc0968f710d7a1d341c18d3d10fe35a443a42378056010c43d41c5838a3694021802b012612b443d812d113e08dc26e834f10fd08de44f883904ee146a0e2c04302c3016c42940438126010c0b0823703320c440e281dd173e0e141bc89bf071e0d646c58a6506da28da1c2c199095a387407f878d02a60d647cf8816838b024c0218161046e0c440cc838507060de40e28a651c6a23b21c2ca9f1c6a1c22188c12d095a1a4c188870903ba2e7c07f834f9dfe0dc432981530dce205c1c281b886231a4c28d82dd8a520dcc2f2423782c2016c74f88a30126010c096805b02c21ae47b887550d623a7c1c1802b0c8a05141e786b3161e30220b0c093008604b46d282dd046e058453381530622245c419913b06b20dac0dc431182a604b4256850906321dc45008de511b610141ad839d141a2a1a0b0c2dd0126010c11b8da5025a00ac256805b0a120dd40b089170716146c1ac8a0106460b3c4d5423785ba06640498043025a00ac2568311046e077441984d3227601d41ac83650e3a0dac19982290f1a037c0dc81ad0c4e00740a980d10cfe18248a58a1e846f04b425690ad046e0d6c06f834f1dfe0dc432986e7102e0e1638a82d31f390d3e1ac83f911da0b4c5df4237a15a14940dc86df0dba0dc436987510ebe200c11b8f228623024c096837502c2196c0a2838b06b20d943c680df0c4e3ad4709867f06221cec1528c2717b2182434b8bda85bb369402d89a7008600ac049805b069e262c32982571066134c1b2871d091a037c16e858712d5095e256845b00b6146445d815106321acc46d82570d9e0e744c887570b7a133c1dc83e6869f024c021812d0056016c1ba81611b7a051445d899107160d9406f82cf12d60c8c03581f7162630d45ea42cf86ea19d475a883b20be15e47a54257895a116c28c83851bf107160498f3d00ff12b4711878d0dbe256416740438056016c4c3807f0706010c0ee89bf147a0db450d40439b4a0e0c02d802b130e024c82283590086239a03fc07f0056294a03fc02b01261a4c20a807f11ce07740b0883309a628f41b2871d143612341118e3b136d01fe349841500b6261c28c807f147a0dc40e2875906b226dc39c8bbe80ff053c0cc83751b7a29041c583590a7a1a5412b402b8a520d8c03f802b208a1af2015c07f06c6024c4198363208a00aa0b9c8d911da3884463402b86c614a438485e500b63a7c5df814f095a116c28c817307fe19ac33786290d9e1d5c3b888db1bca34f41e5802b080a30ec1a741738a52016c74f814f025212b454f83731f0e259c35b86e50dce16ac369838b0fce05cc1ba839d07a603fc53b831d1cda0d721e8c36d0eb10f3e02d898a849b0d8c698407f8126369403f824d113d0eae6e781fc849b016c42984ad08b6142429483ab10fe054c0788eff06e21d1c37285ab09ee0c3c1e7824d0f362222126c4490796093444a43cf86c634221d5c3751ab21eb41c6407f86c6369404988331ea60dac1ba807f079e245c1d586b6879f36941b18f5306ea01fc049883306d60f44256845b215a1d1c77e86e50dce16ac369823701e20f3c7ad83f102521f9c4f583cb14d10f3e5ae8da506c6))) (q (q (ReplayFast.packedGroup 6 0x3bf437285ab1c2e063a0d6ca67153e294c48b89a7063612fc0c6c3df2189048644e8839113e214c43f887b00fa12fc1b890c481af01e421b8845127e247406b83c903c22bdc45290ad128a24e418c8e870dce1b4c1e081931299035e4af893f00f2035445281b3031d0356430807995ee01e4043c3650382342203cc3f9005a3f9403c83e301ae021c4118899104a2a744d08a3303323b8c70a8a5f1bc60a1406a8a75031a2a2a043c0d7005a0d941c5836b1fca010c28483b5010e3b8c2df8eb5018e385489481ad033204841b0887e835b1f6c42989a712fe264410089b113361d743a184da8243054c77e8d3d0eba04844d88811065d04863d688890f0e378c25a83f30e8d021e2e18867010e33ec33f84a708ea1e3a06bc4d3005a1f3c3e88dee80f300b41b2838b06d60e4c7f283f90df2035c5278a61104622644128a991342008c7b2831b02a6066473186e50dce16ac3ad87151c2e0c141838093058a0b1c10984c713d2385425d8a83049e092c877813b00f204846ed40d79fca0fe437c836507160dac0218e9f0d7a03fc20a81991cc634f43ae89b101ae2a7c53b867d035a2a1206bc6a3096e29e406b81ad8be606b210ac95b0a36243a103c93f0086293a0e5c5b3138106c614c8fed07dd067e2e08dfd099239742888fa50c2a36ac74685cf20f6207a090cefb0c8a36746b98d2d04b204820bbc1b107020792082c3cb10960dbc1ce4069910221541b6887680cb0bf408f82f8805b2bdc0169135124621744de8069006207840ed838b118e25ac1b581511dfa1b9c369810513b2281403289c9012604a44f4410592463e1475e83d3138901a689a802d124626f442e87e50fc62754021850900b60fe40f2896b13b60d744d784c703322d4438e8bcb136e271433e819f139101960c98a050062031c1e88176807f075402d88c2805b2bdc89a810503b60784018852900ca09841c583f906d6399c04982070cd200fc352802d0f3a0c8c18e871f13160d7c29e403f807e081c0c98a5d012220e403481cb0332398c37488fd11ea1b144e941cb911e072c598406991d2369c0348b30840f081c1d5802d09660ca4206420791da22ec41c81991cc6236437386e901a61c54362870b0a5e0a8448a85f70bf224043258ef111f6274c4794105a26a04140f281c186ca3d52082caf707f244d40ea806504c20d9401180c707160dac082866909a61c7411181c114c228cc35282150f3a31ec38f831706bd0706269871d04460d941c5836b00862d441da83510b6a16f40e087db0f0e081a0e0c043076a14240cc81c104ee0d865338a1f1796295a1a8c67f090205b411842778332398c69e875d136209dc3fc8a210f0e36e213bc0d3042a2e9c63d86cb062e1e6c52041c1913e21fc43d81c110e904162f2810514c22a744d08a990ca60eea082c6bd0bca03fc0218e9f1d0e085426380d30dce1ba469e87150e161d7429782a113622a7c2fb85f914ee041c8708d13077a09dc7e38ab10f2d019689a826106a219a40828529006207840c98091108a229435280650f3a1c7c5958b2d06460d821e8c4cb0e3a1d241dcc3b50f0d04161b2884506a20e2c1b583b916aa36f448e895b12722534069806908aa136408243b987720ffc1e8895a87ff0d441dc913503aa031c3e8884512c224744ad89451272194c74386191a7a0c5c3ae893f0f362d444a68f1f01250ee66d28351a26a0fe437c803103c2076c1c588a506ea21141dc8351128624dc316891a86a312fc1a843b98772251a1fcc36520890f9e31382fa87bf0db41b88a3887a7393c04943b9914e24ec48f83b9063a0db474386e70da61c5424186a687a3229425c8350879f0f3c1b7837112f50f3e51a89a28317134c0c5867f0d0227dc76743cb86e20e721ddc1991b1d0ab64d0804312390a3e1b882e482ef0ab4147402d896604a41d5802d02ed031e009800703de07cc83480c70be60a221dcc93b042a251a0bbc853131625fc032815116c23ccc0bb402d8d6e0dcc01643ab94ce28e41e889a6807f39742f98513007e184451685d91a510ea66ff8ea2873b21bc1b9884c82e706640b984b9073a28f41c28a1e873b06641b88653218a388450d417391da194c0b9438f9246229448c891d114a12e44a2896112720dc45b0865302f21c54710894d0f3213942de90eb0d310e161b990c486fb273c4af4351928a21144b089391c1622921a7c5390e490c4647a818d12050c3e25f8a6114660db4862425789720b9211bc2b7058508760c4813d06fa131c155871b01d6392c17b863f043a2a8a0c4c13d098e18f40c481fd1a46129c6bf41fd85fa07f417d421785d2085c23e4219863a38820fec2e922e906ee1ba82ab06c60d441d790c30e3628fc69381bb043a35141dd41bb88362bbc20e40d781fe2a1c06b889e835b309412d908508ed059660b82bf1831058643280de82970d8c061801f20d21ee42f98c2f186608640ff8615145a0e9c6fd40d788a6121203fc00d13e5010e02d80930056010c15c812d01ae052c32280f502c201fc1bc904f0bee181439380ef0ef22a345158a5b0c562ef203fc4ad025a066479380f50a5203fc2f281530f060db403f80d31d0e115422688170dd2041c315870b04ed058602d80930056010c15c812d01ae052c0cc852906ea0e0c2f280d31e7a362c0d68373153d) (ReplayFast.packedGroup 6 0xdd42848043136e1ffc520855b00d6036c524852307f63a642ff84a50b2210f20cfc1270f16280419189aa831b142402d85291d3e1054384835d0972049c1918a0082f3019c02d837507160d8c1ac83830a12010c65b8e9f082a1c243c584b9024e280419382dd153d019e2948067070605cc37c406786ea14a403388a507160574491801f06c60e0c37c865b09a6040c18a845d152a39d2033c9230a52007c06f838b06c60e0c49f86f9064607dc6de894d00d6019c5c08b1a80cf019c0b585290716248c1b1893f06460e0c37c8dbd0722079400f80df021e30d47638e470fdd019e294837b1b5e075c0ea8845114a01c46de894d00ce05e4491809116560c8c7a9893e82f314a46d781d7108a01c46de894d08aa0754452837b071619d475a8363098a189c49f910d012505ce33a84c5059d025605b80950a49055673f8c14824b07745cf412198b231441488c4a8183399420f86150b723c42055c45d0a2a030484e4029984a00a204ccc691afa09c2014c25b1f6a11da010c2eb042d007e0558f5306ea008400f820112b602ac04c8f5306d6104c4d083631066243c7c386e70da6053c41288230f3629d453080eb00522752075c4bd03f5026657b82010042007c54c8a610ca228cc4ad80ab06c60ae4130904503820f3c4d08199004607b41af890f0e4212fc19086f11c423dcc1ae812503fe07e462a407187061be2014c07101550086055801f082602ac1b1801f00423d4c419836b0132010c1ba863d1b26052c75a81010cfe19342da85bd01aa03ac090896b131600a44cb412192ce053c201844910321d2c53f40eb94ae28844c889c50332086206ac8bb215a0fc204cc01f00421f443e7879b129a02ac1b18833114a12e448e814f1ea641141ba8961128a24e40bc892300e307fc120402181560d8c15c8201003e03d413090450df23a7c57b802301fe07b4021819907be0d7c384855d0296390439089670dce1ad4369871500422a7c5428b61089e0d7404c8a7680431a8c7bf83211c4a05d42978a8702aa0084227807081330d8c0ff87b90132367a055c0eb0402293c0758201048e2bdc075820107f22a74412882312b60354530837101560f8c090821510760ee454941218ed6007a055c0eb0402007c54e8371153202ac89c890e81d7035410080eb040e0d948228a530ffa1ffc3518a510b7e3ad41f183b50a0903ae11d80d506ca41147aa80eb0b7e3ad41f1848910762bdc4f6862706d6048402183b50f0e1efc40281ad0fb5048645289610fa224744a287871b520ed404940eb86ca3d5482280eb1d3e0d948228f5502421c243518af701fe12e451b83190709048654f89a7122e0c9c7928d0481d70d94822837c81ab05cc1008a4f01d608040b9819f13aa03540758dbd070608ec0b9820112b628cc4878a9d14ea04844d040eb82e608044ea823b02e608044ad8a33121e29841fc8a9d03822d841b789a101d61c5a0b9c23b07f2063402d8af704ae261c51e89b711ce294c18e817284af0634244836b15ee016c11d8257118e26f40d6896a84af03540c68af70086131438e822309120dac02d83f904760d442de825709720c8c862897f134e262c4c8815102f1095e02d891711da22ec18b8172831b070457b83f904760354491893f071e0c8c18b88a081ab0354100801f031a0fe411d8a99149e28cc54e890f11c612fc12b838513ea268212bc201121e293c187824786ca3d544d0418d95ee03541b2904500b608ec0c680ff153e26944ec88c502e5063602d84b700fa03fc3848415031a3a7a11dd139003d035606a8201803e06fe0f183c883632efc33786b6835b049c18c8256833f27d400f418183de42144fd41778a2a0c2a09cc1991d7e3e1a090c199024e0dcc1918dec820b0d3c11840eb8dd63e1a06bcbf704760b4415d8bd2818f32c43398cc0811f1f4c021882680d3041403440878f3e088a03cc8470086226a016d0951531007e016801f010e1b24043801f005a06b403c4087803e00b403c80870996091a043c08701ae007e57b808f003e00b403c81ff06c6411470a819f1cce06c2047c07902ee007e03c801f0242007c016807903420dd415583af01d6356472a81391f51007e043802d00f229ac1b58cf903aa023c0ff82b907f21af484d8e15003e03c415682991532298454e8a750332054c091818314e206fc4f4903310c62a2c36c8a82803f0d8c06381ff003e1174263813d07c20bdc31b834305120a1c2f9848710c606047c886671f5e0d9c2d88db4835b3194090417783c233e2090ccf904f20792047c02d00f2023c09084cb15ee091a090c08f00f204840bb83888243023c04380d780f200b42698246811f2bdc06b88a5005a035421b891d029e01e41b1904512be21144a2832112723854743819f011e1b9a06bc86101ab0fe437c407980f200b406a84cb01ae1ff43ff8dee81af01e406a802d099610dc06b87db0fb237ba06bc02d00f200c406a838b06d60f240f080d707ba146c0c740d595ee035c03c84370062411406a8121035a08044738a3d14a2261c83c83711a061adc03380931c9e2902100c0790062411421b80d701aa04841008a65134a244c7b581530632049c86289e9097a2a1472e8a768403048403e8201117606cc0498d0d0982342c6fe87a9132e1f845828990840300c4856838b06d6)) (q (ReplayFast.packedGroup 6 0x3e1c0d886e715261d6c36987150376298419081751c4a0c14024812300c60a8c1098d8d14ea03ac1ae824f05f6189c25d407d82a20bfc00380830cd206fc00c895b121e293c03e8127097e06cc5498081051e2682040c00903ae0ddc67e8163092a02020a8c0830cd206fc00c895b121e293c53084bf064e27d44d083850bc9049601586a3010503a6004851508ba42fa041c1bf153a12dc00c89170cd2007c06f89610052142402d8a67134e0c84041841506b603a2041c1bf12c22a7402d89a70032245c0148a67064205447bf8043096e0d8c1c5836b05ca259c7c381230dce36343ad86d30e2a29e4712830507b20a8c1f38f5881033a2c1d6402b950e06fc3518a82803300ac040913703ba0e4c1b180188057228c004808303be00ac0ee801f13aa1f8c4ed89230086131c35189d916ba1c741da8e7f02b62edc65a408383ba007c04181df00563f94419892306b2007c09280de82ab0ccc1988c2c824b1edc4ea89c9138a25ac05b844f096a066468d4077801201da064c26706722e8a015c1250056055489d407586660e42015c83322760ccc19b81dd04562d740c584d300ea1c74113872303be007c06f802b094a128c24b8dc50d0205fc064812f015105fe00f8186805744ec0bf81dd16ba00aa0bfc1dd04562d740c584d300ea1c741138833003e037c0fb833104621c8c62a8c4b17460b2411987c902fe2c620aac1dd04560e4c1b181df003e037c1bc817903ee05520ffc01f0be907ee67f8e0d200901ae03581fb05aa306a0fdcc4105c230620b2c1fb07d205920fdcbc5178e0af45e0406b80d62f3a0fcc57922250416115810483eb0d8c1d08e812201067e0cf8c80805b0d8c018802c83db1fbc0438ba305b20b5c6798bd083b308ac1118230839f073c5c782cb170d073e15e82d71711071624c849f1af50706574873f157906b628a8a071f6a11fa0cfc2d91949060622b868082f31054527416b810e0a9416c8bd082a7054c64682bf17c1054e638826d057e2dca0a0c009000e0de48b5905d0751035e4008cad057e035a06ac0d50282335c1668ce68283035416c82bf19b9035e6388be281ab304c5fd82c11809032604d8ba4818b0c0462c4019973e006205dc3390115026e2398516811f309c81482d912f102367cb8b4681170b2413d808b04e6394c5ba408b995a0af465c40879f02318a00bc0d7047900560f981ef20d2220a003c7fd0116021c00a801f03de005c003801303e207d4125808d018a2f340a085bf030102360f781f10496007c06f855903e6001c2a381f51b86026c15e8303058216fc3218c4e8117021c00f80df03de161c3f1408793f20dd440140158ffa005400f80df00460d6c3e74015803e037c2aa81f303de001c00985471efa09c400a85f4809f3f4c104803d051900660ee801f1476020400c800f0116218a015c08d14a2013c51e802b136e077450d80871c75023601589b7009e28f418f81dd1851013e01481df149d00ae00f8a3b0102003c0ee87fd0032013c015808ba20614fc114404f80520234527402b810228ec0ee87fd10c60066004800b0175003e12791050491002600f80df001e00c400485530a8a006472f81e318be10e428981670dee17d42ca4019803e003c018804f0736154c1cc854503b234742fa80c90519005658580c4801f003c027839b073220a47908776801f003c505800f01ea00ac0b5801f1a4e00543b48019104900ae027800f0f7600ac3e0801f1066349c89d808f066e0cd421a80148057209400787f91c1e27bc01587b50f6200a41b980430ed20352015c04f001e03d400f88331a4e44ec19b8335002a10d400cc02b0fa1005600f85530a8a3fa42fa8152801f13dc2a9801f002a097c00480c50116054c2a9801f002a097c00c80090a9a15147a98211001e16fc2468f091d85003e3fc8019001215340078089044a2cbc007854d044a002400c8089087227bc3048b1f0f41022e2a9801f002a097c00480c501be00642a68545001e0dec1148c5f13de070c0458af3041a3d9a0a9c01f01be00242a2828d04ce0d8c1084019833e39dc00f80df033e05e4027852313be00242ab8019002a003c3e888250f5a2014021805b1b4a02c43419017105a2d6c15b87ff02a60dc45ac835b057e06e20cfc1d509ed05e60048015003e03120b8c27f1cd1056633280db862a0cc418940cb8686277203dcaa9158901ae0e78bc680cf09a45f08467192900a61c1852900d6036c01481250d7900a603383750086007c035821d0706036c20a805b1d3e06640ae842d1ab2142406f80f50162380c36e875f0e0a01ec0e280291042032c3bc80ef168501ee07a8415098e007c06f8529152a0d740fb8b63159e3154065807b064a29da06dc06706ea01ac0ae8043003e0874263865b1b7a3b8c38e831502b2077479e801f00862a5422e80df01b61d7c36e80950a12016c05881af03322644079896a81b7142404a87051cea271204ace7510b901ae03383751ab20e0c284805b0086007c06f838b06b20d8c0bc818d0cb636f42628d19076a3644342871d0c4e167c03587bf117623d42ad84b5012a1b743af852b089e112447e89030bfe065a04ac1990a1206bc04a80af0a2a2edc1fb842080d736f41c1850900b6007c06f84b901b6049c0cf899112d601ac19181f702e21c4417140db9b7a) (ReplayFast.packedGroup 6 0x2b60108083000a02146b0820c810b15f410681a4810707bc070821301ba03a400d402180421844056802101ca037407081ef010a03041b1848f040a080c183801b051a0df4086860700c603ac04182b305221892086c5b120f903060108a2d00420214060867701ca07bc3038615037627dc0e183c0815b008441d408581ba03842ec85d70159008606e80e103de008404284c50b7e0434101801b031619fa086c10d034902160d28085021b3dbc19280e9806e03a2042c0dd01c207bc101801b052200840428417021639b4099810d08fe3e2426a410d826e0432099c1331db1021604281d3216d021609f808501d104fe01081ef040604fa148c2f51b3a39ca09fc0dd01c2006c086813f055d043629984d4804306942be8021006e04340e8cb5d0421062e17a88d31ce50086070802101ba062c056841101d1062e20c80e983ae045a056c52708c607bc00d8213052100862f5857d03de13f40108ddd0b8242241df80830c0e184a010c3c709fa06940f780210c120c542d88c9b01d2062c05e80dd022100861e381ef0042062c05e80dd03ae044a010c1a50afa14040f7802101d203940eb81c880430f1c28084fd09f213b4293859b004202f406e80ad0fea07421e3c4fd09da00f4148c0450839008628084fd09da07bc108801b049e00843668edf16760df40e4402183de04fc0108e7281d308241e3862081c7014469c40098a2a3ff41fa80e31ffe148c04080e9001242c20fec4c50c7a07f417d82fd0b860082130c261052102ee13080ba87df098472d404f84c2013a007c261001d0fae1308a9481830984060409984c202620c4c2610311037e51f80de8297052c06f41fd84c207f200fc01f01bd0146130805087d3098424642a7854e037a105c26104150f9e1308fdc8097098402543e584c22a8a1f0c261156508861308220853b098414e43df84c20faa1eec2611d4d0f6613090c687a7098488143d184c20f921e7c2611d390f361308dde8797098451443c1a13e037a1ddca8901bd05ee130817a8773098446b43af84c2434a0b3c26102cd0eae1308cd28753098456c43a184c235d21cecd1701bd0e6e1308d1c873309847ef438f84c2217a1c6c2610e190e261308c3e870b09847a1438184c2140a1bec261088d0dee1308c9286df0984630436d84c21cea1b4c26112ed0d9e130917886cb098423742f184c20bc21b0c2610799033e13080ce86bf0984732435184c23f821a7c2610bbd0cbe1308f74864b098482a431f84c241d218ac26115490c4e1308aca861f09847e7430784c21bda182c2611e7d0bfe1308ef485cb09847e942e384c2391a170c2611eed0b761308de085ab09846c342a984c20aa2168c2611a850b3e1308d44859b09846aa42ab84c21772151c26119e908461308210841b098410642a184c217d2066c2610199097e130825e8187030c06f429984ba006a148ce9d072a312428a8cf6851f0bac17480668257007c06f847d02550a2656d8ae504c62b32143c233163109ce5b982691919099e11a8d4d04d2323c0b78be084b72dfc1348c98846b2c0c1348b26818b0314667412b812602fe05f901c80cf3de4033901c817f02fc13a87f080cf019c3f840ff837e0d72062c26b193102ee105804e811702ec00f80df0152007c06f80bb12f200c41b1826719a6031407f808b00322b840bc8a450722043c87f825b04fe00a44738987063a285207fc01f01be0e0c1bc8da315c240544bc8fdb060228f2062c01f01be02ec1338cd301160d8c0628da3202a36547ed40c9812604ac09688a4818b007c06f80bb04ce334c045836312f20afc16c8fdb20524014014825b005200c40b980c90df102ee045801f01fe08d419c833306c6007c06f80c501760a1c1398a3d16f22dcc1808b74850f32b46648cb906020a161b18a3c818b315462982bf018a28f207fc029070603fc12d427f936e231c093892284f31be409382718e12243a092c01f209e17f412f408d94c63fc2045c01f01be00641b182710672023407f8279127e2294491808b024909e61ac803106c6007c06f801904e2023407f825b04f2001c02184c5076a1c7430a86110b6a09ee2ed806284f300640c6c18d0df103fe13c833906c600c400c801f01be1be40bc827b011600a43848c55063203fa13cc01f04f109ee00f825b019209e62df81731a0d03261b18031003205e4064890e811b0d8c00c801f01be413c2fe823504be28440468bd08193007c06f801906c6049c138833901160d0419f8333006209dc55380c9159a2f4404d81950a0509de00f823484e3099c6f08c2684b7096c0df89d484b70d8c0df8019121e007c06f81bf149e07dc092c32318a902ae3a081bf1341012601581250091002600480aa84b3002421841978012065a0b4c00902d100e6004803884af00247e54249801229ca123c00917bd09060048b44847b00244a8423b8012359210ec00906d1085e0048b48842b00246f742138012210a104c009176d08060048de283bb00242dd41bb80122f720d9c009065d06c600485048317002473d418780120e320bac0091be9058e00490dc82b700246b941518012373a09fc009027d03ae0048dfe810700243444081801234aa03ec0091a59018e004855a8037002400d4049803206fc487895b00fa0d8c041864f0cd236c44d0814f0fae)))) (q (q (q (ReplayFast.packedGroup 6 0x13c82280b282f304ec00f80550f960a341c4904502f10076114813b003e0074610826904c62d5c7b78c148453015401142219e2e08fc58c41798276007c02a804f1d6a05e2105c3d30a8633ca09dc01f0276015482280b30415079e0bd8003223904ee02a9045003e084c0f3821501ea01540598221136e24fc10380b110d62bbc8bd813b0131079e10e81e6815b15e420b80ac8167085400f80b302f1087649f805b149d086636484cb1e8e15d4733864922260dd4835421580aa3d02109c87b03a6075c0df801903cf079c02a904483cf286c00f893f02f2293c529898711ce00a40cc80b3147a26dc329821883a701541c941d180c245ea01fc1db007d03c615c80f0815302a400f41c987be007a0e1c3d1003d06be02a838a822707cc08941ab853a007a0d2c361003d066e067801e832b097c00f41018202001a095c49f043903664be889310a20364439410989da3742030c061140a2c2c44e8b0b0256065403088451a16063c0848853033638d443f8f1310f5066e1908f8f031d04ae030812b0a26397c44f419580c2144c58586ad1071018608480608317357c58c415f95b62b941358af080c3397403080f507ea144c733852d09223822030c12b0a2628142968e5d099a01844d38a8f153e29e41ed891680c3281472e85130a5a13340c580f5031e007c09f815f06e601840cc825501621b9436e81ab0621062e51b897f145628841ed88d882bf144c4cd86ad1bfa22ec1288990827f03d409f83b282a70a3418f8f7c827f1de457a412b9a16124c6d140fb8b26066a061c03307ea007c6858491073500ce0618031003e0d3c733839b012612441e283bd0a6a0b6c0f0843d0bb60c140018fef076245ec30a82a10afa00cc2bc8ff31b9219b41d287f0818700c400f834f22f6399c1cd809309220f141de853505b637340f080c3087a0c147f781e70256014c3138853108a2efc41c40c38c1203ea029c02f1666030c586402f80a600ba09bcb57185609bc60a41158276191207dc43f087a124479c40d782b60d5202cc2e106c60d9c178835f006e04fc02f80d722120164334822b17e20fbc2df840101f50166178836306be04fc02f80d711a6442402a8115057e04dc334822b195a32a41f785bf08020164655413781ae234c1b380371651035e02f836306be0b844f184ef026e131409f8367006e000c1c482f100aa16fc1278675059a065406b40fb97de2c4402c8bec80bf04fc08a836307120d9c1708d9d0c8a0e5c82e815306c204ec1d68da300be03ea0a9c00300aa097c06b40fb80aa00c407d413f827e16042f1811505c201541b1838902a60b341788d9d196e444a09fc367006e0bc409f8af306ce000c2f183050c1e0bc209fc36700060d8c09f40fb81f609c208ac3630b0205041b18389022a0b845f38367000620040af82f10316065612183050c19062e0b0803715e5058602a803104f1057e1b1815f09a6131c322415f86c60e2408a83670006200401b82e105e206442538ee3027f417412f413786ce00dc00082f1027e04da08ac115185204fc1b2861d06c60d7c2c082e1015a0d9c001817b02970e1c1ab413f85e200c42768387027e0d8413e851706ae32dc166413f86c613b41b3800305e21454469864506ae16fc1828612826f0d8c09b85150c8a16fc579861307220dd4738413786c60d841f7805115e6440465b8228822b0d8c1af838909de13fc08a8365083a0fba099c0311f61045619f836307122002089c58d04f50416130917a81f70c6405c40f981f20b5c15e8afe81f32b5c1608ad081bf073c06f40f796020b2c56940e998ea05b40c840e595862b2415e8ac681c323fc47c844311e1037e5b282c116d503765d1805480af3fc48008056818703e4581405381f6014a017c02f176503061648054817b1b6411440ad8c3e44ba03bc08106ad017627c90fd06ad0156018805506c6293a02ac363127e02b405e807706c6413c2fb860500aa21ec3938a4880ab02b46d184a30926413c30285f706c6001c1bc81bb0086117405e8077033214240608da50052007c1ac8019018603741b08609061e15ec847847d00aa04143e1812300ba26d206ec4930186358404540c38bde26a430a40ad80520d8c51e836314a602f403b80ad00860d8c01880c30032239c0038eff02f21b9c2628715042a26dc5b08a1a81870d8c49f80c106c621ec05e80770332142400f836306b202c40d786db1a7a436477f8a1c818300a414240bd86c6016c49f40b387c60fa2056c363127d020e32b8363000e346431980b280ef0d8c4c34053976603dc5be4045832a0e02010cc9d19a209b45c2401b803600840d280c3022243b40108a0d0dfa01140a586cc808b00840618a0d003604441d3839c8043006c0f781d702be044c08a8053003601140f7802103920b3c042853080a7014c1094021822602f40104045807a00dc088402182be376200dc1d70036069401084190afa045c01b81d08037008428a801b01c2011403b810b083e0a3416786cd060e422a03bc01b0c220c1c00e404583de0d8c1af81d71f3601da00dc0210a2a28343668f3701ba03840f78a0d008a006c01085150d9a160c06180e50dfa0d8c0c5828d01060a9c0b08a2d0bb6181a041cd710776176c10040218042020c05680df141a13f437e824d055e070c09b839d0781) (ReplayFast.packedGroup 6 0x42b43a34025803e011c03a803f00023e946a78b7b0c2616fc5ba8093004a02843378f7881a3011c03a801f007e000400e86131f4a063c2df880716f60286542839f14ed02460238027000200fc01181e3003a007c3098fa5031e16fc18a8807039a221c5c8400181fe007c01f820d05ca0d8c02883e500ea011c000822516e22e0c5b6801f16ea024449082330469024614a89ae80d320f4438802900b601a2046c2570aaa0a8201fc047004e01d407f801f0fde22ac018836300aa0e1c003805107de0a844f081bb0b9e037c0d28649098a045c0468091007e16f45af80a10052203c491805b014100fe342865b03b2203c491803f00b638c2048c01f008e01d401388ab070e1fbc0eb8dad0032007c4f088ab06c600c41ac811101ea03444078923118e09fc01487b7047225a2046c047004e01d407f88ab003e01441f782a101be069408b85cf06c6001c1c381bb012200646d6808d01f90246023802700ea03fc455801f00a20fbc15080df034a045c1b18649098a173c00383870376278402a803101ce16f4048807f03060b24802802916be028642d89c913ae168c05040e7803e22ac1c389e100aa0d8c342849f0cb6041c0ec82c9101e07ec80281d501da039c0ce411791560d8c32484c50b7e43fc125867520ed041e0c1813303e903fe2bc857d01bf01d4023801f0fde22ac043805505ae2d8a067c0df039e2d9a050c697172d013e027856112a501d603a801f004e07842ea82a10af215ec6d0857d0062030c7f780b280eb175400f807500aa09f419c82a10afa2e8a03ac5d5003e04c403a4083933e280c5184075803e1754067838b003e011c01180751b920b4c005834305f101d65ba8cb104de3152032c0c300ca047c161800a804f009c03a80270baa007c150857d008e04da013c393004e011c0bf402786c6011c00f8325006e045c0134047803e011c8bd810f01060e4a023c01f22f6020c07f8f6f007a1f1c0b380cd014206fc02385cf1ea60e4c1b581d7087a3e9430985bf208a00642f286f904e204ec0838e9f12ce111409fc02b150904ee54c8a9d13422a2c53a8a83097e10aa07fc01f22f600641d48083074202bc0df805107de04fc63b80ff072643fc1c581d706d6062c09d8227052e08cc463892302de1edc09c896a8277007c01489d5044a04ea07fc083003e0ea402883ef027e3d0407f413f8baa05c4031803b0af2030a07fc01f22f6020c1d09045003e31dc0df801904e202e4431831d01fd04ee119829682430de41a6410b803e008c070c35b0df1020e1b18f6f003e01548bd801905ba020c19c827d13f5020e1b1801f22f6006416e83ab07de3dbc02a80e117460adc1c1810b02e605840418bd08217007c8bd83ab07de01541b1801905ba3dbc070856917460adc1d080510216089457e410b803e0fbc1d5836322f6006402a8f6f01c22e8c15b838305ba00c437c816104e20d740418c4281c3007c1f7917b06c6006416e8f6f00aa066c82e85790ba2173c6d683a3225e13bc0708357070e0592070c01f07de0d8c8bd801905ba0eac0cd905d0b9e36b488084c50ba60e847b78331056e05cc32d868501c2042c00c836304fe04ea085c3631ede007c49580548107007c02a81f707de45ec1d5836300320b747b782a517ea066c82e91010106173c02a836300622fcc1648331056e2fac0b980290d2e275a070c13f07420d8c16e917b00aa00c40fb8317064605e41c8810b087a01b45e1812101c200a446a417980aa0e1c1988164827f0e841b182dd22f602bc02a89c9124609fc463850f063204ec1b5837706ea04e44b2413b8722042c0368293135d03f61b187ef13c203d44e4892304fe02dc5a340f580aa00c40fb83170646316c45280f5005223ac22788e881eb23e448880b708f5038e09e89fc818f15e47da8ef71af60fba061c2fd03d6002a051c347068a35ea04bc13f0ef2214a044c57d00820832027c561012d00ce1a787f4803b00741e4402f805e2e643378b8c805f19b4493402587de414200ec01d0062076c0f18061003e009406185d5208a0a8407185710c25009673381e300c2007c8bd81e1006222ac83d802f062a00945bb862f197e32c465e8033165900960f18061003e45ec01888ab005e0c5400e86091cce41ec2be838b03b6078411a804f006222ac18a8235002a19a45b88b7517062df43378f790c8e00945a180a3207a08342d8807c809f09a43178c95192e323c019c32901f900be063802f04d2096c3398c8e805f2dd43398b7e803b078c030801f22f600c40ed828d0186184451685db208a181a005c1d3003a018410a801f042603d402a81e122f6013c2b688ab005e02cc001800b0baa018400f808911be0a82017c1af00aa084c07a801d00c2007c8bd804f1156076c019857f005e2eac586404f842603d400e8061003e45ec0d781e100aa0f2c0a2804f064a000c01b80b3039a099c47340b38baa0652027c1e1003e0f2c0a2809306be03d4030917b03b60a3405f8033065e15fc01b8052803b04ec0bc8055009e22ac0598353069a007410e8215003e084c07a81e506de45ec80284170616081a059c0b3003e286c027813b00aa31dc45581790452087410a89b704421f7429c8297046208b411f422198ee08847fa8abb052e374c143423f8c120fb2059c3790165013e09d801f00aa)) (q (ReplayFast.packedGroup 6 0x7a036c03100c200041464045821a16c407d859c806b0d8c7b7800d81ee1852002c03506c600142698129026605740748e3d0cb6187c003801f01b60ce42c98019020a0a2c025806c800b00640998363006a40140ab8005001a0b9c2698131026604a41b18035200a001482983390c3e001c00f901b06de1964082828a806b0064269871d02520d8c0228103044604cc00f8351006a05346d2805500f20b22022c363026604a400f835109a61c7400386330c72018c040810500fe117400f847300aa04dc12e8045079e2a9a09bc28b1fb625e41cc82bd159d0416104800080ff0d8c0998129003e0d440604079803e01541b18c49079e01e449181f718aa041458c40798126007c02a80310086011c1bf80b10db62d7c69e896913ae3bfc4dd4047808e01e201ac12906c604cc0b6805505920d8c0998007006a06cc6dd403586c600d466d818309a61c74094813302da001c03f9149029218e42398081026e007c1e780451ecd04de0728054826701541b1801f025219fc1b68ba31c521954709867f0032206c2698363056e33cc0068005026310240c841299d6a3b8c32a85bf01da0d8c00381b0824f331c668826b1939047e1bb834c822f0ba48664111957e2be42338aea820f007c083808d811a024a083c51509bd04161198c4a81ff027c74440fd942205dc624402180b201540138339004101ae0358fb702c901de0ad807681f30d8c22c830b1af101ee02a8aa7067201ea07bc03d0aee084207ac05506c6023c082828a8043016402a8021100103be07c80f715f5008601082d918e22f82016c055012600b4315804312bd029e0538ada808b0ccc19c833f008903b626981ca81d71c7403140e79a1e1a742e780ea81bf005c17b800a81b3019411b800a816b134c124409585f2002a044c003041901d6018804f113500760df8061003e45ec7c690a301de369400e80d900c2007c1d28b42802f005c5fb406995562b941378acc80b7176c2e787ca809f1a4c02d804f00ea1af202dc0471071013e034805b009e076c0e9404f80b6214c7338061108a225c09484b30332007c027877f032640b202dc069008e1a4c422800b11321eac0c380f100b621fc31e81e51d6a30a418e885c80d301a404480690062214c0ed839281132114429805b113101a600f814f011201a4699884506b6049c04a887f06e206e444c409580522262034c089008e007c3498095108a1edc1ad878b06e601a204ac2b90062350444b814522f62114027911a8113011c0da81e50572007c10c8061000245ec01882b9003e0e2c2b68d3706d60f2c18c88970a3620fa038c0010c21011e00f80472012131c0388189012a00a4005884510fe016c214808910a621741f58371062e07dc6368387183102560388047003e0624263900908ba210443c8429016a057432d8e3d0cea036c1b6809481a300048bd828a816b011c804801f00e2062443c884108523f9442784c710fa0dc4044885d07d60c5c0fb8ad318da0ccc19b83cd0fdd0226509801f03120fa2038c047201201c203ac01d113901c634986bc808f011c4308898808f010c422403f86860e2a015c45d15b6057c1db802a806f2b6c015caab04d22b92013c19f190232bc15f8cba804b2b74567826515590006000801f009e00940008075004e011c00f801903c600ac05b803f115615f41088037003e054c011842904ce237201fc001003e00ac05b8027004a001c1c3803f0afa02240dd813e807f007c01383ef00a20e1c000802b016e0064012800700ea011c3f789e1007e15e40cd81a50282173c0508dad01ea272201fc01f008e01d401383ef00aa000401580b703c600940f68029150500ae01381e3004a01d4023801f00560fbc7da800b007e01c40f6403f804e00fc1c380250056078c003857d03761be201fc047004e01d4000802b03c60064455857d03fe173c01f402b804e0064012800700ea011c00f805107de002c01580890fde028449183231149028675a85bf0361022617280591d6900ae0f18019003e22ac0a9837b0046099c4524025800201d40138047003e0d8c4558025014200640f1802b016a008c45286130b7e0c540448266816b00ac0138075000200941b180a103c6006401fc01f00461be401f866312be251419088a48057009c02380750002007c1b180a103c602dc05a8a85208a00aa05ac3631156007c0118269034e2f841708eb501110286027801e812322344a780b5108102361b1828f115500fe1348c8e804b011c03a8363115615f4012801e8003007c07f8001004b173c1504001808e2dd401f801f01fe00941b18211000a009c00080591d6a0fbc1c3808d050601540188075008e024401780a1056e00a454d8a3119960b645048b4e8143067c1fe82bf1711024601f801f01fe00941b18211000a009c00080591d6a0fbc1c3808d0506015401880750486024415b819f19961792048c027004a000400f803f00b23ad407f82a106c60d7c14183870062011c0148423061a11f419d802d0a2e2adc55c8d56804b3d041c580d10122011c03a801f06d62e0c01f800116ea08ac3098fa50b7e0c541218d4f046a2dec5b6858b01be09cc16680a10049037e00f823505760c0c10d86ff0e320cac19682670cde0b847bc40a19ef219bc1698a99150a257c53b800b00b6113c1ea840b134a) (ReplayFast.packedGroup 6 0x1f2a015c00507ce012c0378385007a035c67b81171b3a00ac0e0401580862a62009c0050af20b8400988ab156a01a42ea82a1039200543fa8030802b00140268035002a381a01ac2ed03f1005600282e1002622ac2ea8579054201340308015032a0ddc1bc80a518923fbc01a80190df21af4028c5e5010602c4501404d800a0b8400988ab0baa15e4150825f08ea11cc07f4035816a0132009c03505c2004c1e7800503e631dc0f882970726043c89b818b04661f8a01ac0050af20b8401a805100762bbc4ee80550ba217ac1d7917b019a026c23981df1fdd015600282e113ba15e401a805100c6187402b80550c6e0a846bd811d003242ea02bc39908320a8202ac0050af200d4031861d05c22774028803b054235ec00c912680a30014230828903e617540314035800a0b84577805113ba0a2403080fb052e00d477d8c1d027a11c463b80550c1216bc2c785b100ae062c119904f06b9015607d8613049608c4300835c806b001402885ad0c26180417080fb00c2153c2a485790c4e00d431e80b51fde092c11883cf118e248c209809301e22efc4d040358b5a15e42a785490402152c88084710d0900c6002838a805f0d3c0528307023100b600282c3012900961ad895a801f003c33f4021800a008a007c005001e16fc18980c3020216d40108d91076a080400287cb00b6027c0cb82d48043001400785bf0626030c0328021000a16fc00783130f9616d4061803b004a0be415881130c21009600280650186036426b81468043206c85d400f8c2200142da85bf051a15b42ed83b8801b00142b64007851a00160038005001a007c02c836305ca0c9418f805500023ad44178245005a01ac0494007800a00342be8363000e06ec00f8059063e01541988026801b007c002800d071a1852006c00506c600340104005803e0014007802f00320342002c00f000a0d8c01a80251f6a0282012c00f005e015400c802512f23604814833d05ae2b3c07a4025801e001401a802f00aa0d8c01885eb0bde033c37c8075004a07b402f837506c6001c01a800f020a05740ac86650722017410f856280eb0064002805506c6105c1b784190616024c0168fd100d704b45fa405d805e0d8c24d849909f6017407d80da806b1a3c2a884610a86003c002802f00620064067803509de13d419d833503460e4403a805f00d605f421680b880eb001402a8363073207a408a89fa80d71fbc6e1830113c100d62a1800f000a033c7f2868f08c200bc01880350662187c15a80b900d60a2c0128087081e0242035c00500621be400c805500d6139c03a8417061603e4049802d025a2b0203ac02f00aa25e4570831b1ed501ae0178d7b01e900d600780050d1e1184017805506c60d5c1c380a91ece2e8c07280c6801f00bc1b1800700aa01d4035803b1af2298c00785430a9601dc1c382f2801f01ac03a83631af2051416e8d7706de0e5401d91270236022c0478401014e14fc07d8a2d019e0564097804900f6003c01a40a780ea0d8c03582dd1aee35e40a283950076449c08d808b011e1454017800700aa04141208fa31b01023e28a8363000e015427880ef1df611d411e408b805e015404584f302960392045c3b5098a0d8c003829b042d01ae03a8363000e022c00085ef0bd601ac10080c1000210642088363067a037419d818080d700042f780cf00aa0d8c018816104e2023c1c3806a811f00c437c80010832105c057805506c60d640d486df0da61d4404788ef08f202b4255905f119602e2047c093005a1f52045c02f00aa0d8c4bc808f02aa309c15f8fdb0c3e022c050cfa30c85022e02a80c906c600bc4bc8055057e3f6c19d833d072201d40038031098a1c7405381e5011601ec05082590f0209fa053c52703ae0f3203ac02f0fde0a2c02a8363006200042f585ef019e029c02f814500ea09c4191835c80bf00bc3f7828b00aa0b2402f816a814f00bc14580010bde17ac01280a700aa039c164833d0676017c20780871d6a3ecc01640e7805e0a2c00085ef019e17ac3f7805506c600c40a2807504e20c9c18c80b900522a6206ec0ad0001033e1b1800706f206ea048c177005901ee087839080bf0d8c7db8075222500be00f802f15de00bc1b181e700be0ce4060407586c6001c03a405f805e00042ea8363000e017c2f78005028a01d61da84c501d5017e01783410002175402f845d0a2a01d4293838080eb00bc1b18075003228440bd4075805e000402f851506660e4419c8363063e0d0419f80550062079403a847500f613c420e407b805e00041a0851508ba17541c040758a2a117418580ef081d017e19c802f06c60c7c02f80550062051432280190502033a02fc34100020d8c00383330bde039a017c02f00b201d402f800506c6001c02a833906660cfc03d82c9028a11741da8473098a18e438e823a81073a7c4d0405f80aa0d8c19c8341005e191482e805f08ba01d41648aa708e60e0203ac2d10c2100d600c836300620d6413880b906ba063410780ab06e22a6a017c0dd06c6007c1af80e906720ccc02a8031072200d4013838d07b2183418380f702063f94877830507ba0aa407e802900ea02440178082820700c41778cff03c903de00f801914220c12074c0dd003e0ce402a867f071a009a06ec33901b9013e027889e80ff35b4146407983a2))) (q (q (ReplayFast.packedGroup 6 0xc41ba837706f2010c49c88a512320ab44a2894d12aa258432984330e59002601883790016000c00680050802012401181ef0d9a002400989070491004e005803106ee0de41b580050032244c37c808315320074546401180620de40068003003e001c00882cf05c6184479b8a2d04ba071c3034011883e003613b800b002e00440098077015e001400c801f004209c404186f900ae017c0e98031021e0dac1ba800d004a0152009c011000620ec0e1401180ee000c0f7800500021f1c20c84111ede105c02d8b3b0022004c31a80010bd6065c1238af30c0634ea009c0031d6a1f1a008c00b000a000c00080770022018c1b58f6f00361004057801900260bec02481231226020c37c8a99004b142409c4013800a000c3e3805b0002104420c841716763dbc0f780130f2618dc2488493008a08f2009c00100ee0014200800b00920052008c0050006000420084171ede104420c800b05d6137c0188345068e012422b81c50d020052006c05702de0162001c003001706fc00240038026000c00f803100160c240008aef0142028c02682f8800700c40058309000a006400f807500d200341a180b30066000400180110a2a050c17b401d826a259a00bc7410009002e0028019003e00c41ba800b011622944a28319002601ec00f8343002d004e00f8035001a027c1714005800a007c0188013012a0d0c1a28347014200d403a8d7b0001004e05d802d0026003401d8090800b007400f80290aee08340128003032a176c0388005003e00a400e8313004a0b3c0b4841e80530094002801d005200bc0158085000602ca017c01d000a00a4000802b803e01fc33f802b0b020222014c01d03860012012c01d000a070c0368005003a070c014805b03de009405f81e5000e0f5c00085eb016900a604c801e800b00a400e80050f8e009c0008085003e0b9402d82cf045e02a405f80a703ca40f4071804700a21be2002c01d003e00142c083e1000e007400f80050b020834001802906a23d5c1f08d9d00b60b3c1dc8125055626cc04781e501c601cc1b5802f010d0016014801d003e0014037802700ee00c4043836b06ee0dd40174005800e00141f0831322f600842db80c50cda22744ec895f153203cc53b4015802a1be2014c01f003a01848bd802900c2000400f82cf071e16044d9820d000600ae0ca80068053007c02d806122f6000400e82cf071e024c0f0809b000e01047f7820d0a82065200ec05b003a007c014809d070900a600e806f005200c401b837706ea007401e8379003e00ac03382cd1d6a008435e85e50106034c17f804e805700dc0f7801f006200a4010805700a602041bb802b007d014e01082050b02002c1698004807f16c430686030042007c04b804e80571a4427e84ed03de15fc395816280530074000841900622bbc20b857d1ede00dc1bb837503de007c0f2838501c602740498029025603b4269868105d601aa014c385013a106420b8f6f01c610442be85eb005213cc03382cd05d20442014c385013a07bc015817509f20d1c2d88029183a0bea01bc079003b00c41bc801d00c200c41bc801d003e008c1bb8037007e017402982ad0312020a029c023004e007c03280530332010c2848189027a28dc54f8d8d179629da029c203040a07bc00f895f00a60b8475a40658cd21be4011801f016206640218509027a363433485e50d4606dc22a8a7880bb016c01b803106ee0dd40138379003a007c4d08a3314c2256c06980b116ea2d0c5b9857f06060fd45b68fff0179014e17d81a101da3bb404081510532029201fc05b1da600c201bc02300b600c41bb837903ca007c35e8189008d00be01b86bc803b000400e802f10761af2017c01d003e021c018837706ea009c003836b005e00dc57985bf0356183201bc021000e094c2f280830172034c0de86e90e160a7c1818b7304ea32b2017c01f062a185200ec01f00b6076c0038615003a00bc18a805280530614877817d0b35009e01380310686001a013c0230002007c0188343068a0d1c01b80ad081e041a012c02305d60ba400f867f03fa0094167801f00620d0c046402580460bac75a4023803e008c049800b007e00840128029004e0194043805d05a60aec1708cdc800b0014093407f800a01fa05fc005023d00de00280368177001406f4069800a01a2056c00519a902a60028120814f001408440a5800a035a050c0050511026e00280be8133001405d4095800a032a048c0050131023e00286be811700142144087800a34da03ec005177d01ee0028c7680ef00148224075800a22aa039c0051c0d01ae002807c80cf00141aa4063800a0d3201fc00501263d0401f4027807e007c18f82e5004e4404322854b07d100fe002801f06be234c105806703ce02fa011c03f0046002a01fc00500c600fc1464023800a007c0318023004a00a4032835b03de01ac06a83d905460f4c2a181dd00e634da035c01f05c20172032c27500ca2dcc16282c7168e0b845c2406584ea0b341058b8505be2d1a012c025149d018e002801f06be000418f81ad0a2a278c23f861b0016368c085405f81c2007a02ec00517c9016e002839280b32cdc1358b2680af323c1358cb880ab298448783211531005e002801700260b0a027cbb504d62eb2026c01305ed012e1fa83c2803b00740274035800a) (ReplayFast.packedGroup 3 0x4c13880830172053c18e832113b23cdc542840314ed004e31e800e800f0024000800d000d00460058003001a009c00f84fd09fe0d3c03340098016000c0068027001213f427f81c900cd00260058003000a004c00885eb00620de4200804903de00247df80390029004e008800b00060034013801f059e08bc053841c801300c41bc800b0006003400284010092008c00885eb0afa009c0f78019003e002420e80a70a2a0da40498015152216fc1238eb50c26012c31385f700262a2c055801700fa243a00bc00b00620dd41bb8379000a006449c88a5128225744a5872d1232194c2194013800a006400580931522)) (q (ReplayFast.packedGroup 2 0x1c1a583490022002400083790006003401181ef003e001437c800f0026160428b84570492176c3084005800a0024000800b00620dd41bb836b000600340118019003e1edc0438015150626844878055016e004c7198138802b007c002800d00120004018800b06ee000c043837506f20dac01180190086) (ReplayFast.packedGroup 0 0x310016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26313 : (runProg 6 (evenMask 217) (s26313,get4 s26313 0) p26313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  intro h16 h24 h62 h64 h78 h87 h88 h92 h93 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26313 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,Z5488,Z922,Z922⟩,⟨Z1943,(R Z7249 u92 92),Z1943,Z1943⟩,(R u120 Z2818 120)⟩,⟨⟨Z184,Z4848,Z184,Z184⟩,⟨Z1138,(R (R Z5826 u62 62) u126 126),Z1138,Z1138⟩,⟨(R u43 Z2212 43),(R (R Z7507 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R Z375 u16 16),Z5039,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1361,(R Z6564 u92 92),Z1361,Z1361⟩,(R u109 Z2327 109),Z3506⟩,⟨⟨Z596,Z5235,Z596,Z596⟩,⟨(R u93 Z1610 93),(R (R Z6978 u24 24) u88 88),(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u113 Z2557 113),Z3845⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4688 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z983 u87 87),(R (R (R Z5557 u62 62) u87 87) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1993 u104 104),(R (R (R Z7320 u16 16) u24 24) u88 88),(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u65 Z227 65),(R Z4909 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1173 u24 24),Z5956,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u107 Z2237 107),(R Z7599 u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3262 u128 128)⟩,⟨⟨Z455,(R Z5075 u78 78),Z455,Z455⟩,⟨Z1423,(R (R Z6794 u24 24) u88 88),Z1423,Z1423⟩,(R u109 (R u107 Z2409 107) 109),Z3601⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5305 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1754,(R Z7060 u16 16),Z1754,Z1754⟩,(R Z2649 u56 56),Z3988⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4763 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1018,(R (R Z5623 u62 62) u126 126),Z1018,Z1018⟩,⟨Z2048,(R (R Z7360 u16 16) u92 92),Z2048,Z2048⟩,(R Z2993 u126 126)⟩,⟨⟨Z286,Z4946,Z286,Z286⟩,⟨Z1311,Z6228,Z1311,Z1311⟩,⟨(R u107 Z2269 107),(R (R Z7655 u24 24) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3388⟩,⟨⟨(R Z506 u78 78),(R Z5133 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1501 93),(R Z6885 u16 16),(R u93 Z1501 93),(R u93 Z1501 93)⟩,(R u113 Z2507 113),Z3675⟩,⟨⟨Z755,Z5384,Z755,Z755⟩,⟨(R u107 Z1819 107),(R Z7173 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u120 Z2673 120),Z4120⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4801,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R (R Z5700 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7431 u24 24) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z331,Z4985,Z331,Z331⟩,⟨Z1327,(R (R Z6452 u24 24) u88 88),Z1327,Z1327⟩,⟨(R u45 Z2309 45),(R (R Z7735 u92 92) u104 104),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3458⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1545 u32 32) u62 62),(R Z6928 u16 16),(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,(R u49 Z2525 49),Z3760⟩,⟨⟨(R u96 Z822 96),(R (R (R Z5429 u62 62) u87 87) u126 126),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1873,(R (R Z7215 u24 24) u88 88),Z1873,Z1873⟩,Z2731,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4592,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z930,Z5494,Z930,Z930⟩,⟨Z1962,(R Z7255 u92 92),Z1962,Z1962⟩,(R u120 Z2867 120)⟩,⟨⟨Z188,(R (R Z4874 u62 62) u126 126),Z188,Z188⟩,⟨(R Z1143 u88 88),(R (R Z5841 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z2224 43),(R Z7533 u104 104),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z380,(R (R Z5045 u62 62) u126 126),Z380,Z380⟩,⟨Z1397,Z6724,Z1397,Z1397⟩,(R u45 Z2333 45),Z3524⟩,⟨⟨Z609,Z5246,Z609,Z609⟩,⟨(R u96 (R (R Z1672 u88 88) u92 92) 96),Z6990,(R u96 (R (R Z1672 u88 88) u92 92) 96),(R u96 (R (R Z1672 u88 88) u92 92) 96)⟩,(R u49 Z2579 49),Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4724 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z988 u87 87),(R Z5569 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2006,(R (R (R (R Z7333 u16 16) u24 24) u88 88) u92 92),Z2006,Z2006⟩,Z2960⟩,⟨⟨(R u65 Z237 65),Z4921,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1279 u29 29),Z6052,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2241 107),(R (R Z7636 u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3322⟩,⟨⟨Z472,(R Z5095 u78 78),Z472,Z472⟩,⟨Z1433,(R (R Z6818 u24 24) u88 88),Z1433,Z1433⟩,Z2435,Z3620⟩,⟨⟨(R Z692 u16 16),(R (R Z5325 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1769,Z7086,Z1769,Z1769⟩,(R Z2653 u56 56),Z4032⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4769,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5636 u62 62) u126 126),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2054,(R Z7390 u16 16),Z2054,Z2054⟩,(R Z2997 u126 126)⟩,⟨⟨Z296,Z4958,Z296,Z296⟩,⟨Z1315,(R (R Z6256 u16 16) u92 92),Z1315,Z1315⟩,⟨(R u107 Z2273 107),(R (R Z7663 u24 24) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3412⟩,⟨⟨(R Z510 u78 78),(R Z5157 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1506 93),Z6906,(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u113 Z2511 113),Z3688⟩,⟨⟨Z772,(R (R Z5395 u62 62) u126 126),Z772,Z772⟩,⟨Z1837,(R Z7179 u16 16),Z1837,Z1837⟩,(R u49 Z2682 49),(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z160,Z4810,Z160,Z160⟩,⟨Z1103,(R (R Z5794 u62 62) u126 126),Z1103,Z1103⟩,⟨Z2176,Z7442,Z2176,Z2176⟩,Z3052⟩,⟨⟨(R Z347 u87 87),Z4993,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1341,(R (R Z6466 u24 24) u88 88),Z1341,Z1341⟩,⟨(R u109 Z2314 109),Z7773,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3464⟩,⟨⟨Z559,Z5203,Z559,Z559⟩,⟨(R u96 Z1556 96),Z6943,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u49 Z2529 49),Z3793⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5447,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1885 u104 104),(R (R Z7229 u24 24) u88 88),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R (R Z2760 u56 56) u62 62),(R (R Z4362 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4616 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,(R (R Z5506 u62 62) u126 126),Z934,Z934⟩,⟨Z1979,Z7276,Z1979,Z1979⟩,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z192,(R (R Z4881 u62 62) u126 126),Z192,Z192⟩,⟨Z1159,Z5854,Z1159,Z1159⟩,⟨(R u107 Z2228 107),(R (R Z7569 u24 24) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5050,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1409 u92 92),(R (R Z6752 u24 24) u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2356 109),Z3564⟩,⟨⟨(R Z615 u92 92),(R (R Z5283 u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),Z7002,(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128)⟩,(R u113 Z2604 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4734,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,(R Z5578 u87 87),Z993,Z993⟩,⟨Z2021,(R (R (R (R Z7337 u16 16) u24 24) u88 88) u104 104),Z2021,Z2021⟩,(R Z2971 u62 62)⟩,⟨⟨Z261,Z4928,Z261,Z261⟩,⟨(R u93 Z1287 93),Z6084,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2245 43),(R (R (R Z7643 u24 24) u88 88) u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3339⟩,⟨⟨Z484,(R (R Z5107 u78 78) u87 87),Z484,Z484⟩,⟨(R u93 Z1493 93),(R (R Z6822 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2484 u128 128),Z3637⟩,⟨⟨Z696,(R Z5339 u87 87),Z696,Z696⟩,⟨Z1779,(R (R Z7109 u24 24) u88 88),Z1779,Z1779⟩,(R u120 Z2661 120),(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4781,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5650 u62 62) u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2062,(R (R Z7411 u24 24) u88 88),Z2062,Z2062⟩,(R u43 Z3009 43)⟩,⟨⟨Z300,Z4963,Z300,Z300⟩,⟨Z1319,Z6308,Z1319,Z1319⟩,⟨(R u107 Z2277 107),(R (R Z7683 u24 24) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3433⟩,⟨⟨(R u43 Z522 43),(R Z5169 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1515 93),Z6914,(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u113 Z2515 113),Z3710⟩,⟨⟨Z776,Z5402,Z776,Z776⟩,⟨Z1849,(R (R Z7190 u24 24) u88 88),Z1849,Z1849⟩,(R u113 Z2712 113),(R (R (R Z4184 u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨Z164,(R Z4821 u87 87),Z164,Z164⟩,⟨Z1113,Z5802,Z1113,Z1113⟩,⟨Z2197,(R Z7451 u92 92),Z2197,Z2197⟩,Z3067⟩,⟨⟨(R Z351 u87 87),Z5024,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1351,(R (R Z6478 u24 24) u88 88),Z1351,Z1351⟩,(R u109 Z2319 109),Z3491⟩,⟨⟨(R Z586 u16 16),Z5210,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1591,(R (R Z6959 u24 24) u88 88),Z1591,Z1591⟩,(R u113 Z2549 113),Z3800⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5474,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1889 u104 104),(R (R Z7234 u24 24) u88 88),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u120 Z2773 120),(R Z4388 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4644 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z959,(R Z5518 u87 87),Z959,Z959⟩,⟨Z1989,(R (R Z7297 u16 16) u92 92),Z1989,Z1989⟩,(R u49 Z2902 49)⟩,⟨⟨(R u1 Z206 1),(R (R Z4896 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1164,(R (R Z5866 u62 62) u126 126),Z1164,Z1164⟩,⟨(R u107 Z2233 107),(R (R Z7573 u24 24) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3237⟩,⟨⟨(R u1 Z414 1),(R Z5061 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1416,(R (R Z6781 u24 24) u88 88),Z1416,Z1416⟩,(R u45 (R u43 Z2383 43) 45),Z3585⟩,⟨⟨(R u45 Z622 45),Z5295,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7029,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2616 113),Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4749 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1003,Z1003⟩,⟨(R Z2043 u104 104),(R (R (R Z7341 u16 16) u24 24) u88 88),(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z2986⟩,⟨⟨Z268,Z4934,Z268,Z268⟩,⟨Z1307,Z6096,Z1307,Z1307⟩,⟨(R u43 Z2249 43),(R (R (R Z7648 u24 24) u88 88) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3359⟩,⟨⟨Z499,(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),Z499,Z499⟩,⟨(R u93 Z1497 93),(R Z6839 u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2491 49),Z3653⟩,⟨⟨(R Z747 u16 16),Z5354,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,(R Z7139 u104 104),Z1784,Z1784⟩,(R u120 Z2667 120),(R Z4068 u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4793,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R (R Z5685 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2075 u56 56),(R (R Z7426 u24 24) u88 88),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R u107 Z3033 107)⟩,⟨⟨Z320,(R (R (R Z4977 u62 62) u87 87) u126 126),Z320,Z320⟩,⟨Z1323,(R (R Z6356 u24 24) u88 88),Z1323,Z1323⟩,⟨(R u45 Z2301 45),(R Z7695 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3439⟩,⟨⟨(R u107 Z545 107),(R Z5182 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1519,(R Z6921 u16 16),Z1519,Z1519⟩,(R u113 Z2519 113),Z3719⟩,⟨⟨Z812,(R (R Z5415 u62 62) u126 126),Z812,Z812⟩,⟨Z1856,Z7194,Z1856,Z1856⟩,(R u113 Z2719 113),(R (R Z4246 u62 62) u126 126)⟩⟩,⟨⟨⟨Z175,Z4833,Z175,Z175⟩,⟨Z1128,(R (R Z5816 u62 62) u126 126),Z1128,Z1128⟩,⟨Z2203,Z7492,Z2203,Z2203⟩,Z3080⟩,⟨⟨Z357,Z5031,Z357,Z357⟩,⟨(R Z1355 u92 92),(R (R Z6488 u24 24) u88 88),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u109 Z2323 109),Z3498⟩,⟨⟨(R Z590 u16 16),Z5221,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u96 (R u93 Z1602 93) 96),(R (R Z6974 u24 24) u88 88),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,(R u113 Z2553 113),Z3823⟩,⟨⟨Z904,Z5482,Z904,Z904⟩,⟨(R u109 Z1925 109),Z7239,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2807,(R (R (R Z4416 u62 62) u87 87) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4506 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z923,Z5489,Z923,Z923⟩,⟨Z1955,(R Z7252 u92 92),Z1955,Z1955⟩,(R u120 Z2819 120)⟩,⟨⟨Z185,Z4868,Z185,Z185⟩,⟨Z1139,(R (R Z5830 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u43 Z2213 43),(R Z7526 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3102 u92 92)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5040 u62 62) u126 126),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1362,(R (R Z6719 u24 24) u88 88),Z1362,Z1362⟩,(R u109 Z2328 109),Z3517⟩,⟨⟨Z602,Z5239,Z602,Z602⟩,⟨(R u93 Z1611 93),(R (R Z6979 u24 24) u88 88),(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u113 Z2558 113),Z3847⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4702 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z984 u87 87),(R Z5560 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1995 u104 104),(R Z7323 u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z231 65),(R Z4913 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1254,(R (R Z5984 u24 24) u88 88),Z1254,Z1254⟩,⟨(R u107 Z2238 107),Z7602,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u64 Z3270 64)⟩,⟨⟨Z459,(R (R (R Z5086 u62 62) u78 78) u126 126),Z459,Z459⟩,⟨Z1427,Z6797,Z1427,Z1427⟩,(R u109 (R u107 Z2419 107) 109),Z3602⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5306,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1755,(R Z7065 u16 16),Z1755,Z1755⟩,(R Z2650 u56 56),(R Z3996 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4765 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1019,Z5624,Z1019,Z1019⟩,⟨Z2050,(R Z7366 u16 16),Z2050,Z2050⟩,(R Z2994 u126 126)⟩,⟨⟨Z289,Z4947,Z289,Z289⟩,⟨Z1312,(R Z6236 u16 16),Z1312,Z1312⟩,⟨(R u107 Z2270 107),(R (R Z7656 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3392⟩,⟨⟨(R Z507 u78 78),(R Z5135 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1503 93),(R (R Z6889 u24 24) u88 88),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2508 113),Z3680⟩,⟨⟨Z758,Z5385,Z758,Z758⟩,⟨(R u107 Z1827 107),(R (R (R Z7176 u16 16) u24 24) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2674,(R Z4124 u78 78)⟩⟩,⟨⟨⟨Z141,Z4804,Z141,Z141⟩,⟨Z1100,Z5701,Z1100,Z1100⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7432 u24 24) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3044 107)⟩,⟨⟨Z333,Z4986,Z333,Z333⟩,⟨Z1333,(R (R (R Z6456 u24 24) u88 88) u92 92),Z1333,Z1333⟩,⟨(R u45 Z2310 45),(R Z7736 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3460⟩,⟨⟨(R u107 Z556 107),(R Z5194 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 (R u93 Z1546 93) 96),(R (R Z6934 u24 24) u88 88),(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,(R u49 Z2526 49),Z3761⟩,⟨⟨(R u96 Z823 96),(R Z5430 u87 87),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z1879,Z7223,Z1879,Z1879⟩,Z2734,(R (R Z4306 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z931,Z5496,Z931,Z931⟩,⟨Z1964,Z7263,Z1964,Z1964⟩,(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩,⟨⟨Z189,Z4875,Z189,Z189⟩,⟨(R Z1144 u88 88),(R (R Z5845 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2225 43),Z7536,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z381,Z5046,Z381,Z381⟩,⟨Z1400,(R Z6725 u104 104),Z1400,Z1400⟩,(R u45 Z2334 45),Z3540⟩,⟨⟨(R Z612 u92 92),(R (R Z5256 u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(R Z6992 u92 92),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128)⟩,(R u49 Z2588 49),Z3860⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4730 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,(R (R (R Z5570 u62 62) u87 87) u126 126),Z989,Z989⟩,⟨Z2017,(R (R (R Z7334 u16 16) u24 24) u88 88),Z2017,Z2017⟩,Z2962⟩,⟨⟨(R u65 Z239 65),Z4922,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1281 93),(R (R Z6054 u24 24) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2242,(R (R Z7638 u24 24) u88 88),Z2242,Z2242⟩,Z3324⟩,⟨⟨Z475,(R Z5099 u78 78),Z475,Z475⟩,⟨(R Z1434 u32 32),(R (R (R Z6819 u24 24) u88 88) u92 92),(R Z1434 u32 32),(R Z1434 u32 32)⟩,(R Z2457 u16 16),Z3632⟩,⟨⟨(R Z693 u16 16),(R Z5328 u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1774,Z7087,Z1774,Z1774⟩,(R Z2654 u56 56),(R (R Z4042 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4770 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5641 u62 62) u126 126),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2056,(R (R Z7399 u24 24) u88 88),Z2056,Z2056⟩,(R Z2998 u126 126)⟩,⟨⟨(R Z297 u78 78),Z4959,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1316,Z6300,Z1316,Z1316⟩,⟨(R u107 Z2274 107),(R (R Z7665 u24 24) u88 88),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3417⟩,⟨⟨(R Z511 u78 78),(R Z5160 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1507 93),(R Z6907 u92 92),(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u113 Z2512 113),Z3690⟩,⟨⟨Z773,Z5396,Z773,Z773⟩,⟨Z1838,(R Z7180 u16 16),Z1838,Z1838⟩,(R u49 Z2688 49),(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z161,(R (R Z4811 u62 62) u126 126),Z161,Z161⟩,⟨Z1104,Z5797,Z1104,Z1104⟩,⟨Z2177,(R Z7444 u92 92),Z2177,Z2177⟩,(R u64 Z3053 64)⟩,⟨⟨Z348,Z4994,Z348,Z348⟩,⟨Z1342,(R (R Z6468 u24 24) u88 88),Z1342,Z1342⟩,⟨(R u109 Z2315 109),Z7777,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3465⟩,⟨⟨Z565,(R (R Z5206 u62 62) u126 126),Z565,Z565⟩,⟨Z1572,Z6944,Z1572,Z1572⟩,(R u49 Z2530 49),Z3794⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5448,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1886 u104 104),(R (R Z7230 u24 24) u88 88),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u120 Z2763 120),(R (R Z4364 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4618,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,(R (R Z5508 u62 62) u126 126),Z936,Z936⟩,⟨Z1986,Z7288,Z1986,Z1986⟩,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z193,Z4886,Z193,Z193⟩,⟨Z1160,(R (R Z5855 u62 62) u126 126),Z1160,Z1160⟩,⟨(R u107 Z2229 107),(R (R Z7570 u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3211⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5054 u62 62) u126 126),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1410 u92 92),(R Z6754 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2357 109),Z3572⟩,⟨⟨(R Z616 u92 92),Z5284,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),Z7007,(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128)⟩,(R u113 Z2605 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4743,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,(R (R (R Z5579 u62 62) u87 87) u126 126),Z997,Z997⟩,⟨Z2022,(R (R (R Z7338 u16 16) u24 24) u88 88),Z2022,Z2022⟩,Z2975⟩,⟨⟨Z262,Z4929,Z262,Z262⟩,⟨Z1290,Z6088,Z1290,Z1290⟩,⟨(R u43 Z2246 43),(R (R (R Z7644 u24 24) u88 88) u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3351⟩,⟨⟨Z488,(R (R Z5108 u78 78) u87 87),Z488,Z488⟩,⟨(R u93 Z1494 93),(R (R (R Z6823 u24 24) u88 88) u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2485 u104 104) u128 128),Z3639⟩,⟨⟨(R Z697 u16 16),Z5347,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1780,(R (R (R Z7112 u24 24) u88 88) u104 104),Z1780,Z1780⟩,Z2663,Z4054⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4782 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,(R (R Z5652 u62 62) u126 126),Z1042,Z1042⟩,⟨Z2064,(R (R Z7423 u24 24) u88 88),Z2064,Z2064⟩,(R u43 Z3018 43)⟩,⟨⟨Z308,(R (R Z4964 u62 62) u126 126),Z308,Z308⟩,⟨Z1320,(R Z6312 u92 92),Z1320,Z1320⟩,⟨(R u107 Z2278 107),(R (R Z7685 u24 24) u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3434⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5170 u62 62) u78 78) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1516 93),Z6915,(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u113 Z2516 113),Z3712⟩,⟨⟨Z808,(R (R Z5406 u62 62) u126 126),Z808,Z808⟩,⟨Z1850,Z7191,Z1850,Z1850⟩,(R u113 Z2713 113),(R Z4188 u78 78)⟩⟩,⟨⟨⟨Z165,(R Z4823 u87 87),Z165,Z165⟩,⟨Z1114,(R (R Z5805 u62 62) u126 126),Z1114,Z1114⟩,⟨Z2200,Z7456,Z2200,Z2200⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z352 u87 87),Z5026,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1352,(R (R Z6480 u24 24) u88 88),Z1352,Z1352⟩,(R u109 Z2320 109),Z3493⟩,⟨⟨(R Z587 u16 16),Z5215,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1592,(R (R Z6971 u24 24) u88 88),Z1592,Z1592⟩,(R u113 Z2550 113),Z3810⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5476,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1892 45),(R (R Z7235 u24 24) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2776 120),(R Z4392 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4648,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z960,(R (R (R Z5519 u62 62) u87 87) u126 126),Z960,Z960⟩,⟨(R Z1990 u104 104),(R Z7305 u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z221 65),Z4897,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1166,Z5867,Z1166,Z1166⟩,⟨(R u107 Z2234 107),(R (R Z7574 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z5070 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1417,(R Z6783 u92 92),Z1417,Z1417⟩,(R u45 (R u43 Z2393 43) 45),Z3587⟩,⟨⟨(R u109 Z657 109),(R (R Z5296 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7041 u24 24) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2617 113),Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4753 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,Z5592,Z1004,Z1004⟩,⟨(R Z2044 u104 104),(R (R Z7343 u16 16) u92 92),(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z2987⟩,⟨⟨Z270,(R (R Z4935 u62 62) u126 126),Z270,Z270⟩,⟨Z1308,(R (R Z6124 u24 24) u88 88),Z1308,Z1308⟩,⟨(R u43 Z2250 43),(R (R (R Z7650 u24 24) u88 88) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3375⟩,⟨⟨Z500,(R (R Z5114 u78 78) u87 87),Z500,Z500⟩,⟨(R u93 Z1498 93),(R Z6843 u92 92),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2495 49),Z3654⟩,⟨⟨(R Z748 u16 16),Z5358,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),Z7142,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2669,Z4104⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),(R (R Z5691 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7428 u24 24) u88 88) u104 104),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3035 107)⟩,⟨⟨Z323,Z4982,Z323,Z323⟩,⟨Z1324,(R (R Z6402 u24 24) u88 88),Z1324,Z1324⟩,⟨(R u45 Z2306 45),Z7703,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3451⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1536,(R (R Z6922 u16 16) u92 92),Z1536,Z1536⟩,(R u113 Z2521 113),Z3756⟩,⟨⟨(R u96 Z813 96),(R (R Z5417 u62 62) u126 126),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1858,Z7199,Z1858,Z1858⟩,(R u113 Z2720 113),(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨Z176,(R (R Z4836 u62 62) u126 126),Z176,Z176⟩,⟨Z1129,Z5818,Z1129,Z1129⟩,⟨Z2204,(R (R (R Z7502 u24 24) u88 88) u92 92),Z2204,Z2204⟩,Z3092⟩,⟨⟨Z360,Z5033,Z360,Z360⟩,⟨(R Z1356 u92 92),(R Z6496 u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u109 Z2324 109),Z3500⟩,⟨⟨(R Z591 u16 16),(R Z5230 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u96 Z1604 96),(R (R Z6975 u24 24) u88 88),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2554 113),Z3825⟩,⟨⟨Z905,Z5485,Z905,Z905⟩,⟨(R u109 Z1930 109),Z7244,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2809 u56 56),(R Z4420 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4508 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z5491,Z924,Z924⟩,⟨Z1956,(R Z7253 u92 92),Z1956,Z1956⟩,(R u120 Z2821 120)⟩,⟨⟨Z186,Z4870,Z186,Z186⟩,⟨Z1140,(R (R Z5835 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u43 Z2214 43),Z7531,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5042,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1383,(R Z6721 u92 92),Z1383,Z1383⟩,(R u45 Z2330 45),Z3519⟩,⟨⟨Z604,Z5244,Z604,Z604⟩,⟨(R u93 Z1614 93),(R (R Z6980 u24 24) u88 88),(R u93 Z1614 93),(R u93 Z1614 93)⟩,Z2575,Z3848⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4704 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z985 u87 87),(R Z5563 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2002,(R Z7328 u16 16),Z2002,Z2002⟩,Z2942⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1276 u29 29),Z6032,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u107 Z2239 107),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩,⟨⟨Z470,(R Z5090 u78 78),Z470,Z470⟩,⟨Z1428,Z6801,Z1428,Z1428⟩,(R u109 (R u107 Z2420 107) 109),Z3603⟩,⟨⟨Z679,(R (R Z5310 u62 62) u126 126),Z679,Z679⟩,⟨Z1756,(R (R Z7070 u24 24) u88 88),Z1756,Z1756⟩,(R Z2651 u56 56),Z4016⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,Z5626,Z1025,Z1025⟩,⟨Z2051,(R Z7368 u16 16),Z2051,Z2051⟩,(R Z2995 u126 126)⟩,⟨⟨(R Z294 u78 78),Z4949,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1313,(R (R (R Z6248 u16 16) u24 24) u88 88),Z1313,Z1313⟩,⟨(R u107 Z2271 107),(R (R Z7657 u24 24) u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3395⟩,⟨⟨(R Z508 u78 78),(R (R (R Z5136 u62 62) u78 78) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1504 93),(R Z6895 u104 104),(R u93 Z1504 93),(R u93 Z1504 93)⟩,(R u113 Z2509 113),Z3683⟩,⟨⟨Z764,(R (R Z5388 u62 62) u126 126),Z764,Z764⟩,⟨(R u107 Z1828 107),(R Z7177 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2678,(R (R Z4136 u78 78) u87 87)⟩⟩,⟨⟨⟨Z158,Z4806,Z158,Z158⟩,⟨Z1101,(R (R Z5705 u62 62) u126 126),Z1101,Z1101⟩,⟨Z2155,(R Z7434 u92 92),Z2155,Z2155⟩,(R u107 Z3045 107)⟩,⟨⟨Z335,Z4988,Z335,Z335⟩,⟨Z1338,(R (R Z6458 u24 24) u88 88),Z1338,Z1338⟩,⟨(R u45 Z2311 45),(R Z7739 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3462⟩,⟨⟨(R u107 Z557 107),Z5196,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u96 (R u93 Z1547 93) 96),Z6935,(R u96 (R u93 Z1547 93) 96),(R u96 (R u93 Z1547 93) 96)⟩,(R u49 Z2527 49),Z3763⟩,⟨⟨(R Z825 u78 78),(R (R Z5441 u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1883,(R (R Z7227 u24 24) u88 88),Z1883,Z1883⟩,(R (R Z2756 u56 56) u62 62),(R (R Z4308 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4600,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,(R (R Z5497 u62 62) u126 126),Z932,Z932⟩,⟨Z1965,(R Z7272 u104 104),Z1965,Z1965⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,⟨⟨Z190,Z4878,Z190,Z190⟩,⟨(R Z1145 u88 88),(R (R Z5850 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u107 Z2226 107),(R (R Z7567 u24 24) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z384,Z5048,Z384,Z384⟩,⟨(R Z1407 u92 92),(R (R Z6736 u24 24) u88 88),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u45 Z2336 45),Z3553⟩,⟨⟨Z613,Z5257,Z613,Z613⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),(R Z6996 u92 92),(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,(R u113 Z2602 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4732 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z991,(R Z5574 u87 87),Z991,Z991⟩,⟨Z2018,(R (R (R Z7335 u16 16) u24 24) u88 88),Z2018,Z2018⟩,(R Z2968 u62 62)⟩,⟨⟨Z244,(R Z4923 u87 87),Z244,Z244⟩,⟨Z1284,(R (R Z6056 u24 24) u88 88),Z1284,Z1284⟩,⟨(R u43 Z2243 43),(R (R Z7639 u24 24) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3326⟩,⟨⟨Z478,(R (R (R Z5100 u62 62) u78 78) u126 126),Z478,Z478⟩,⟨(R Z1435 u32 32),(R (R Z6820 u24 24) u88 88),(R Z1435 u32 32),(R Z1435 u32 32)⟩,(R (R Z2482 u104 104) u128 128),Z3633⟩,⟨⟨(R Z694 u16 16),(R Z5335 u87 87),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1775,(R (R Z7095 u24 24) u88 88),Z1775,Z1775⟩,(R u120 Z2659 120),(R (R Z4044 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4772,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1038 u88 88),Z5642,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2058,Z7406,Z2058,Z2058⟩,Z2999⟩,⟨⟨(R Z298 u78 78),Z4960,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1317,(R (R Z6302 u24 24) u88 88),Z1317,Z1317⟩,⟨(R u107 Z2275 107),(R (R Z7669 u24 24) u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3418⟩,⟨⟨Z512,(R (R (R Z5163 u62 62) u78 78) u126 126),Z512,Z512⟩,⟨(R u93 Z1513 93),Z6908,(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u113 Z2513 113),Z3707⟩,⟨⟨Z774,Z5398,Z774,Z774⟩,⟨Z1841,(R Z7181 u16 16),Z1841,Z1841⟩,(R u49 Z2694 49),(R Z4172 u78 78)⟩⟩,⟨⟨⟨Z162,Z4812,Z162,Z162⟩,⟨Z1105,Z5799,Z1105,Z1105⟩,⟨Z2178,(R Z7445 u92 92),Z2178,Z2178⟩,(R u64 Z3063 64)⟩,⟨⟨(R Z349 u87 87),(R (R Z5000 u62 62) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1343,(R (R (R Z6472 u24 24) u88 88) u104 104),Z1343,Z1343⟩,⟨(R u109 Z2316 109),(R Z7782 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3467⟩,⟨⟨Z573,Z5207,Z573,Z573⟩,⟨Z1589,(R (R Z6947 u24 24) u88 88),Z1589,Z1589⟩,(R u49 Z2531 49),Z3797⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5452 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1887,(R (R Z7231 u24 24) u88 88),Z1887,Z1887⟩,(R u120 Z2764 120),(R Z4372 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,(R Z5509 u87 87),Z941,Z941⟩,⟨Z1987,(R (R (R Z7295 u16 16) u24 24) u88 88),Z1987,Z1987⟩,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩,⟨⟨(R u1 Z195 1),(R (R Z4887 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1161,(R (R Z5860 u62 62) u126 126),Z1161,Z1161⟩,⟨(R u107 Z2230 107),(R (R Z7571 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u64 Z3218 64)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5055,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1411 u92 92),(R (R (R Z6767 u16 16) u24 24) u88 88),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2360 109),Z3575⟩,⟨⟨(R Z617 u92 92),Z5289,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7016 u104 104),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2613 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4745,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,(R Z5580 u87 87),Z998,Z998⟩,⟨Z2038,(R (R (R Z7339 u16 16) u24 24) u88 88),Z2038,Z2038⟩,Z2976⟩,⟨⟨Z263,Z4930,Z263,Z263⟩,⟨(R u93 Z1293 93),Z6092,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2247 43),(R (R (R (R Z7646 u24 24) u88 88) u92 92) u104 104),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3353⟩,⟨⟨Z489,(R (R Z5110 u78 78) u87 87),Z489,Z489⟩,⟨(R u93 Z1495 93),(R (R Z6824 u24 24) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2486 u104 104) u128 128),Z3641⟩,⟨⟨Z724,Z5349,Z724,Z724⟩,⟨Z1781,(R (R Z7114 u24 24) u88 88),Z1781,Z1781⟩,(R u120 Z2665 120),Z4056⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4783,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1065,Z5677,Z1065,Z1065⟩,⟨Z2067,(R (R (R Z7424 u24 24) u88 88) u92 92),Z2067,Z2067⟩,(R u107 Z3028 107)⟩,⟨⟨Z309,(R Z4967 u87 87),Z309,Z309⟩,⟨Z1321,Z6336,Z1321,Z1321⟩,⟨Z2294,(R Z7688 u92 92),Z2294,Z2294⟩,Z3436⟩,⟨⟨(R u43 Z532 43),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u93 Z1517 93),(R Z6919 u16 16),(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u113 Z2517 113),Z3715⟩,⟨⟨(R u96 Z809 96),(R (R Z5410 u62 62) u126 126),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1852,(R Z7192 u92 92),Z1852,Z1852⟩,(R u113 Z2714 113),Z4220⟩⟩,⟨⟨⟨Z172,(R (R (R Z4824 u62 62) u87 87) u126 126),Z172,Z172⟩,⟨Z1115,(R (R Z5809 u62 62) u126 126),Z1115,Z1115⟩,⟨Z2201,Z7459,Z2201,Z2201⟩,(R u64 Z3071 64)⟩,⟨⟨Z353,(R (R Z5027 u62 62) u126 126),Z353,Z353⟩,⟨Z1353,(R (R Z6484 u24 24) u88 88),Z1353,Z1353⟩,(R u109 Z2321 109),Z3495⟩,⟨⟨(R Z588 u16 16),Z5219,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u96 (R u93 Z1599 93) 96),(R (R (R Z6972 u24 24) u88 88) u92 92),(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,(R u113 Z2551 113),Z3813⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5478,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),(R (R Z7236 u24 24) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2785 u126 126),(R Z4404 u87 87)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4668 u62 62) u126 126),Z35,Z35⟩,⟨Z970,(R Z5520 u87 87),Z970,Z970⟩,⟨(R Z1991 u104 104),(R (R (R Z7308 u16 16) u24 24) u88 88),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z225 65),(R (R Z4901 u62 62) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,(R (R Z5868 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u107 Z2235 107),(R (R Z7576 u24 24) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1421,Z6784,Z1421,Z1421⟩,(R u45 (R u43 Z2394 43) 45),Z3598⟩,⟨⟨(R u109 Z659 109),(R (R Z5301 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1731,Z7051,Z1731,Z1731⟩,Z2626,Z3888⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4754 u78 78) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,(R (R Z5596 u62 62) u126 126),Z1005,Z1005⟩,⟨(R Z2046 u104 104),(R (R Z7353 u16 16) u92 92),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2988⟩,⟨⟨Z277,Z4936,Z277,Z277⟩,⟨Z1309,(R (R Z6186 u24 24) u88 88),Z1309,Z1309⟩,⟨(R u43 Z2251 43),(R (R Z7653 u24 24) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3378⟩,⟨⟨Z501,(R Z5115 u78 78),Z501,Z501⟩,⟨(R u93 Z1499 93),Z6849,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2496 49),Z3656⟩,⟨⟨(R Z749 u16 16),(R (R Z5361 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1815 107),Z7150,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u120 Z2671 120),(R (R Z4114 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4797 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1088 93),(R (R Z5696 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7429 u24 24) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3037 107)⟩,⟨⟨Z328,Z4983,Z328,Z328⟩,⟨Z1325,(R (R Z6404 u24 24) u88 88),Z1325,Z1325⟩,⟨(R u45 Z2307 45),Z7728,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3452⟩,⟨⟨(R u107 Z548 107),(R Z5186 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1540 u29 29) u32 32),(R Z6923 u16 16),(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,(R u49 Z2523 49),Z3758⟩,⟨⟨(R u96 Z820 96),(R Z5419 u87 87),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1859,Z7200,Z1859,Z1859⟩,(R u113 Z2725 113),Z4252⟩⟩,⟨⟨⟨Z178,Z4844,Z178,Z178⟩,⟨Z1130,Z5820,Z1130,Z1130⟩,⟨Z2205,(R (R Z7503 u24 24) u88 88),Z2205,Z2205⟩,(R Z3099 u128 128)⟩,⟨⟨Z366,(R (R Z5034 u62 62) u126 126),Z366,Z366⟩,⟨(R Z1359 u92 92),Z6520,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u109 Z2325 109),Z3501⟩,⟨⟨Z592,(R Z5232 u87 87),Z592,Z592⟩,⟨(R u96 Z1605 96),(R (R (R Z6976 u24 24) u88 88) u104 104),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2555 113),Z3830⟩,⟨⟨Z906,(R (R Z5486 u62 62) u126 126),Z906,Z906⟩,⟨(R u109 Z1931 109),Z7246,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2815 120),(R (R Z4462 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4512,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R (R Z5492 u62 62) u126 126),Z926,Z926⟩,⟨Z1959,(R Z7254 u92 92),Z1959,Z1959⟩,(R Z2839 u87 87)⟩,⟨⟨Z187,Z4873,Z187,Z187⟩,⟨(R Z1142 u88 88),(R (R Z5837 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u43 Z2223 43),Z7532,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5044,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1385,Z6722,Z1385,Z1385⟩,(R u45 Z2331 45),Z3521⟩,⟨⟨Z606,(R (R Z5245 u62 62) u126 126),Z606,Z606⟩,⟨(R u96 Z1654 96),(R Z6982 u92 92),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u49 Z2576 49),Z3849⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R (R (R Z5564 u62 62) u87 87) u126 126),Z986,Z986⟩,⟨Z2003,(R (R (R Z7332 u16 16) u24 24) u88 88),Z2003,Z2003⟩,Z2946⟩,⟨⟨(R u65 Z233 65),(R Z4920 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1278,Z6044,Z1278,Z1278⟩,⟨(R u107 Z2240 107),(R (R Z7634 u24 24) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3318⟩,⟨⟨Z471,(R Z5094 u78 78),Z471,Z471⟩,⟨Z1429,(R (R Z6806 u24 24) u88 88),Z1429,Z1429⟩,(R u109 (R u107 Z2421 107) 109),Z3613⟩,⟨⟨Z688,(R (R Z5312 u62 62) u126 126),Z688,Z688⟩,⟨Z1768,(R (R Z7083 u24 24) u88 88),Z1768,Z1768⟩,Z2652,Z4020⟩⟩,⟨⟨⟨Z88,(R Z4767 u78 78),Z88,Z88⟩,⟨Z1031,(R (R Z5630 u62 62) u126 126),Z1031,Z1031⟩,⟨Z2053,(R Z7374 u16 16),Z2053,Z2053⟩,Z2996⟩,⟨⟨(R Z295 u78 78),(R (R Z4950 u62 62) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1314,(R Z6252 u16 16),Z1314,Z1314⟩,⟨(R u107 Z2272 107),(R (R Z7658 u24 24) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3399⟩,⟨⟨Z509,(R Z5137 u78 78),Z509,Z509⟩,⟨(R u93 Z1505 93),(R (R Z6905 u24 24) u88 88),(R u93 Z1505 93),(R u93 Z1505 93)⟩,(R u113 Z2510 113),Z3684⟩,⟨⟨Z767,Z5389,Z767,Z767⟩,⟨Z1833,(R (R Z7178 u16 16) u92 92),Z1833,Z1833⟩,Z2681,(R Z4156 u78 78)⟩⟩,⟨⟨⟨Z159,Z4808,Z159,Z159⟩,⟨Z1102,(R (R Z5707 u62 62) u126 126),Z1102,Z1102⟩,⟨Z2175,Z7435,Z2175,Z2175⟩,Z3047⟩,⟨⟨Z344,(R (R Z4989 u62 62) u126 126),Z344,Z344⟩,⟨Z1340,(R (R Z6460 u24 24) u88 88),Z1340,Z1340⟩,⟨(R u109 Z2313 109),(R Z7764 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3463⟩,⟨⟨(R u107 Z558 107),Z5199,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1550 93),(R Z6936 u92 92),(R u93 Z1550 93),(R u93 Z1550 93)⟩,(R u49 Z2528 49),Z3764⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5445,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1884 u104 104),(R (R (R Z7228 u24 24) u88 88) u92 92),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R Z2757 u56 56),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4604,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,(R (R Z5501 u62 62) u126 126),Z933,Z933⟩,⟨Z1975,Z7273,Z1975,Z1975⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨⟨Z191,Z4880,Z191,Z191⟩,⟨(R Z1147 u88 88),(R (R Z5852 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u107 Z2227 107),(R (R (R Z7568 u24 24) u88 88) u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z390,(R (R Z5049 u62 62) u126 126),Z390,Z390⟩,⟨(R Z1408 u92 92),(R Z6748 u16 16),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 Z2338 45),Z3555⟩,⟨⟨(R Z614 u92 92),Z5282,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R u96 (R Z1675 u88 88) 96) u128 128),(R Z6999 u92 92),(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R u96 (R Z1675 u88 88) 96) u128 128)⟩,(R u113 Z2603 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4733 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z992,(R (R (R Z5575 u62 62) u87 87) u126 126),Z992,Z992⟩,⟨Z2020,(R (R (R Z7336 u16 16) u24 24) u88 88),Z2020,Z2020⟩,Z2970⟩,⟨⟨Z247,Z4924,Z247,Z247⟩,⟨(R u93 Z1286 93),(R Z6080 u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2244 43),(R (R Z7641 u24 24) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3328⟩,⟨⟨Z483,(R (R Z5106 u78 78) u87 87),Z483,Z483⟩,⟨(R Z1439 u32 32),(R (R Z6821 u24 24) u88 88),(R Z1439 u32 32),(R Z1439 u32 32)⟩,(R Z2483 u104 104),Z3635⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5338 u62 62) u87 87) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1778,Z7098,Z1778,Z1778⟩,(R u120 Z2660 120),Z4048⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4779,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5645 u62 62) u126 126),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2060,Z7409,Z2060,Z2060⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z299 u78 78),Z4961,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1318,(R (R Z6304 u24 24) u88 88),Z1318,Z1318⟩,⟨(R u107 Z2276 107),(R (R Z7678 u24 24) u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3432⟩,⟨⟨(R u43 Z519 43),(R Z5167 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1514 93),Z6909,(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u113 Z2514 113),Z3708⟩,⟨⟨Z775,(R (R Z5401 u62 62) u126 126),Z775,Z775⟩,⟨Z1844,(R Z7186 u16 16),Z1844,Z1844⟩,(R u113 Z2708 113),(R (R (R Z4182 u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨Z163,(R Z4814 u87 87),Z163,Z163⟩,⟨Z1112,(R (R Z5800 u62 62) u126 126),Z1112,Z1112⟩,⟨Z2195,(R Z7448 u92 92),Z2195,Z2195⟩,(R u64 Z3065 64)⟩,⟨⟨(R Z350 u87 87),Z5023,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1350,(R (R Z6476 u24 24) u88 88),Z1350,Z1350⟩,⟨(R u109 Z2317 109),(R Z7784 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3488⟩,⟨⟨Z579,(R Z5208 u87 87),Z579,Z579⟩,⟨Z1590,Z6950,Z1590,Z1590⟩,(R u49 Z2532 49),Z3799⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5453,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1888 u104 104),(R (R Z7233 u24 24) u88 88),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u120 Z2772 120),(R Z4376 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4624,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z953,(R Z5515 u87 87),Z953,Z953⟩,⟨Z1988,(R Z7296 u16 16),Z1988,Z1988⟩,Z2893⟩,⟨⟨(R u1 Z200 1),(R (R Z4892 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1163,(R (R Z5862 u62 62) u126 126),Z1163,Z1163⟩,⟨(R u107 Z2232 107),(R (R (R Z7572 u24 24) u88 88) u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u64 Z3220 64)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5056 u62 62) u126 126),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1415,(R (R Z6773 u16 16) u104 104),Z1415,Z1415⟩,(R (R Z2381 u78 78) u126 126),Z3578⟩,⟨⟨Z618,(R (R Z5290 u62 62) u126 126),Z618,Z618⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7024 u104 104),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2614 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4748,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,(R (R (R Z5584 u62 62) u87 87) u126 126),Z999,Z999⟩,⟨Z2041,(R (R (R Z7340 u16 16) u24 24) u88 88),Z2041,Z2041⟩,Z2982⟩,⟨⟨Z267,Z4931,Z267,Z267⟩,⟨Z1304,Z6094,Z1304,Z1304⟩,⟨(R u43 Z2248 43),(R (R (R Z7647 u24 24) u88 88) u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3357⟩,⟨⟨Z495,(R (R Z5112 u78 78) u87 87),Z495,Z495⟩,⟨(R u93 Z1496 93),(R (R Z6825 u24 24) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2490 49),Z3652⟩,⟨⟨(R Z746 u16 16),(R (R Z5350 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,(R (R Z7131 u92 92) u104 104),Z1782,Z1782⟩,(R u120 Z2666 120),Z4060⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4791,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1068 u29 29),(R (R Z5678 u62 62) u126 126),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R Z2072 u56 56),(R (R Z7425 u24 24) u88 88),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u107 Z3031 107)⟩,⟨⟨Z310,(R Z4973 u87 87),Z310,Z310⟩,⟨Z1322,Z6344,Z1322,Z1322⟩,⟨(R u45 Z2299 45),(R Z7693 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3437⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5181 u62 62) u78 78) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1518 93),(R (R (R Z6920 u16 16) u24 24) u88 88),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u113 Z2518 113),Z3716⟩,⟨⟨(R u96 Z811 96),Z5411,(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1853,Z7193,Z1853,Z1853⟩,(R u113 Z2718 113),Z4232⟩⟩,⟨⟨⟨Z173,(R Z4825 u87 87),Z173,Z173⟩,⟨Z1127,(R (R Z5814 u62 62) u126 126),Z1127,Z1127⟩,⟨Z2202,(R (R Z7489 u24 24) u88 88),Z2202,Z2202⟩,Z3076⟩,⟨⟨Z354,Z5028,Z354,Z354⟩,⟨(R Z1354 u92 92),(R (R Z6486 u24 24) u88 88),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u109 Z2322 109),Z3496⟩,⟨⟨Z589,(R (R Z5220 u62 62) u126 126),Z589,Z589⟩,⟨(R u96 (R u93 Z1601 93) 96),(R (R Z6973 u24 24) u88 88),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,(R u113 Z2552 113),Z3814⟩,⟨⟨Z894,(R (R Z5479 u62 62) u126 126),Z894,Z894⟩,⟨(R u109 Z1924 109),(R Z7238 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2787,(R (R (R Z4414 u62 62) u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4686 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R (R (R Z5530 u62 62) u87 87) u126 126),Z971,Z971⟩,⟨(R Z1992 u104 104),(R (R Z7310 u16 16) u92 92),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4903 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1169 u24 24),(R (R Z5872 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u107 Z2236 107),Z7597,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z5072 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1422,Z6788,Z1422,Z1422⟩,(R u45 (R u43 Z2395 43) 45),Z3599⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5304,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1742,(R (R (R Z7056 u16 16) u24 24) u88 88),Z1742,Z1742⟩,Z2628,Z3976⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4756 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1009,Z5597,Z1009,Z1009⟩,⟨(R Z2047 u104 104),(R (R Z7357 u16 16) u92 92),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2992⟩,⟨⟨Z283,Z4940,Z283,Z283⟩,⟨Z1310,(R (R Z6188 u24 24) u88 88),Z1310,Z1310⟩,⟨(R u43 Z2252 43),(R (R (R Z7654 u24 24) u88 88) u104 104),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3384⟩,⟨⟨Z505,(R (R (R Z5125 u62 62) u78 78) u126 126),Z505,Z505⟩,⟨(R u93 Z1500 93),Z6851,(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R u113 Z2506 113),Z3672⟩,⟨⟨Z750,Z5362,Z750,Z750⟩,⟨(R u107 Z1818 107),(R Z7160 u104 104),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u120 Z2672 120),(R (R Z4116 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4799 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1091 u87 87),Z5697,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7430 u24 24) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3041 107)⟩,⟨⟨Z330,Z4984,Z330,Z330⟩,⟨Z1326,Z6436,Z1326,Z1326⟩,⟨(R u45 Z2308 45),(R Z7734 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3454⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5190 u62 62) u78 78) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1541 u29 29) u32 32) u62 62),(R (R Z6926 u16 16) u104 104),(R (R (R Z1541 u29 29) u32 32) u62 62),(R (R (R Z1541 u29 29) u32 32) u62 62)⟩,(R u49 Z2524 49),Z3759⟩,⟨⟨Z821,(R Z5424 u87 87),Z821,Z821⟩,⟨Z1862,(R (R Z7203 u24 24) u88 88),Z1862,Z1862⟩,(R u113 Z2726 113),Z4280⟩⟩,⟨⟨⟨Z179,(R (R Z4847 u62 62) u126 126),Z179,Z179⟩,⟨Z1131,(R (R Z5821 u62 62) u126 126),Z1131,Z1131⟩,⟨Z2206,(R (R (R Z7506 u24 24) u88 88) u104 104),Z2206,Z2206⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5037,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1360,Z6528,Z1360,Z1360⟩,(R u109 Z2326 109),Z3503⟩,⟨⟨Z593,(R (R (R Z5233 u62 62) u87 87) u126 126),Z593,Z593⟩,⟨(R u96 Z1608 96),(R (R Z6977 u24 24) u88 88),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2556 113),Z3843⟩,⟨⟨Z920,Z5487,Z920,Z920⟩,⟨Z1939,(R Z7248 u92 92),Z1939,Z1939⟩,(R u120 Z2816 120),(R (R Z4464 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26313 ok26313)
