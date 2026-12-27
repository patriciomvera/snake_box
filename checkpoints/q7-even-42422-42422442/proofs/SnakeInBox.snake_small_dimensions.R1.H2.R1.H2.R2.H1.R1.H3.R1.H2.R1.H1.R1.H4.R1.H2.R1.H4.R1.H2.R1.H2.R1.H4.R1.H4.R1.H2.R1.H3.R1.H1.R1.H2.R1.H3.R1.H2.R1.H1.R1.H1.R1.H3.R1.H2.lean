import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s30327 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116561319952468) (lf 114361960628284) (lf 90117)) (node (lf 1369155863667154990) (lf 8265006119719660945432) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1990867) (lf 8265096218100487585864) (lf 1990867) (lf 1990867)) (node (lf 13724936101522781798484) (lf 1153018270757289992) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2885787659) (lf 1116999922454822970) (lf 2885787659) (lf 2885787659)) (node (lf 8120705081) (lf 102262098051102) (lf 8120705081) (lf 8120705081)) (node (lf 1007643) (lf 122607894986764) (lf 1007643) (lf 1007643)) (node (lf 68727732084797) (lf 130849266171916) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1677910023) (lf 136349106503710) (lf 1677910023) (lf 1677910023)) (node (lf 97926681115941660810297348) (lf 112161729675340) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 122608298573866) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 8560118002699601379364) (lf 3522847) (lf 3522847))) (node (node (lf 100066766635142) (lf 116557897138260) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388872717) (lf 8265006136212335362102) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 130856850538606) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 828759092486406192) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1089541) (lf 1008913529116033048) (lf 140753461166140) (lf 1089541)) (node (lf 133603213631667) (lf 8265069170114444247064) (lf 133603213631667) (lf 133603213631667)) (node (lf 974937) (lf 9298113889528636407886) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 936823494652952584) (lf 2023543) (lf 2023543))) (node (node (lf 43432789794823) (lf 954873085252239432) (lf 43432789794823) (lf 43432789794823)) (node (lf 11585104750433446215706) (lf 1135017065582231582) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 9224371956932425629850) (lf 1004399483456716814) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 210014909153390) (lf 8707610878401625505806) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 10330573028832560988168) (lf 105562780467246) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4899528711) (lf 900822184887795758) (lf 4899528711) (lf 4899528711)) (node (lf 16443613413) (lf 950367285326413872) (lf 16443613413) (lf 16443613413)) (node (lf 3162419) (lf 1153052357497307172) (lf 3162419) (lf 3162419))) (node (node (lf 3288637449) (lf 927825091356770328) (lf 3288637449) (lf 3288637449)) (node (lf 1062963875027697860) (lf 7527136375461634375738) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1135037413930401964) (lf 140753059438696) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3309933) (lf 8560172052492199690288) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13221798021) (lf 116561319460894) (lf 1153049061109858372) (lf 13221798021)) (node (lf 134152767963284) (lf 109962706092062) (lf 134152767963284) (lf 134152767963284)) (node (lf 2023647) (lf 122604673400840) (lf 2023647) (lf 2023647)) (node (lf 13872496543862660726840) (lf 8707908112678497615880) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11879456905) (lf 1117009268907638868) (lf 11879456905) (lf 11879456905)) (node (lf 105565935583414) (lf 102266124582958) (lf 105565935583414) (lf 105565935583414)) (node (lf 2072797) (lf 1004403882979688484) (lf 2072797) (lf 2072797)) (node (lf 3252619) (lf 140750240202766) (lf 3252619) (lf 3252619))) (node (node (lf 1269909) (lf 100065222721590) (lf 1269909) (lf 1269909)) (node (lf 99135754527527676485861384) (lf 1117002666804314158) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 1062965522482430002) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 936853187238428710) (lf 3408193) (lf 3408193))) (node (node (lf 129204227498123) (lf 819738698689396760) (lf 129204227498123) (lf 129204227498123)) (node (lf 8191291231262545068174) (lf 1008908578629353530) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040902862) (lf 140746615259144) (lf 16040902862) (lf 16040902862)) (node (lf 3424633) (lf 855785096215986226) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122313) (lf 113262784528430) (lf 1153055660864077932) (lf 1122313)) (node (lf 105015642742935) (lf 7516569630) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 936823494854443016) (lf 15101272277) (lf 15101272277)) (node (lf 9445854497302006923448) (lf 104465416192012) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10182981044251920580612) (lf 927825095786348568) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 17248559295) (lf 954865387127341114) (lf 17248559295) (lf 17248559295)) (node (lf 876611) (lf 122606687060006) (lf 876611) (lf 876611)) (node (lf 3211535) (lf 6494001601647080685604) (lf 3211535) (lf 3211535))) (node (node (lf 303139) (lf 1008911879311720512) (lf 303139) (lf 303139)) (node (lf 8560262138234951729288) (lf 1117015860944044078) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 1098994319904112696) (lf 1925227) (lf 1925227)) (node (lf 3359055) (lf 1062942977796046890) (lf 3359055) (lf 3359055))) (node (node (lf 26941189349415) (lf 819738702581776408) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858317001) (lf 8265069192104676802624) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312604388730732592) (lf 6789149491433807593480) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3473791) (lf 1071961177267748920) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 77978150488493595035746308) (lf 138551552508028) (lf 1044942872669356092) (lf 77978150488493595035746308)) (node (lf 105564995944592) (lf 7600959361861928157208) (lf 105564995944592) (lf 105564995944592)) (node (lf 64327135043605) (lf 1008916275210747976) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114419) (lf 8560090965708674318344) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476885643) (lf 954868685058244672) (lf 11476885643) (lf 11476885643)) (node (lf 12416639129) (lf 918839882200645662) (lf 12416639129) (lf 12416639129)) (node (lf 1810635) (lf 116011630624780) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347516) (lf 1044942872669356044) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3691241495) (lf 102266125287482) (lf 3691241495) (lf 3691241495)) (node (lf 112713432342661) (lf 116559776186452) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 1044957720505810986) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 140750240383012) (lf 3309861) (lf 3309861))) (node (node (lf 1035927981061849222) (lf 1117015862554853472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947140) (lf 9150485880549023481910) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429734148749317144652) (lf 950373883738456132) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3490145) (lf 104465416290352) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630585349) (lf 1135014318682636312) (lf 140750643249220) (lf 4630585349)) (node (lf 16443187379) (lf 954846691403137048) (lf 16443187379) (lf 16443187379)) (node (lf 581655) (lf 1117005965339525198) (lf 581655) (lf 581655)) (node (lf 7986896951) (lf 882809989696618504) (lf 7986896951) (lf 7986896951))) (node (node (lf 113809185431691) (lf 1135017070347386952) (lf 113809185431691) (lf 113809185431691)) (node (lf 855786745484361882) (lf 1135019264605519902) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820749) (lf 1044957718626762766) (lf 6241820749) (lf 6241820749)) (node (lf 141304224751841) (lf 7231916388498450808846) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 101715094446217) (lf 116557896908846) (lf 101715094446217) (lf 101715094446217)) (node (lf 15503843527) (lf 900825483422728238) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 1062965522348212272) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 7231916401692590342182) (lf 3359031) (lf 3359031))) (node (node (lf 7046733833) (lf 1116976278524903448) (lf 7046733833) (lf 7046733833)) (node (lf 1695823) (lf 864793390553235514) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 140753461993582) (lf 7584211023) (lf 7584211023)) (node (lf 3375473) (lf 8560226095687728234544) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2617319431) (lf 136352529055774) (lf 8707908152260916215888) (lf 2617319431)) (node (lf 11437512781245968695334) (lf 123156845821982) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 2023575) (lf 1004393985495842824) (lf 2023575) (lf 2023575)) (node (lf 141303956283625) (lf 1153051256106614792) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 936845489248256136) (lf 1135030264486920288) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12819316918) (lf 113261241024558) (lf 12819316918) (lf 12819316918)) (node (lf 1585320401323098192) (lf 1044957720103157796) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3350935) (lf 1153035863346249742) (lf 3350935) (lf 3350935))) (node (node (lf 157232243359766) (lf 900822189719748666) (lf 157232243359766) (lf 157232243359766)) (node (lf 128107132035269) (lf 1008918473160097838) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121098345) (lf 122607895019576) (lf 8121098345) (lf 8121098345)) (node (lf 3547567) (lf 1153035864956862502) (lf 3547567) (lf 3547567))) (node (node (lf 1053936882281627786) (lf 918817891967942680) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1712209) (lf 9298276008120105762874) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 8707502788712033533960) (lf 62129856946225) (lf 62129856946225)) (node (lf 3187075) (lf 1062953977610338354) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110510650499207) (lf 136352529055790) (lf 110510650499207) (lf 110510650499207)) (node (lf 9076653869361651925142) (lf 900819985864507422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 1062965519663857672) (lf 15101272265) (lf 15101272265)) (node (lf 8389615731) (lf 1062946276330831884) (lf 8389615731) (lf 8389615731))) (node (node (lf 1220755) (lf 1116976280136253464) (lf 1220755) (lf 1220755)) (node (lf 17248559281) (lf 918839888643194944) (lf 17248559281) (lf 17248559281)) (node (lf 1990885) (lf 1044957720237375526) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 8560036937906308562980) (lf 3277077) (lf 3277077))) (node (node (lf 1351843) (lf 918844284810657864) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 7084387493895012302902) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 116011630624828) (lf 7449960491) (lf 7449960491)) (node (lf 3539279) (lf 1071961176328224810) (lf 3539279) (lf 3539279))) (node (node (lf 61026184060967) (lf 7379535382582227583000) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858284177) (lf 954868681635692608) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577896691) (lf 1153012773199069192) (lf 16577896691) (lf 16577896691)) (node (lf 107212585435160) (lf 8560172056890246201400) (lf 107212585435160) (lf 107212585435160))))) (node (node (node (node (lf 1138823) (lf 837753097467224088) (lf 1044949469739221052) (lf 1138823)) (node (lf 11289920815357227327522) (lf 9150485864056349065240) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102762974708232082422267924) (lf 9298276015816687157320) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104933028069) (lf 7674674271766769500168) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1207006482449645572) (lf 105560632983587) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12953526425) (lf 105560632983582) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 129756532932620) (lf 2056415) (lf 2056415)) (node (lf 141304224768237) (lf 140753058463756) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 12282159251) (lf 113261241565262) (lf 12282159251) (lf 12282159251)) (node (lf 117111747289221) (lf 138550008840304) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 1098994318964588586) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 8707800041680603316260) (lf 3162411) (lf 3162411))) (node (node (lf 7046750245) (lf 1135043455203901560) (lf 7046750245) (lf 7046750245)) (node (lf 114912724082885) (lf 8265096208204882935862) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 140751649931332) (lf 130307900154029) (lf 130307900154029)) (node (lf 3228003) (lf 140749300006960) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2483200005) (lf 100066497314846) (lf 140751448555600) (lf 2483200005)) (node (lf 12416491669) (lf 9150593950447406153752) (lf 12416491669) (lf 12416491669)) (node (lf 1827033) (lf 1117009263874408532) (lf 1827033) (lf 1827033)) (node (lf 16712130791) (lf 7674728314962298044424) (lf 16712130791) (lf 16712130791))) (node (node (lf 113259362508934) (lf 1117004870861127756) (lf 113259362508934) (lf 113259362508934)) (node (lf 1126002723126591642) (lf 116555749425182) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305037) (lf 122608298393620) (lf 15101305037) (lf 15101305037)) (node (lf 1157563659344150720) (lf 8781442890692871716878) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 2080595987) (lf 138548129792046) (lf 2080595987) (lf 2080595987)) (node (lf 1646665) (lf 1008911876090232878) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 140751649767472) (lf 7449927719) (lf 7449927719)) (node (lf 3359035) (lf 8781442903887011250214) (lf 3359035) (lf 3359035))) (node (node (lf 7046897673) (lf 837764098891923480) (lf 7046897673) (lf 7046897673)) (node (lf 12322785372643846045710) (lf 8265042167208377647162) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7449927759) (lf 738665108095467528) (lf 7449927759) (lf 7449927759)) (node (lf 3178869) (lf 1153035865627951152) (lf 3178869) (lf 3178869)))) (node (node (node (lf 11208302727) (lf 107215270019136) (lf 1153051260938453072) (lf 11208302727)) (node (lf 101717107957927) (lf 100059182383134) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901717) (lf 950357387037261832) (lf 8120901717) (lf 8120901717)) (node (lf 136905641107641) (lf 882783596853706764) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3422773267) (lf 83572547633176) (lf 3422773267) (lf 3422773267)) (node (lf 175926223011896) (lf 138550008840238) (lf 175926223011896) (lf 175926223011896)) (node (lf 193520556769360) (lf 950352991003951142) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227913) (lf 6493992585651732906004) (lf 3227913) (lf 3227913))) (node (node (lf 1253521) (lf 1008908580776837178) (lf 1253521) (lf 1253521)) (node (lf 128106595131529) (lf 1008919572671741998) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 950373882933149752) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293509) (lf 8781713119864653971494) (lf 3293509) (lf 3293509))) (node (node (lf 130304007577771) (lf 83570400280600) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412361) (lf 8265042170506912530496) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 6493992579054663139336) (lf 62129722695761) (lf 62129722695761)) (node (lf 3416479) (lf 1153051258925187122) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110511187435657) (lf 1116992774085738550) (lf 110511187435657) (lf 110511187435657)) (node (lf 1515577) (lf 100063074762782) (lf 1515577) (lf 1515577)) (node (lf 16711884953) (lf 140752454746120) (lf 16711884953) (lf 16711884953)) (node (lf 1007675) (lf 882806686598234124) (lf 1007675) (lf 1007675))) (node (node (lf 10268876933) (lf 100065222246430) (lf 10268876933) (lf 10268876933)) (node (lf 1630403) (lf 1116998272247857216) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 140752454991910) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 6789194542823244169252) (lf 3424537) (lf 3424537))) (node (node (lf 1351717) (lf 1117002668415320136) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 8264979114614571089974) (lf 15772262603) (lf 15772262603)) (node (lf 16846266603) (lf 129756532932668) (lf 16846266603) (lf 16846266603)) (node (lf 3424597) (lf 1153029268155433002) (lf 3424597) (lf 3424597))) (node (node (lf 61026049810447) (lf 8264979098121896673304) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085524113) (lf 9150593972437638709312) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727597867123) (lf 8560054936911655288840) (lf 68727597867123) (lf 68727597867123)) (node (lf 13087408174) (lf 8560226100085774745656) (lf 13087408174) (lf 13087408174))))) (node (node (node (node (lf 1335435) (lf 900827138058944536) (lf 140753058463804) (lf 1335435)) (node (lf 12282388627) (lf 918817894384107544) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1008918474234003532) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114389) (lf 9002839845076273135624) (lf 16712114389) (lf 16712114389))) (node (node (lf 147339658502148) (lf 1116998268757737507) (lf 147339658502148) (lf 147339658502148)) (node (lf 1531963) (lf 954873077803057182) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 1004392886386851854) (lf 1728667) (lf 1728667)) (node (lf 1153060609606975708) (lf 6493992582353198022670) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 31337759285257) (lf 136350985748600) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670170696942895236) (lf 1008906378532012078) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 1004403883784994864) (lf 15906709733) (lf 15906709733)) (node (lf 3309867) (lf 8781695104366632828964) (lf 3309867) (lf 3309867))) (node (node (lf 3825524745) (lf 837753097467183128) (lf 3825524745) (lf 3825524745)) (node (lf 130306960662733) (lf 9298167919530025418806) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127393965) (lf 1062977069569114216) (lf 139104127393965) (lf 139104127393965)) (node (lf 3228009) (lf 1071961176730878000) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11074084997) (lf 107215269134366) (lf 140753864474740) (lf 11074084997)) (node (lf 101167016476820) (lf 9298275989428408090648) (lf 101167016476820) (lf 101167016476820)) (node (lf 1728711) (lf 1135030259722092640) (lf 1728711) (lf 1728711)) (node (lf 2039929) (lf 8707800026287440527368) (lf 2039929) (lf 2039929))) (node (node (lf 114908697059465) (lf 1117005970372755534) (lf 114908697059465) (lf 114908697059465)) (node (lf 1423205656265465914) (lf 1135030259721961502) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16980353237) (lf 1004396186398179364) (lf 16980353237) (lf 16980353237)) (node (lf 3162371) (lf 1062927584633257998) (lf 3162371) (lf 3162371))) (node (node (lf 1269899) (lf 918834389206007862) (lf 1269899) (lf 1269899)) (node (lf 57729796874249) (lf 918844280247222318) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 122608298639410) (lf 15638257831) (lf 15638257831)) (node (lf 3277117) (lf 1153022670817132582) (lf 3277117) (lf 3277117))) (node (node (lf 10994736874783047434250) (lf 954857689203769368) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405666967755) (lf 8265069188806141919290) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407344877774) (lf 882780298318807048) (lf 131407344877774) (lf 131407344877774)) (node (lf 3309941) (lf 8781713125362212110384) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13355835527) (lf 102259078152238) (lf 1153051262549065832) (lf 13355835527)) (node (lf 135802102669479) (lf 112155286683678) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288921) (lf 116007604027400) (lf 6510288921) (lf 6510288921)) (node (lf 9445854497302812360920) (lf 1062939679260966924) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1220629) (lf 837753103238774808) (lf 1220629) (lf 1220629)) (node (lf 12953575609) (lf 954863188104085558) (lf 12953575609) (lf 12953575609)) (node (lf 876645) (lf 950357389050527782) (lf 876645) (lf 876645)) (node (lf 3260685) (lf 1062930883168141332) (lf 3260685) (lf 3260685))) (node (node (lf 1843345) (lf 900825488254632000) (lf 1843345) (lf 1843345)) (node (lf 128107668906121) (lf 116555749425198) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541542600) (lf 1062965522885083192) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490121) (lf 7674638261661448142890) (lf 3490121) (lf 3490121))) (node (node (lf 1062946280693907620) (lf 7084369463003828371480) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843418185) (lf 8265060184905422045248) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 8707601867903835865096) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3359103) (lf 140749836877880) (lf 3359103) (lf 3359103)))) (node (node (node (lf 900803498022609030) (lf 927848738104918074) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3825655833) (lf 900822184887795742) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 116010288283660) (lf 761883) (lf 761883)) (node (lf 16846315707) (lf 140749836845068) (lf 16846315707) (lf 16846315707))) (node (node (lf 1745045) (lf 112159850332190) (lf 1745045) (lf 1745045)) (node (lf 55531042086981) (lf 1117002670294368328) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 950360687853895722) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 8781442902787499622436) (lf 3408159) (lf 3408159))) (node (node (lf 1026915284114751620) (lf 112159850627148) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634004080183119200394) (lf 7379562420672666271798) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 17181597756) (lf 16040943819) (lf 16040943819)) (node (lf 3359067) (lf 1153052357899960362) (lf 3359067) (lf 3359067))) (node (node (lf 4362477615) (lf 7379562404179991855128) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 9298276011418640646208) (lf 1728595) (lf 1728595)) (node (lf 66528306045013) (lf 7231916385199915925512) (lf 66528306045013) (lf 66528306045013)) (node (lf 109964250185800) (lf 1153051259327840312) (lf 109964250185800) (lf 109964250185800)))))) (node (node (node (node (node (lf 286727) (lf 123158389719136) (lf 129755123646524) (lf 286727)) (node (lf 106114751766673) (lf 864774698855563288) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 954873079682203720) (lf 1728659) (lf 1728659)) (node (lf 13724936103172250566740) (lf 6789203534629336137736) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 2885804043) (lf 900825489529700416) (lf 2885804043) (lf 2885804043)) (node (lf 66524816023577) (lf 1116994970222805022) (lf 66524816023577) (lf 66524816023577)) (node (lf 12765696388744587329562) (lf 14160461836) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 68727329366077) (lf 17180360716) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691192343) (lf 138548129792030) (lf 3691192343) (lf 3691192343)) (node (lf 97926681115943859833552900) (lf 954876382243618894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 950367284923760682) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1153022670682914852) (lf 3178789) (lf 3178789))) (node (node (lf 126456052375714) (lf 1117009265485086804) (lf 126456052375714) (lf 126456052375714)) (node (lf 59928820162573) (lf 864791191529979958) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 134155385421940) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408225) (lf 855785096081768496) (lf 3408225) (lf 3408225)))) (node (node (node (lf 872488965) (lf 89620399128600) (lf 140753863868476) (lf 872488965)) (node (lf 8929061901273685835922) (lf 927825093638864920) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729111) (lf 1008919573745631310) (lf 729111) (lf 729111)) (node (lf 991351) (lf 1044909887320457224) (lf 991351) (lf 991351))) (node (node (lf 43433863667727) (lf 1008916280780783688) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015911276715) (lf 954875276826345502) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 1004403881503293454) (lf 6510321749) (lf 6510321749)) (node (lf 25636585590) (lf 8781397854696597929998) (lf 25636585590) (lf 25636585590))) (node (node (lf 10330573028832560971784) (lf 109960827043886) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 13893181639) (lf 954865381221548078) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 950373882396278832) (lf 15906676933) (lf 15906676933)) (node (lf 3227955) (lf 1153014974235623462) (lf 3227955) (lf 3227955))) (node (node (lf 7046832165) (lf 954846689523646488) (lf 7046832165) (lf 7046832165)) (node (lf 1062970472298815690) (lf 7600923351756606799930) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1135037413527748780) (lf 1099008065611399276) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3342701) (lf 8707746005082144538672) (lf 3342701) (lf 3342701)))) (node (node (node (lf 882795696851320965) (lf 123158389325854) (lf 1153051260133146692) (lf 882795696851320965)) (node (lf 1499191) (lf 112161729380382) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 1004380791356112904) (lf 1826967) (lf 1826967)) (node (lf 13872496542763149099064) (lf 8781695088973470040072) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14026940553) (lf 1135023667417153620) (lf 14026940553) (lf 14026940553)) (node (lf 105565935583414) (lf 105564659515438) (lf 105565935583414) (lf 105565935583414)) (node (lf 1843423) (lf 122606552842276) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 7674728318260832927758) (lf 3285391) (lf 3285391))) (node (node (lf 1810581) (lf 1116992772810670134) (lf 1810581) (lf 1810581)) (node (lf 128106595147973) (lf 1135017065582231598) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1071979318806954034) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 1071961176059789350) (lf 3440961) (lf 3440961))) (node (node (lf 129205167022219) (lf 837753097467314200) (lf 129205167022219) (lf 129205167022219)) (node (lf 8781650092566125297806) (lf 9298167921729048674362) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407344877774) (lf 6493893499862860808200) (lf 131407344877774) (lf 131407344877774)) (node (lf 3449251) (lf 1062947375842558002) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133852209157) (lf 116561319460910) (lf 40133852209157) (lf 40133852209157)) (node (lf 135802505322663) (lf 136347495284766) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 950373879711924232) (lf 14564368585) (lf 14564368585)) (node (lf 9445854496202495295672) (lf 882802288551657484) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1243039678052057092) (lf 954846693550620696) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953526449) (lf 102266125025338) (lf 12953526449) (lf 12953526449)) (node (lf 106994141370981130044981282) (lf 122608298541094) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326223) (lf 6789149506826970382372) (lf 3326223) (lf 3326223))) (node (node (lf 319523) (lf 105562780860480) (lf 319523) (lf 319523)) (node (lf 8560262142083443769480) (lf 1135030259721961518) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 140751649833016) (lf 7449976939) (lf 7449976939)) (node (lf 3440975) (lf 140748897353770) (lf 3440975) (lf 3440975))) (node (node (lf 26941189349391) (lf 9150404799263056248856) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085573325) (lf 927847083871420480) (lf 123709085573325) (lf 123709085573325)) (node (lf 1990771) (lf 7674593206973476683784) (lf 1990771) (lf 1990771)) (node (lf 3506559) (lf 1098982775032021048) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1106053) (lf 83565232767000) (lf 1062957271447273532) (lf 1106053)) (node (lf 12886352016) (lf 7822320290746845429784) (lf 12886352016) (lf 12886352016)) (node (lf 102762974726248130400632900) (lf 9298167929425630068808) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576213) (lf 828737102253850632) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624500363) (lf 954870336271843392) (lf 13624500363) (lf 13624500363)) (node (lf 16711622839) (lf 927847081589604382) (lf 16711622839) (lf 16711622839)) (node (lf 2056413) (lf 116012436029452) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675216444) (lf 140750642249740) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10268893331) (lf 105564660170816) (lf 10268893331) (lf 10268893331)) (node (lf 125908377215173) (lf 1117009267364134996) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 1062965521945559082) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 7674728330355460833316) (lf 3326245) (lf 3326245))) (node (node (lf 3288653861) (lf 1135030261064368224) (lf 3288653861) (lf 3288653861)) (node (lf 100344827885064449117683724) (lf 9298059833138968330294) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429788191944845590604) (lf 1044951125180874820) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3514795) (lf 936845484885508144) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 11544059934) (lf 1044949475510779984) (lf 1409392645)) (node (lf 12013838485) (lf 9150539907251877609496) (lf 12013838485) (lf 12013838485)) (node (lf 974871) (lf 1008922872280514644) (lf 974871) (lf 974871)) (node (lf 974951) (lf 936853185225162760) (lf 974951) (lf 974951))) (node (node (lf 113809185431687) (lf 927853686511222860) (lf 113809185431687) (lf 113809185431687)) (node (lf 1126004372998078634) (lf 1008919572671741982) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389369941) (lf 1071979316391034894) (lf 8389369941) (lf 8389369941)) (node (lf 141304224751809) (lf 7674638246268285353998) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 12416393353) (lf 123154966773806) (lf 12416393353) (lf 12416393353)) (node (lf 13893165191) (lf 918839882200645678) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 1062972119417978928) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 7674638259462424887334) (lf 3424567) (lf 3424567))) (node (node (lf 3825606665) (lf 1134990677302820888) (lf 3825606665) (lf 3825606665)) (node (lf 61028331806735) (lf 9150449853951027707962) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584210991) (lf 140753462091886) (lf 7584210991) (lf 7584210991)) (node (lf 3457393) (lf 8707800048277673082928) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2617368583) (lf 138549404860446) (lf 8781695128555888640080) (lf 2617368583)) (node (lf 11437512781245968695318) (lf 11543642142) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9076798002143725928598) (lf 950352988990685192) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303956283577) (lf 1153052355618258952) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1204243) (lf 136352529055856) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 116559775957038) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098192) (lf 1062972118612672548) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3416479) (lf 8781713106670514438158) (lf 3416479) (lf 3416479))) (node (node (lf 157232243359758) (lf 918836588229263418) (lf 157232243359758) (lf 157232243359758)) (node (lf 114912455598217) (lf 112157702848558) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584161865) (lf 116011228921912) (lf 7584161865) (lf 7584161865)) (node (lf 3178821) (lf 8707908129171172032550) (lf 3178821) (lf 3178821))) (node (node (lf 8633913990596238000266) (lf 927825091356901400) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523156041) (lf 7527172407557188288576) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913489) (lf 8781289765007005958152) (lf 62129856913489) (lf 62129856913489)) (node (lf 3219847) (lf 140750240497714) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110511187370119) (lf 864791188308672547) (lf 110511187370119) (lf 110511187370119)) (node (lf 9076626847213796245654) (lf 918834384642424862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 1062972116733624328) (lf 16711950553) (lf 16711950553)) (node (lf 8389615675) (lf 1071953475719790604) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295408787) (lf 1134990678645768216) (lf 14295408787) (lf 14295408787)) (node (lf 1153027620231119024) (lf 954868685662224448) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876163) (lf 1062965521677123622) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 8707610890496253411364) (lf 3293461) (lf 3293461))) (node (node (lf 1368227) (lf 927851484065415240) (lf 1368227) (lf 1368227)) (node (lf 7181279307) (lf 7379535399074901999670) (lf 7181279307) (lf 7181279307)) (node (lf 8255266859) (lf 116012436029500) (lf 8255266859) (lf 8255266859)) (node (lf 3244369) (lf 140750240432170) (lf 3244369) (lf 3244369))) (node (node (lf 61026184060943) (lf 7527109335172172431384) (lf 61026184060943) (lf 61026184060943)) (node (lf 123709085556937) (lf 9150539929242110165056) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846348531) (lf 6789167505832317108232) (lf 16846348531) (lf 16846348531)) (node (lf 10939924510) (lf 8707746009480191049784) (lf 10939924510) (lf 10939924510))))) (node (node (node (node (lf 1204359) (lf 837753098071392280) (lf 1062963868517138492) (lf 1204359)) (node (lf 11289920813158002606098) (lf 9298059816646293913624) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470204565) (lf 8265096220299510841420) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028053) (lf 8560117987306438590472) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1207006482449645572) (lf 105564055928896) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16711688377) (lf 1116998268757737502) (lf 16711688377) (lf 16711688377)) (node (lf 1826971) (lf 134154579509260) (lf 1826971) (lf 1826971)) (node (lf 141304224719085) (lf 1071986461069115404) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159239) (lf 116559776448596) (lf 12282159239) (lf 12282159239)) (node (lf 8412670172896167502018) (lf 864791188308672558) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 950357389721616432) (lf 7852564549) (lf 7852564549)) (node (lf 3195179) (lf 8781587017975575740452) (lf 3195179) (lf 3195179))) (node (node (lf 3825606695) (lf 94568200781848) (lf 3825606695) (lf 3825606695)) (node (lf 130306155323595) (lf 954863184077553718) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 1044957723055947856) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260771) (lf 882809992380973104) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4630683653) (lf 107214597963806) (lf 140753059168360) (lf 4630683653)) (node (lf 16443187365) (lf 9298167903037351002136) (lf 16443187365) (lf 16443187365)) (node (lf 1777863) (lf 1135023662652325972) (lf 1777863) (lf 1777863)) (node (lf 16712130743) (lf 9002893888271801679880) (lf 16712130743) (lf 16712130743))) (node (node (lf 113259295359110) (lf 954876383787122766) (lf 113259295359110) (lf 113259295359110)) (node (lf 68723839311931) (lf 1135023662652096542) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980386013) (lf 140752454844436) (lf 16980386013) (lf 16980386013)) (node (lf 141304157438144) (lf 9002803819577788989454) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 2080595979) (lf 837769595913191478) (lf 2080595979) (lf 2080595979)) (node (lf 57729796874309) (lf 105560632983598) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 140752455073840) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 9002803832771928522790) (lf 3391803) (lf 3391803))) (node (node (lf 1400875) (lf 864785696656195608) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758551566) (lf 900822187572265018) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927727) (lf 747672307484426248) (lf 7449927727) (lf 7449927727)) (node (lf 3195253) (lf 8707908134668730171440) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13355786375) (lf 112161730093132) (lf 1153052360450097232) (lf 13355786375)) (node (lf 105015777091751) (lf 102258474074142) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385241) (lf 1004400582565707784) (lf 5973385241) (lf 5973385241)) (node (lf 141303956185305) (lf 792714901499052044) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10134659219) (lf 94568201715736) (lf 10134659219) (lf 10134659219)) (node (lf 175926223011888) (lf 837769597792239670) (lf 175926223011888) (lf 175926223011888)) (node (lf 17248821465) (lf 1004396186532397094) (lf 17248821465) (lf 17248821465)) (node (lf 3178765) (lf 855780696156143636) (lf 3178765) (lf 3178765))) (node (node (lf 1581209) (lf 102264245977146) (lf 1581209) (lf 1581209)) (node (lf 128107668971721) (lf 1117005965339246638) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 1004417078461595704) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342661) (lf 1153051258119880742) (lf 3342661) (lf 3342661))) (node (node (lf 130303739125925) (lf 1116976278525034520) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 900825486107148352) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695729) (lf 6789140484234552836104) (lf 62129722695729) (lf 62129722695729)) (node (lf 3441021) (lf 1153055656971763762) (lf 3441021) (lf 3441021)))) (node (node (node (lf 684626317392527492) (lf 864793393975787578) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4362543159) (lf 1116992771199516702) (lf 4362543159) (lf 4362543159)) (node (lf 9150593986187708924056) (lf 116009617113100) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16980599027) (lf 936849882931986444) (lf 16980599027) (lf 16980599027))) (node (node (lf 14295441557) (lf 102264245534750) (lf 14295441557) (lf 14295441557)) (node (lf 1663171) (lf 1135012670757371968) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 950356289807319082) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 7231916400593078714404) (lf 3490073) (lf 3490073))) (node (node (lf 1315106069256880132) (lf 1135017066924834888) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13758980235) (lf 837769593765707830) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 129757338239036) (lf 15906726091) (lf 15906726091)) (node (lf 3490133) (lf 8560226092389193351210) (lf 3490133) (lf 3490133))) (node (node (lf 61026049777679) (lf 837753101091291160) (lf 61026049777679) (lf 61026049777679)) (node (lf 1008921229322191048) (lf 9298167925027583557696) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 66528306159701) (lf 1153014972222357512) (lf 66528306159701) (lf 66528306159701)) (node (lf 107214867136570) (lf 8707800052675719594040) (lf 107214867136570) (lf 107214867136570))))) (node (node (node (node (lf 1597579) (lf 927848735823216664) (lf 1071986461069115452) (lf 1597579)) (node (lf 16308953267) (lf 9150503878454858579992) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 9298167931624653324364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461525) (lf 1153022668803866632) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1171471) (lf 1116998268757762112) (lf 1171471) (lf 1171471)) (node (lf 33539064487979) (lf 1008916274136809502) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056395) (lf 1004393985898496014) (lf 2056395) (lf 2056395)) (node (lf 1153060609606910172) (lf 8707601871202370748430) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10330428896601853558792) (lf 138550009004156) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8412670172895966150788) (lf 100063074762798) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 116010288382000) (lf 16443580645) (lf 16443580645)) (node (lf 3326251) (lf 1153049058962374692) (lf 3326251) (lf 3326251))) (node (node (lf 7046897703) (lf 864774695634059288) (lf 7046897703) (lf 7046897703)) (node (lf 130306960629957) (lf 1135007169977909302) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598604) (lf 1062977070374420584) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3178861) (lf 1098982774495150128) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13221568645) (lf 109964249595934) (lf 8560226106682844512324) (lf 13221568645)) (node (lf 134152768077988) (lf 11543101470) (lf 134152768077988) (lf 134152768077988)) (node (lf 2023635) (lf 9298276029010826690656) (lf 2023635) (lf 2023635)) (node (lf 66528306077753) (lf 8781587002582412951560) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11879456911) (lf 1135020368882270286) (lf 11879456911) (lf 11879456911)) (node (lf 173731159187514) (lf 136347495825438) (lf 173731159187514) (lf 173731159187514)) (node (lf 1810645) (lf 950356289404665892) (lf 1810645) (lf 1810645)) (node (lf 3187075) (lf 1071934784022216718) (lf 3187075) (lf 3187075))) (node (node (lf 1532059) (lf 927841588460765238) (lf 1532059) (lf 1532059)) (node (lf 99135754527527676485877828) (lf 927851479636181038) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 950367285460631602) (lf 16577847527) (lf 16577847527)) (node (lf 3309885) (lf 104464745201702) (lf 3309885) (lf 3309885))) (node (node (lf 10994736881380117200906) (lf 1008900884732313624) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967695) (lf 927843785336537146) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040935654) (lf 936823494652559368) (lf 16040935654) (lf 16040935654)) (node (lf 3252619) (lf 1153051258790969392) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 107214866432046) (lf 1153052362060709992) (lf 11208417415)) (node (lf 105015642841255) (lf 113254932529182) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901705) (lf 122604673794056) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360888) (lf 792724797103849484) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46730922074131) (lf 864774701003046936) (lf 46730922074131) (lf 46730922074131)) (node (lf 141300197744825) (lf 100067101769782) (lf 141300197744825) (lf 141300197744825)) (node (lf 942181) (lf 950360687585460262) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 140747420958740) (lf 3293453) (lf 3293453))) (node (node (lf 1843393) (lf 918839886764146752) (lf 1843393) (lf 1843393)) (node (lf 8560262142083443769540) (lf 1117009263874179118) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117020816129425608) (lf 1062972119954849848) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539273) (lf 8560081977201117233194) (lf 3539273) (lf 3539273))) (node (node (lf 129754184655018) (lf 7527091320773662916632) (lf 129754184655018) (lf 129754184655018)) (node (lf 62128917192781) (lf 918839884616663104) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992432) (lf 8781388844198808289288) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3383707) (lf 882809992917844024) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900803498022609028) (lf 1008913531397734458) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8120639543) (lf 918836583665713182) (lf 8120639543) (lf 8120639543)) (node (lf 679963) (lf 122607358050316) (lf 679963) (lf 679963)) (node (lf 16846250171) (lf 12751175692) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295408773) (lf 116557896908830) (lf 14295408773) (lf 14295408773)) (node (lf 46734412128261) (lf 927853684967718988) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 1004403883382341674) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 9002803831672416895012) (lf 3440927) (lf 3440927))) (node (node (lf 3691372583) (lf 1117004867438575692) (lf 3691372583) (lf 3691372583)) (node (lf 1679437) (lf 7527136373262611120182) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 17181696060) (lf 16040943787) (lf 16040943787)) (node (lf 3391835) (lf 7674647272159237783600) (lf 3391835) (lf 3391835))) (node (node (lf 7583703087) (lf 7527136356769936703512) (lf 7583703087) (lf 7583703087)) (node (lf 696403) (lf 918844282663174216) (lf 696403) (lf 696403)) (node (lf 68727329300565) (lf 7674638242969750470664) (lf 68727329300565) (lf 68727329300565)) (node (lf 112163273441356) (lf 1153052358839484472) (lf 112163273441356) (lf 112163273441356)))))) (node (node (node (node (node (lf 155659) (lf 13087408240) (lf 17181425724) (lf 155659)) (node (lf 12886352044) (lf 9150449835259330035736) (lf 12886352044) (lf 12886352044)) (node (lf 1744981) (lf 9150539933640156676168) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 7231925392399170682888) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 900827140743299136) (lf 11476787339) (lf 11476787339)) (node (lf 8120639513) (lf 1135009369000722462) (lf 8120639513) (lf 8120639513)) (node (lf 1827037) (lf 14161526796) (lf 1827037) (lf 1827037)) (node (lf 68727329235005) (lf 17181425676) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2080563219) (lf 11543904302) (lf 2080563219) (lf 2080563219)) (node (lf 117111747322053) (lf 113261241303118) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 950373881993625642) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 1062939679261163556) (lf 3227941) (lf 3227941))) (node (node (lf 126455045701766) (lf 1135023663994601556) (lf 126455045701766) (lf 126455045701766)) (node (lf 59928551661581) (lf 9150449851752004452406) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429645) (lf 17181597886) (lf 68726792429645) (lf 68726792429645)) (node (lf 3440993) (lf 8560118009296671146032) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409359877) (lf 107212585173016) (lf 936856487383924804) (lf 1409359877)) (node (lf 12416606373) (lf 9298086838244058185752) (lf 12416606373) (lf 12416606373)) (node (lf 679959) (lf 9150593980134220103758) (lf 679959) (lf 679959)) (node (lf 8121147447) (lf 1062924286098374664) (lf 8121147447) (lf 8121147447))) (node (node (lf 9961593097067773902854) (lf 109964249923656) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 138001528610987) (lf 1008918473160097822) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321741) (lf 122605076447246) (lf 6510321741) (lf 6510321741)) (node (lf 25636585582) (lf 6494019603950962294798) (lf 25636585582) (lf 25636585582))) (node (node (lf 84122774184073) (lf 112159850332206) (lf 84122774184073) (lf 84122774184073)) (node (lf 15503794375) (lf 1008908577555300398) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 1004417077924724784) (lf 15906676901) (lf 15906676901)) (node (lf 3277107) (lf 6789194543922755797030) (lf 3277107) (lf 3277107))) (node (node (lf 3825508361) (lf 1008889885857398808) (lf 3825508361) (lf 3825508361)) (node (lf 1062970472097464516) (lf 7822284280641524072506) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 140753327775852) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 8781532981377116962864) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 10939662366) (lf 1153052359644790852) (lf 1105927)) (node (lf 31339772796967) (lf 113261241024542) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023623) (lf 1004392885984198664) (lf 2023623) (lf 2023623)) (node (lf 141303956300009) (lf 1153049057083326472) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 114910844559497) (lf 123158389456992) (lf 114910844559497) (lf 114910844559497)) (node (lf 12886466746) (lf 109962706092078) (lf 12886466746) (lf 12886466746)) (node (lf 1827023) (lf 122608298524708) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 1153029266276384782) (lf 3293443) (lf 3293443))) (node (node (lf 14765211796) (lf 1135007171320184886) (lf 14765211796) (lf 14765211796)) (node (lf 128107132035271) (lf 927853678659469358) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274569) (lf 140752455090226) (lf 7047274569) (lf 7047274569)) (node (lf 3506497) (lf 140750240399398) (lf 3506497) (lf 3506497))) (node (node (lf 837764100167843978) (lf 864774695634190360) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8781650092566125265038) (lf 1116994970223247418) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946281) (lf 6789041405042750504968) (lf 62129856946281) (lf 62129856946281)) (node (lf 3506553) (lf 140749434224690) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4899151881) (lf 123158389325870) (lf 4899151881) (lf 4899151881)) (node (lf 7010591510958326464662) (lf 837769590141796382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885013) (lf 1004417075240370184) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 936845484885409804) (lf 2056315) (lf 2056315))) (node (node (lf 1243039678253408260) (lf 1008889889079164952) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 141300197695665) (lf 1116994973712973882) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892581) (lf 950367284655325222) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 7231871364596804927524) (lf 3178773) (lf 3178773))) (node (node (lf 352291) (lf 1116998270368809024) (lf 352291) (lf 352291)) (node (lf 8560262142083443753096) (lf 136347495825454) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742795) (lf 140752455139384) (lf 7315742795) (lf 7315742795)) (node (lf 3457359) (lf 936853187506864170) (lf 3457359) (lf 3457359))) (node (node (lf 61026184060971) (lf 9297978751853001097240) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858316945) (lf 9298086860234290741312) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986913395) (lf 8560036922513145774088) (lf 7986913395) (lf 7986913395)) (node (lf 3539327) (lf 140750240546872) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 83567380250648) (lf 1071964470836232252) (lf 1138821)) (node (lf 1466419) (lf 8265042148516679974936) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 1117002666804641864) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549875) (lf 855785093397413896) (lf 16980549875) (lf 16980549875))) (node (node (lf 909820593553129611) (lf 1008911880586788928) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 136902151184567) (lf 954868679756480542) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810587) (lf 127557509644300) (lf 1810587) (lf 1810587)) (node (lf 14020088513050138345532) (lf 1044949469739221004) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10268893319) (lf 109962706681928) (lf 10268893319) (lf 10268893319)) (node (lf 117111478853765) (lf 123156845953120) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 1071972721200316458) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 8781532974780047196196) (lf 3211559) (lf 3211559))) (node (node (lf 3825524773) (lf 136349106503792) (lf 3825524773) (lf 3825524773)) (node (lf 100344827939109294114947084) (lf 9150503894947532996662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788193594314358860) (lf 1062965523690389572) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3539297) (lf 1062946276330930224) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483134469) (lf 13087637534) (lf 1062963874020294736) (lf 2483134469)) (node (lf 16443138213) (lf 9298113859841822457880) (lf 16443138213) (lf 16443138213)) (node (lf 12618104419557378146326) (lf 9150593983432754987092) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 974903) (lf 1044939576282251272) (lf 974903) (lf 974903))) (node (node (lf 79174434898054) (lf 1008918479804039244) (lf 79174434898054) (lf 79174434898054)) (node (lf 1126004372998078618) (lf 1135020364117164062) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369933) (lf 140752454795278) (lf 8389369933) (lf 8389369933)) (node (lf 141304157634784) (lf 8560081961807954444302) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 7969822186296669536392) (lf 9664593966) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15503777927) (lf 927847081589604398) (lf 15503777927) (lf 15503777927)) (node (lf 1892455) (lf 1071979318672736304) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 8560081975002093977638) (lf 3506487) (lf 3506487))) (node (node (lf 7046897713) (lf 94568200912920) (lf 7046897713) (lf 7046897713)) (node (lf 43435743043599) (lf 9298023806540972556346) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856700463) (lf 140753864646772) (lf 62129856700463) (lf 62129856700463)) (node (lf 3482023) (lf 8781587024572645507120) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 138551552344094) (lf 1153049061915164752) (lf 9597689991)) (node (lf 93696104703966975552176150) (lf 136350985551902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 1004396184519131144) (lf 6510288981) (lf 6510288981)) (node (lf 136905641238745) (lf 1153055654153191432) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3422724115) (lf 138551552344176) (lf 3422724115) (lf 3422724115)) (node (lf 35738222010417) (lf 123156845821998) (lf 35738222010417) (lf 35738222010417)) (node (lf 193520556802136) (lf 1071979317867429924) (lf 193520556802136) (lf 193520556802136)) (node (lf 3514795) (lf 1153051256509267982) (lf 3514795) (lf 3514795))) (node (node (lf 157232243326990) (lf 927843787484020794) (lf 157232243326990) (lf 157232243326990)) (node (lf 128107668906181) (lf 1135019264605519918) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121032777) (lf 122608298688568) (lf 8121032777) (lf 8121032777)) (node (lf 3227973) (lf 8781695105466144456742) (lf 3227973) (lf 3227973))) (node (node (lf 1053944578863022218) (lf 954846689523777560) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412365) (lf 7600959383852160712768) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913457) (lf 7674512142180183867400) (lf 62129856913457) (lf 62129856913457)) (node (lf 3375485) (lf 1153035865762168882) (lf 3375485) (lf 3375485)))) (node (node (node (lf 110510650499205) (lf 864791188510081078) (lf 110510650499205) (lf 110510650499205)) (node (lf 9076653869361651826838) (lf 954863182198259742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885001) (lf 1071979315988381704) (lf 16711885001) (lf 16711885001)) (node (lf 1007731) (lf 140749299908620) (lf 1007731) (lf 1007731))) (node (node (lf 1253525) (lf 11543904286) (lf 1253525) (lf 1253525)) (node (lf 565315) (lf 1008911881190768704) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1071979318001647654) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 8781397866791225835556) (lf 3375385) (lf 3375385))) (node (node (lf 1400995) (lf 1008916277358231624) (lf 1400995) (lf 1400995)) (node (lf 5167996939) (lf 7527109351664846848054) (lf 5167996939) (lf 5167996939)) (node (lf 7181262891) (lf 127557509644348) (lf 7181262891) (lf 7181262891)) (node (lf 3375445) (lf 7674728333653995716650) (lf 3375445) (lf 3375445))) (node (node (lf 25841409253391) (lf 7600896311467144855576) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724066449) (lf 9298113881832055013440) (lf 114912724066449) (lf 114912724066449)) (node (lf 9224480056519836713138) (lf 7231889363602151653384) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 13087408158) (lf 8781532985775163473976) (lf 13087408158) (lf 13087408158))))) (node (node (node (node (lf 1597575) (lf 878304192119652376) (lf 140751447654460) (lf 1597575)) (node (lf 11289920815357025861650) (lf 7822338305145354944536) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9003002018649834406084) (lf 954875278705459276) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980582645) (lf 8707691939896383438856) (lf 16980582645) (lf 16980582645))) (node (node (lf 147339658502154) (lf 105560633008192) (lf 147339658502154) (lf 147339658502154)) (node (lf 16711622809) (lf 1135012667535654942) (lf 16711622809) (lf 16711622809)) (node (lf 1728715) (lf 17181597708) (lf 1728715) (lf 1728715)) (node (lf 141304224653533) (lf 140753326931980) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 819738705199775878) (lf 123156846215264) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7822338331541218279556) (lf 927841584031383598) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 1004400585250062384) (lf 7852564517) (lf 7852564517)) (node (lf 3244331) (lf 1153035864822644772) (lf 3244331) (lf 3244331))) (node (node (lf 3288653833) (lf 83565970964504) (lf 3288653833) (lf 3288653833)) (node (lf 130305886871749) (lf 9150539923744552026166) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 1062965524495695952) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309923) (lf 936853187909517360) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4630814725) (lf 107214866432030) (lf 140753327603820) (lf 4630814725)) (node (lf 16443187349) (lf 1116976278525575192) (lf 16443187349) (lf 16443187349)) (node (lf 2023641) (lf 9298276022413756923988) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 1153029265873731592) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956873) (lf 1008919579315667022) (lf 9731956873) (lf 9731956873)) (node (lf 173727132655674) (lf 123152819290142) (lf 173727132655674) (lf 173727132655674)) (node (lf 1843421) (lf 1004393987374891044) (lf 1843421) (lf 1843421)) (node (lf 141303889002688) (lf 1153018271159943182) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 3959676955) (lf 864791193677463606) (lf 3959676955) (lf 3959676955)) (node (lf 44535120437257) (lf 1116998268757737518) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 950360688390766642) (lf 16577798375) (lf 16577798375)) (node (lf 3178813) (lf 1153018272770555942) (lf 3178813) (lf 3178813))) (node (node (lf 10994520702000933650442) (lf 900814493675225112) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12322920481182758518798) (lf 9150485882748046737466) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7449731119) (lf 792708304429219848) (lf 7449731119) (lf 7449731119)) (node (lf 3228021) (lf 8781695110963702595632) (lf 3228021) (lf 3228021)))) (node (node (node (lf 10134610055) (lf 113262785298510) (lf 1153055658985029712) (lf 10134610055)) (node (lf 135802505339063) (lf 105557411610654) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288969) (lf 950360685572194312) (lf 6510288969) (lf 6510288969)) (node (lf 141303956185273) (lf 882786895388639244) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013707411) (lf 83572547764248) (lf 12013707411) (lf 12013707411)) (node (lf 175926222979120) (lf 864791195556511798) (lf 175926222979120) (lf 175926222979120)) (node (lf 17248821457) (lf 950356289538883622) (lf 17248821457) (lf 17248821457)) (node (lf 3195149) (lf 7674638249566820237332) (lf 3195149) (lf 3195149))) (node (node (lf 1843353) (lf 1116994971833925690) (lf 1843353) (lf 1843353)) (node (lf 119311039013001) (lf 1135020364117164078) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117020816129425608) (lf 1044951124375568440) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424585) (lf 1153052357631524902) (lf 3424585) (lf 3424585))) (node (node (lf 130304007577765) (lf 1134990677302951960) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 9298059838636526469184) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 7674584199774221926408) (lf 62129722499121) (lf 62129722499121)) (node (lf 3506557) (lf 104465953161272) (lf 3506557) (lf 3506557)))) (node (node (node (lf 900799099506311300) (lf 878307492936286266) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737953558553) (lf 1135007169977434142) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 116009885581324) (lf 761931) (lf 761931)) (node (lf 16980599019) (lf 1062950674377408524) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220741) (lf 105562780467230) (lf 1220741) (lf 1220741)) (node (lf 1613893) (lf 954873083708735560) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 1004399485335765034) (lf 1892515) (lf 1892515)) (node (lf 3522841) (lf 7674638258362913259556) (lf 3522841) (lf 3522841))) (node (node (lf 11611185285) (lf 954875280852942924) (lf 11611185285) (lf 11611185285)) (node (lf 15772278987) (lf 9150422830154240180278) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 134154579509308) (lf 15906726059) (lf 15906726059)) (node (lf 3539285) (lf 1153035865225297962) (lf 3539285) (lf 3539285))) (node (node (lf 11142328842871013457934) (lf 9150422813661565763608) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1008921229322190992) (lf 1116998268758130752) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 68727329415253) (lf 6789194527430081380360) (lf 68727329415253) (lf 68727329415253)) (node (lf 105564056191040) (lf 1153035866164822072) (lf 105564056191040) (lf 105564056191040))))) (node (node (node (node (lf 1597587) (lf 954852741401444376) (lf 1099008059235991612) (lf 1597587)) (node (lf 12550824083) (lf 9298077831044803428376) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 1117004865827897420) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549845) (lf 104462731935752) (lf 16980549845) (lf 16980549845))) (node (node (lf 43432789794827) (lf 1116999922857476160) (lf 43432789794827) (lf 43432789794827)) (node (lf 33539064422427) (lf 109958679560222) (lf 33539064422427) (lf 33539064422427)) (node (lf 1663131) (lf 950352989393338382) (lf 1663131) (lf 1663131)) (node (lf 1139548161054703836) (lf 8781388847497343172622) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10330573011789929414664) (lf 100065222246446) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630279) (lf 1135007169977434158) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 122607358148656) (lf 15638241477) (lf 15638241477)) (node (lf 3522863) (lf 8781713118765142343716) (lf 3522863) (lf 3522863))) (node (node (lf 7046750217) (lf 900803493189894168) (lf 7046750217) (lf 7046750217)) (node (lf 8707854109071898132676) (lf 9298276005921082507318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598572) (lf 1071984269629177960) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3244397) (lf 140750240481328) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11074183301) (lf 112163272884254) (lf 1153035866970128452) (lf 11074183301)) (node (lf 134152768077972) (lf 102266124582942) (lf 134152768077972) (lf 134152768077972)) (node (lf 1728663) (lf 1135043453861691504) (lf 1728663) (lf 1728663)) (node (lf 13872496543863466164312) (lf 9002947931467330224136) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14026940559) (lf 1008922877850550356) (lf 14026940559) (lf 14026940559)) (node (lf 173731159212093) (lf 138546787516446) (lf 173731159212093) (lf 173731159212093)) (node (lf 16980353229) (lf 1004399484933111844) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 140747018305550) (lf 3219847) (lf 3219847))) (node (node (lf 12550627475) (lf 954863186225037366) (lf 12550627475) (lf 12550627475)) (node (lf 99135164195684672269221896) (lf 1008916274136809518) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 1044951123972915250) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 1062940778772791334) (lf 3350935) (lf 3350935))) (node (node (lf 102815948431499) (lf 1116987275789402136) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717199) (lf 954865383100809274) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407344877774) (lf 1044909887320064008) (lf 131407344877774) (lf 131407344877774)) (node (lf 3375481) (lf 9003083061446384140336) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13356032135) (lf 109964249595950) (lf 1153055660595642472) (lf 13356032135)) (node (lf 105015642841239) (lf 116553870065694) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973286937) (lf 122608298295304) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812229816) (lf 140748628738060) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46730922074117) (lf 900803498022076440) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953575601) (lf 1135007173199233078) (lf 12953575601) (lf 12953575601)) (node (lf 827427) (lf 1004403883113906214) (lf 827427) (lf 827427)) (node (lf 3326221) (lf 140750240251924) (lf 3326221) (lf 3326221))) (node (node (lf 15100747921) (lf 927847086018904128) (lf 15100747921) (lf 15100747921)) (node (lf 7969930299079227113608) (lf 1135023662652096558) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136355080093896) (lf 1071972722139840568) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375437) (lf 1153018273038991402) (lf 3375437) (lf 3375437))) (node (node (lf 129753983303844) (lf 7822239225953552613400) (lf 129753983303844) (lf 129753983303844)) (node (lf 62128917192777) (lf 9298077853035035983936) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 1153011673687425032) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3408255) (lf 936853188446388280) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1138699) (lf 102262098051107) (lf 1138699) (lf 1138699)) (node (lf 66524279136281) (lf 954865381221548062) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007691) (lf 116010422517772) (lf 1007691) (lf 1007691)) (node (lf 1135045111048913082) (lf 114354578489356) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 1237015) (lf 123154966773790) (lf 1237015) (lf 1237015)) (node (lf 97926090784102505085681668) (lf 954875282731991116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 116009885728810) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 1153018272636338212) (lf 3473695) (lf 3473695))) (node (node (lf 88859811120685952352403462) (lf 1135019265948090444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 7600923349557583544374) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 122608701390916) (lf 15772246187) (lf 15772246187)) (node (lf 3440987) (lf 8781451916583824146480) (lf 3440987) (lf 3440987))) (node (node (lf 62126769446959) (lf 7600923333064909127704) (lf 62126769446959) (lf 62126769446959)) (node (lf 1745107) (lf 9298077857433082495048) (lf 1745107) (lf 1745107)) (node (lf 13724936103172250681444) (lf 8560081958509419560968) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 113262785069134) (lf 1153055657374416952) (lf 113262785069134) (lf 113262785069134)))))) (node (node (node (node (node (lf 548883) (lf 136352529252472) (lf 936856480001851452) (lf 548883)) (node (lf 11879678096) (lf 9298023787849274884120) (lf 11879678096) (lf 11879678096)) (node (lf 64327672045637) (lf 9298113886230101524552) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641320661) (lf 7674647250169005228040) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13624270987) (lf 927848738507571264) (lf 13624270987) (lf 13624270987)) (node (lf 12953526455) (lf 900825483422728222) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 14966833164) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347548) (lf 936856480001851404) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2080563207) (lf 100067102031926) (lf 2080563207) (lf 2080563207)) (node (lf 125907840344261) (lf 1008922876307046484) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 1044951123436044330) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 140748494700580) (lf 3260709) (lf 3260709))) (node (node (lf 1035927981061849222) (lf 123154966904928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59929625468941) (lf 9298023804341949300790) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429788193594314408036) (lf 17181696190) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473761) (lf 1153022671488221232) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483101701) (lf 1116999920173121560) (lf 1044942878441013316) (lf 2483101701)) (node (lf 12416606357) (lf 8265096191712208519192) (lf 12416606357) (lf 12416606357)) (node (lf 974919) (lf 9298167932724164952142) (lf 974919) (lf 974919)) (node (lf 974963) (lf 140746615652360) (lf 974963) (lf 974963))) (node (node (lf 9961593105863866925062) (lf 1117002671837872200) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 102816351084699) (lf 1117004865827602462) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389402717) (lf 122608298344462) (lf 8389402717) (lf 8389402717)) (node (lf 25636552814) (lf 8781415869095107444750) (lf 25636552814) (lf 25636552814))) (node (node (lf 10268876937) (lf 113259361976366) (lf 10268876937) (lf 10268876937)) (node (lf 13490512007) (lf 1116994970222805038) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 1044957720908464176) (lf 16443547845) (lf 16443547845)) (node (lf 3309875) (lf 792724797909237798) (lf 3309875) (lf 3309875))) (node (node (lf 7046897701) (lf 83570400149528) (lf 7046897701) (lf 7046897701)) (node (lf 1062970472298815684) (lf 8265006138411358617658) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7584211051) (lf 140753327874156) (lf 7584211051) (lf 7584211051)) (node (lf 3342703) (lf 1153029268558086192) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1006706695) (lf 13087146014) (lf 1153055658179723332) (lf 1006706695)) (node (lf 11437233557518980268054) (lf 116559775957022) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1630359) (lf 950350789967396872) (lf 1630359) (lf 1630359)) (node (lf 136905775456441) (lf 8781713103371979554824) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14027202705) (lf 1117015865977405536) (lf 14027202705) (lf 14027202705)) (node (lf 12886466742) (lf 112161729380398) (lf 12886466742) (lf 12886466742)) (node (lf 1843297) (lf 950373881590972452) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 8560226076996030562318) (lf 3318163) (lf 3318163))) (node (node (lf 1288046537603203086) (lf 864793392700719162) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 128106595147913) (lf 954875276826345518) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 116010825252920) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522881) (lf 8560226090190170095654) (lf 3522881) (lf 3522881))) (node (node (lf 1053944578930204834) (lf 900803493190025240) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8781650092016033906830) (lf 1135009369001164858) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946257) (lf 7674485120582419595272) (lf 62129856946257) (lf 62129856946257)) (node (lf 3539321) (lf 936853188043735090) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9740205143286557491204) (lf 13087146030) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9076653869361651925158) (lf 864791188308672542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368537) (lf 1044957718224109576) (lf 14564368537) (lf 14564368537)) (node (lf 1024123) (lf 1044931877552914444) (lf 1024123) (lf 1024123))) (node (node (lf 10268876947) (lf 83572548304920) (lf 10268876947) (lf 10268876947)) (node (lf 17248559289) (lf 900825490133680192) (lf 17248559289) (lf 17248559289)) (node (lf 1925349) (lf 950373881725190182) (lf 1925349) (lf 1925349)) (node (lf 3227925) (lf 7674593222366639472676) (lf 3227925) (lf 3227925))) (node (node (lf 417827) (lf 1135012668878323776) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 138546787516462) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 14966833212) (lf 7315742763) (lf 7315742763)) (node (lf 3490127) (lf 1062953977073467434) (lf 3490127) (lf 3490127))) (node (node (lf 26941189316623) (lf 7084387477402337886232) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573321) (lf 8265096213702441074752) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679219) (lf 8781397851398063046664) (lf 7852679219) (lf 7852679219)) (node (lf 89620399390744) (lf 7674728341350577111096) (lf 89620399390744) (lf 89620399390744))))) (node (node (node (node (lf 1597573) (lf 107212584501272) (lf 140750642249788) (lf 1597573)) (node (lf 11289668611578869858322) (lf 900803495874592792) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102762974726248130400632852) (lf 1135017065582559304) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 7231952413996934955016) (lf 16443662549) (lf 16443662549))) (node (node (lf 147335430619140) (lf 1008913531800387648) (lf 147335430619140) (lf 147335430619140)) (node (lf 136901614297241) (lf 1008911876090232862) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827019) (lf 127558314950668) (lf 1827019) (lf 1827019)) (node (lf 14020088509751603462204) (lf 140751447654412) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12282175639) (lf 112161729937484) (lf 12282175639) (lf 12282175639)) (node (lf 125908377247941) (lf 1135030262943416416) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 1071979318270083114) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 8560226089090658467876) (lf 3227943) (lf 3227943))) (node (node (lf 2617548809) (lf 138548129792112) (lf 2617548809) (lf 2617548809)) (node (lf 100344827939109294114897932) (lf 9298077847537477845046) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 1098994320709419076) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162467) (lf 1071953475719888944) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630618117) (lf 13086605342) (lf 1071971073275052112) (lf 4630618117)) (node (lf 16443138197) (lf 1008889886931681304) (lf 16443138197) (lf 16443138197)) (node (lf 1777875) (lf 9298167936022699835476) (lf 1777875) (lf 1777875)) (node (lf 16712130803) (lf 140750240153608) (lf 16712130803) (lf 16712130803))) (node (node (lf 113259362508938) (lf 112163273179212) (lf 113259362508938) (lf 113259362508938)) (node (lf 1126004372998013082) (lf 1008922871206674462) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305045) (lf 116008409333780) (lf 15101305045) (lf 15101305045)) (node (lf 141304157634752) (lf 8707655914397899292686) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1269787) (lf 136349106503726) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 954868679756480558) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 1098994319367241776) (lf 7449944167) (lf 7449944167)) (node (lf 3522871) (lf 8707655927592038826022) (lf 3522871) (lf 3522871))) (node (node (lf 7046832137) (lf 819749700382408728) (lf 7046832137) (lf 7046832137)) (node (lf 12322920481182758551622) (lf 7600959380553625829434) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449960495) (lf 140753864745076) (lf 7449960495) (lf 7449960495)) (node (lf 3506545) (lf 9002947953457562779696) (lf 3506545) (lf 3506545)))) (node (node (node (lf 10134560903) (lf 105564660326464) (lf 8781713142954398154832) (lf 10134560903)) (node (lf 11437512781245968597014) (lf 138550008840222) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 5973385289) (lf 1004399483054063624) (lf 5973385289) (lf 5973385289)) (node (lf 136905641238713) (lf 792711602964119564) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422740499) (lf 1135043458626453624) (lf 3422740499) (lf 3422740499)) (node (lf 1441187618913452080) (lf 11543642158) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 193520556802128) (lf 140752454975524) (lf 193520556802128) (lf 193520556802128)) (node (lf 3547567) (lf 1153052356020912142) (lf 3547567) (lf 3547567))) (node (node (lf 1288046537603203086) (lf 954865385248292922) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 119310502109321) (lf 954876376337989678) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820872) (lf 950367285863284792) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260741) (lf 1153049059096592422) (lf 3260741) (lf 3260741))) (node (node (lf 97318390292645) (lf 1008889885857529880) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434573) (lf 7822320312737077985344) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856716849) (lf 6125057697579801018376) (lf 62129856716849) (lf 62129856716849)) (node (lf 3391869) (lf 1153049059901898802) (lf 3391869) (lf 3391869)))) (node (node (node (lf 110511187370117) (lf 1008913531129298998) (lf 110511187370117) (lf 110511187370117)) (node (lf 9076653868811560468630) (lf 1008906378532012062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564270233) (lf 1098994316682887176) (lf 14564270233) (lf 14564270233)) (node (lf 1007723) (lf 104465953128460) (lf 1007723) (lf 1007723))) (node (node (lf 14295441557) (lf 9664053278) (lf 14295441557) (lf 14295441557)) (node (lf 1614019) (lf 105564659908672) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 1098994318696153126) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 1153012775078117412) (lf 3408153) (lf 3408153))) (node (node (lf 1466531) (lf 109960827371592) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 7822257256844736544822) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 127558314950716) (lf 16040960235) (lf 16040960235)) (node (lf 3391829) (lf 8560172049193664806954) (lf 3391829) (lf 3391829))) (node (node (lf 61026049810471) (lf 7822257240352062128152) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085556881) (lf 1008911877164236864) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007157) (lf 7674611221371986198536) (lf 2007157) (lf 2007157)) (node (lf 10939924526) (lf 1153029269094957112) (lf 10939924526) (lf 10939924526))))) (node (node (node (node (lf 1204363) (lf 878307490654584856) (lf 1062977062656868412) (lf 1204363)) (node (lf 12550856883) (lf 8265060162915189489688) (lf 12550856883) (lf 12550856883)) (node (lf 8117540287063797563540) (lf 9298113888429124780108) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114405) (lf 8781478916191355863048) (lf 16712114405) (lf 16712114405))) (node (node (lf 1207006482449645572) (lf 107215269527616) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1116998273120780440) (lf 927851479636181022) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2056403) (lf 17181696012) (lf 2056403) (lf 2056403)) (node (lf 1153060609606975724) (lf 140753461166092) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1253401) (lf 11543904368) (lf 1253401) (lf 1253401)) (node (lf 8412634141899923931268) (lf 954863182198259758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 950360688256548912) (lf 6778560549) (lf 6778560549)) (node (lf 3260715) (lf 8707908128071660404772) (lf 3260715) (lf 3260715))) (node (node (lf 7046832167) (lf 819738698689265688) (lf 7046832167) (lf 7046832167)) (node (lf 130306155323589) (lf 1008906379606097974) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 140752455336016) (lf 130307497500845) (lf 130307497500845)) (node (lf 3342691) (lf 1044939578966605872) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10000343173) (lf 105564055535646) (lf 140753461821550) (lf 10000343173)) (node (lf 16443023509) (lf 1134990677303492632) (lf 16443023509) (lf 16443023509)) (node (lf 1777815) (lf 1117015860944175200) (lf 1777815) (lf 1777815)) (node (lf 16577781943) (lf 8560226073697495678984) (lf 16577781943) (lf 16577781943))) (node (node (lf 97316511015049) (lf 113262784806990) (lf 97316511015049) (lf 97316511015049)) (node (lf 1423205656265465914) (lf 1117015860944044062) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 14832804045) (lf 950352990869733412) (lf 14832804045) (lf 14832804045)) (node (lf 1157563659344150720) (lf 8781451897892126474254) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1269907) (lf 900819990696493110) (lf 1269907) (lf 1269907)) (node (lf 57729259970569) (lf 1135012667535654958) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 1004403883919212594) (lf 15638257863) (lf 15638257863)) (node (lf 3244349) (lf 8560118003799113007142) (lf 3244349) (lf 3244349))) (node (node (lf 10994736881380318601250) (lf 918828892184739864) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12322920480632667160590) (lf 9298059835337991585850) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 110620845065368920025317422) (lf 828737101985054728) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3277173) (lf 1153049059767681072) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11208351879) (lf 123158389948512) (lf 8781713156148537688168) (lf 11208351879)) (node (lf 101717107859607) (lf 109955994992670) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967257) (lf 1004403881100640264) (lf 8120967257) (lf 8120967257)) (node (lf 136904835801273) (lf 792723697592205324) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7748434236364146507923) (lf 819738704729260056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691389105) (lf 900819992575541302) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746397716005191888) (lf 1004399485067329574) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3244301) (lf 1153022669609173012) (lf 3244301) (lf 3244301))) (node (node (lf 1581201) (lf 1135009370343440442) (lf 1581201) (lf 1581201)) (node (lf 128107132035209) (lf 1008922871206674478) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355080093924) (lf 1044957721445335096) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457353) (lf 7231916403891613597738) (lf 3457353) (lf 3457353))) (node (node (lf 96768634470564) (lf 6863008534118911098904) (lf 96768634470564) (lf 96768634470564)) (node (lf 53331750395977) (lf 7822338327135587500096) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 8560027915313891016712) (lf 62129454063665) (lf 62129454063665)) (node (lf 3539325) (lf 1062950674377441336) (lf 3539325) (lf 3539325)))) (node (node (node (lf 900803497552822404) (lf 900827140340645946) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 66524816023607) (lf 864793387331960862) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007709) (lf 122606955347980) (lf 1007709) (lf 1007709)) (node (lf 16980598971) (lf 1071957873766367244) (lf 16980598971) (lf 16980598971))) (node (node (lf 14295408773) (lf 109960827043870) (lf 14295408773) (lf 14295408773)) (node (lf 46734412161093) (lf 109962706419784) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 950357389318963242) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 8560081973902582349860) (lf 3359007) (lf 3359007))) (node (node (lf 15369347237) (lf 1008918476381487180) (lf 15369347237) (lf 15369347237)) (node (lf 13893197963) (lf 9297996782744185028662) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 17180549180) (lf 16846282987) (lf 16846282987)) (node (lf 3424599) (lf 1153049059365027882) (lf 3424599) (lf 3424599))) (node (node (lf 1450033) (lf 9297996766251510611992) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 1135012667536048192) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 68727597867093) (lf 792708305234821128) (lf 68727597867093) (lf 68727597867093)) (node (lf 107215269789760) (lf 1153049060304551992) (lf 107215269789760) (lf 107215269789760))))) (node (node (node (node (lf 7158066364012550996100) (lf 954870333587488792) (lf 140753326932028) (lf 7158066364012550996100)) (node (lf 16308986035) (lf 7822347312344609701912) (lf 16308986035) (lf 16308986035)) (node (lf 729159) (lf 954876378217087054) (lf 729159) (lf 729159)) (node (lf 9298276040563618513108) (lf 882780298319200264) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 25840603750407) (lf 918844288233209928) (lf 25840603750407) (lf 25840603750407)) (node (lf 11585104750433446281242) (lf 1117002666804314142) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 2056347) (lf 1004396184921784334) (lf 2056347) (lf 2056347)) (node (lf 1153060609204256988) (lf 6494001589552452780046) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10330573028832560988180) (lf 102264245534766) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 5302198343) (lf 864793387331960878) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 122608298623024) (lf 15638241445) (lf 15638241445)) (node (lf 3211569) (lf 1153051257985663012) (lf 3211569) (lf 3211569))) (node (node (lf 3825606693) (lf 918817891967811608) (lf 3825606693) (lf 3825606693)) (node (lf 990906280989769924) (lf 7379562422871689527354) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1067481769849749676) (lf 1099005866588143720) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3260781) (lf 7674728336952530599984) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13221666949) (lf 113262784528414) (lf 9003056050843736145988) (lf 13221666949)) (node (lf 134152365310100) (lf 105564659515422) (lf 134152365310100) (lf 134152365310100)) (node (lf 1827015) (lf 116007603634184) (lf 1827015) (lf 1827015)) (node (lf 13872496543863466033208) (lf 1153035862943596552) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 114910844559503) (lf 116561319690324) (lf 114910844559503) (lf 114910844559503)) (node (lf 106115691405495) (lf 1135043453861691422) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810637) (lf 1004400584444756004) (lf 1810637) (lf 1810637)) (node (lf 3227907) (lf 1071961174449176590) (lf 3227907) (lf 3227907))) (node (node (lf 12550627467) (lf 1008906381753581622) (lf 12550627467) (lf 12550627467)) (node (lf 99135754527527676485877768) (lf 109958679560238) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 1044957721042681906) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 140748628918310) (lf 3375425) (lf 3375425))) (node (node (lf 129205167038635) (lf 1135001674298916888) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297862) (lf 9298113878533520130106) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040935630) (lf 1062924286097981448) (lf 16040935630) (lf 16040935630)) (node (lf 3408249) (lf 1153052358302613552) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7305658333200028598407) (lf 112163272884270) (lf 1153052362329145452) (lf 7305658333200028598407)) (node (lf 135802505322675) (lf 123151745138718) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901657) (lf 950367282642059272) (lf 8120901657) (lf 8120901657)) (node (lf 9187586568371679461560) (lf 792726996127137804) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1243006692703223812) (lf 918817896531591192) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 141300197744817) (lf 864793394579767354) (lf 141300197744817) (lf 141300197744817)) (node (lf 942187) (lf 116009617293350) (lf 942187) (lf 942187)) (node (lf 3162383) (lf 1153049057888632852) (lf 3162383) (lf 3162383))) (node (node (lf 123158188458128) (lf 954868683783176256) (lf 123158188458128) (lf 123158188458128)) (node (lf 8560226109437932765320) (lf 123152819290158) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136355080077512) (lf 1071979319209607224) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391821) (lf 855785095679115306) (lf 3391821) (lf 3391821))) (node (node (lf 129754184655012) (lf 8264961083723387158552) (lf 129754184655012) (lf 129754184655012)) (node (lf 12396716465226540220488) (lf 7822347334334842257472) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13577312605488242360368) (lf 6494001586253917896712) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3441023) (lf 1062953978012991544) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1006739467) (lf 102262098124858) (lf 1006739467) (lf 1006739467)) (node (lf 4362543129) (lf 1008908577555300382) (lf 4362543129) (lf 4362543129)) (node (lf 614427) (lf 116010825220108) (lf 614427) (lf 614427)) (node (lf 2072701) (lf 129749620326412) (lf 2072701) (lf 2072701))) (node (node (lf 2080579607) (lf 9664593950) (lf 2080579607) (lf 2080579607)) (node (lf 97926681079912863791333380) (lf 1008918478260535372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 116011228807210) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 855785095276462116) (lf 3490079) (lf 3490079))) (node (node (lf 127005875298439) (lf 1008922874427998292) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162629) (lf 7822284278442500816950) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 127558315655272) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3318163) (lf 1153019372953288752) (lf 3318163) (lf 3318163))) (node (node (lf 7583834161) (lf 7822284261949826400280) (lf 7583834161) (lf 7583834161)) (node (lf 1728707) (lf 8265069196502723313736) (lf 1728707) (lf 1728707)) (node (lf 13724918087124272316500) (lf 8781442887394336833544) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 116559172468820) (lf 107764890763324) (lf 116559172468820) (lf 116559172468820)))))))
set_option maxRecDepth 524288 in
private def p30327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1146fd816909de14f40e68e3b010a07ac6e350d59b76037e0228dfb046e08cc1168dcd1c22381c01582cd02ce033415a87350e6e1aec36087210dce1c4c13c80dea19b432c29480451bf605a40bc8237046608b40068dcd1c22381c1668167038a0ad439a86bb219a1c846f182450e2507160b482990389432e2af8def02ca01146fd8e2121960e9c38882330d76384439a82cd0569432e6f7829b2195157e6f780451bf6157c0f190d500ae371a86acdef008a37ec0b4855f03ca061429e8e3a8f471b4c04746c98d921e8a869ce391bf6174c8318e371c7e434629986490aad1c3e360870e8f2f138c3648796a19f166c859c5710ae61282563c56f0b751ec612d8e2a8dd7140400f817f0a02007c31b811304d90e9e6dd81c3810206d2022d0b302d2070c85a8def1c5601140bc800b0302096c70383a7053638821d3d0b3038642d46f78e2b02d201140bc800b030a14f471d85690302096c7038dbb0102090c86783a71b9a1c4c39186c10e2a06ea022c3a71b9a14a471e90b30386290c28f835f0dd62b1c7088e370c76140c27290b51bde433c718803305da05a40c18185008a015c6e380831c56096c70380cd0bce00242ff87b10d7142d60b490cd02f2139427390b4a19f42cc0b4816502ce37bc70390cd02f213942738183042e071a866c00b001a061427781c88f631f243d848538e6a0ad2392c57503911c4e066820e8387070c715470d8d861c9235ec13b05590a9e04082b5036a0826864873483870a9c71e82091c4238e40e18def0ace378c0b183a71b9a42cc5638e11045a381c06682450536083c39186c10e2a214c0dd41c3854e38f410485291bc642cc0b481791c7205a40068041039236ec71883a10af60e140e18e3a8413378c1538e3d1c7e14a40b190b3158e384416f86930b3a15842b785751c7637bc29881ef0412371c041804b03721c4c35e870d02fa0914865c22d1c0d431e86486d2a1630bbc020852b062d1bae20284091c621b1e17780410a560c62153cde321662b1c70882a7033638da2d1c6c70dd50a9e1d38dcd2166290c71884090a26431c70385ef02d2147c0bc800d1b7638fc57e82a7219637bc33f80810b460dec8584afd9b7638c46318e3907420e1457e84bb0839432e8598a431c620e9c6e684090a3e431c703816902f236ec71f800d0a26058c1538def010242c41bd859f09de15842b785571c7618e40f7860303721ec4864c7c90e210a9e2ba859d03961a541538144a18f058c1d38dcd21662b1c70880cd0bce091410987210d761d2c3d88a431c620bb42898033081217fc18090c58c7218ec198855d1c6d082605d8208874f42cc0b4803d074e38e485ec52502f10e9e6dd83a71bde00f4859816902f242cc5638e1102d21394273851f1c6e066c6f190b5830a00440e443a7810242d471043a1874e12241d050b7a1120512859d0b31c6214ac0ea8e391c4236ec0e78def02ea02042b390b51b9a42dc703822d1c7a143471e86831b9a00ac040856718c642f4861c58b2183025c85fc7a10db71dfc36d50bd85de0dec18b831b2177118c85cc4bb083142de01582ef0102059414d80cd03761c4435d86d30dca025c071837b080a0c6a85ac56702ca08c411582371c22381c71e829b0a1a1a0c2f381bb0e221c5435d86c10e6a1ec439182b70bfa09dc10850b39b76073c6f7808103aa38e42b381651c42143c1c2802f2162381c14d81bb215342a438850b1805e0bb4115822d1b9a38f42048097060642be36b90ab8f761d32854c6bb21552b1e0b48a431c622b1c0068021007a373411282331c0e38f47108167019a179c20480e30dca1aec390821505320a6c0e28dee95f7020404b4ac7948638c40b481790462089411984e70a0614946e68e071c7a388471c80cd0812059c2f386830c021ec435d8721042a0a6414d81c71bdd290e0b480410a5605e2429c0811b75070e563885303de07cc6f78dc7038602140e241c38af638ec2be8c6503862b1c52190af215237ec85880590b6a0efc57d47058f761c12858c0bb015942be2bd857d158e290c0e184ef10a6015c0c48e2b00ae094c15f8e211c222ba405682cd017637ea521cc651b8e0f0c57d80a3148542b6288803102e542ae36980968f231b043c884e2a153378c42981f7158e157c0f381e91b8e38ec04290a78af607222d0c5a109ce168a058c7db0ded02be05780110161429613d828513b1428e82d863b1ff542860ba80f50481427e0428575039942762b785c2a1370b543e087c30e851d5e3d687568abf378c6fd81e11bdd15762af84e50ab9426626183e306de0f0283ec4c520f90d0e1a683430895425e2bd85bc990b3214643844aa12b0b1c6625093a11a16e2848c2b106cb19ec33c850086bf0d94219835ea11f0bbc2098527063542362bc85770941422e237812ca11304dc09c801ea10f1e0c842c7d10edd1d9e3e887828d9b1b343b3508388561a8a840c4c506460dbc1f083c0a0ff130c1f3907d86460f1283dc32309860f9c1e0507989860fac25884d6a0ef19dc34e50759bbe37d40cd8dfc8b8315ec0e645bf8b8213bc2df50738dee1f6c3765071826a19c40a5906f8d460aae37f878b0fc50aa6155849f055141b629785690b6d41ae2c785950a0141a622f827d0c7d419e22684a3099941960848148a0c738ec71c85c91bf5) (ReplayFast.packedGroup 6 0x44be839811ea25b03fc87a407b864e112a03cc079001601ea895c4b30d3144a629991278a321562892c4230999448e30486170a0144860fe82d4a23f085c154511d8cd60acc345511b842e0ab288cc5ab0d49445e3ed8780a22b03fc3ed86f70291444e266878122231f6c887c6f70fb243b2377c45307f61bba397c7490e5d44363c4910b8f161d12877d0ef0edd4426333906721fe441e3c091058fb61f62881c217051609a2880c78120cd43fe31686a2a1fb116426650fb8fb61cfc16850f98f06133287bc32306c51f3e3e887cea1eb04d40a447718f861dc2879c3fb089a103c878d08720cd437633390dd0d461f3c877c7d10fb91bbe207811f0ede1f4437750eda1060522875c68b099a1d9e3b387cea1d3085c13450e78c0a184428050e58f161bfa871c7890f161f12870c6f721bf1f6c39f50dd8cce1a2a86dc4630976105a86cc4b7060a105a86ac28308be0482862c5410a7e112a847c57b0b75061e0b58541030d418e27d84ef00a20612379c7c50f161bca71ec58d0e0538e628c85569c0f14741a1855a8f6f15ec3db47118e221672044c0890941378e236844a9b9b15d40e34dc78a3214e42ab4c6382de096c29c818298c315bc0ee4afd8ad207c404181b8958f14e438f47b980aa112a39cc7a50e711ec604181ed03711e8e16f820a8f3f096c3654799810a07223a8c4c10d311d3686487028e431dfc3a8471189ca16ea0b9c16102e51bd60c88de28dcb14d428042d785ae082a2c3c5c50b0d1b56193801e8d9f0bb420483008d9705bc27784f70312004c11146c382de004400b818909e2088a2c3c5630b0d1b0603f808e8d77118c22546b9805a1a7e0b0850b02e5061e02e81868cc700fc847465b8cb610d433146978f761e62342c13f027a007a300c533158d17fe3e586d48b471c4435d873505790c0e27b85ba84131ae400442018a4a16720e2c6830575037e176851308120c0a022c39b072a1282010c0df1c7a01147088209040200f46e680df1c7a010471884091c42008400680451c2205d41128e0702ce033407186e50d761c8410a829b038a37ba2c6c7c90e41157e09084dd8d9e1bd2100c2011c7d08262f382251c0d08061008208874f126c1d142a78c02038c2d187b8840308046e680451c22388406f8e3d02d214940bc81d3044a37bc2af8e0702ca0a6c2f380cd042a0e9c14ec7230f761c52104c2011c7237340228e11044a381c71580451c220b6c10482990589082606680df1c7a179c0b38e210d06085439086bb0e6a0aea100c04504623842070c69709161a7a022ce2101be38f40b48c6318ca36ec2c68525008a136426d84dd0a0e144c71b8e311486074c6f7855f010206e438887150d761b04369872301c237341158e070536084471f8243048a0a746f140e19b760204015808e808b318c0228dfb01be38f4100803d1b9a01047188409035a38dc17680211c7e1634292816918ca064c6f1829d0a721564198830101c21ec470342019c42037c71e8e3f0b1a14940228dfb02d2318c63285ff03a637bc2af8165041208ac70385e705360e9c38a86c10e46084412182451bc6080414ec539030e155c02d805d0ca6191422542099b7616342ff81d31bde02040b2855f1c4201146fd82cd1b9a00ac153829d041206e4340c7110d761e8a104ce2101be38f410486850d0231842b4856d09061dec36587dd0d4908262c685251b7601146fd8e21059a037c71e82090e9a17fc0e9822b1bde157c6e68165010200ac15e87350e6e1ce435d86c10d861c443da86d90372025c26f837b0c0210142048e3106370bbc18d474d808a37ec71082cd01be38f40108041007a38c46e682ed08120af439b86c10e9a1ed418090c50c05082613880df1c0e08242ff803d047908260b3858d008a37ec71082cd03a637bc2af82088e9f0174225458d8e9e010417780451bf6388416680df1c7a38e43418afd02ee14342c6837b063642c420284630f3e08ac70385e71b8e18023cfcc63217116360228dfb1c420b3406f8e3d1c721a0c57e81770a1a0af439b87390d821b0c3da879f0b16163426f90d49c771e7c361873905791ede29985ba8e9f01146fd8e21059a037c71e8e390d062bf40bb850d1b7638c4176802f070a38ec6e6822b1c0e179c3a782ff06621edc361879f0b1a174c8318e3721af14cc2ac47b79c620bb46dd802f1c720e1406f8e3d0a1a01146fd8e21059a1a0c57e81771c7637341158e070bce1d3c17f83310f6e17f431c863b1c6e156c29c81931bc51d3e06f8e3d1c4238e4341850d008a37ec3a6874f0d821b0c3ce87b70b1a43562fe85d320c618e471b90d38a66155a866c74f21971e943db4e3b870a00bc17686830a1a102415e830321561cda57ec0df1c7a290c2ff8e31007a37342048afc84130a6c1d38209056d371e3da86c10e6e0af22ffc0451bf605a40bc851f040306b471b40e1819a179c0b3874b0e9e1aec36187210dd21edc10985ff04fa038206fce211b76037c14c8e3b008a14a486590cd03a6434c6fd8169040202140e684ef0e3e378c11981931c211c7e02b8184840336ec0228dfb1b8e01fc11b82331b9a384401582cd011e080436a87cb0e3d38ee86580451bf605a486a829921b2378c86b81850022015c2e08dc703d638ea86cc0451bf605a40f481e71c76371c04285c0a1af)) (q (ReplayFast.packedGroup 6 0x1c7a428c16d213d213e29e90968b8305b42e0431385de0c4a18cc2ef063117b620085ec81af100c06b417982d205e20c4c16b0311135e26184d6830b05ac0c2418382d6060a0c0c16b030110761fe841c882f0ff420b441b87fa106a1bcc2f306f10c561778314862f0bbc18b43c1898a0f02197c2f1065d07360b681cc838f05b40e341cb82da072a0e4c16d03910f0e26283c2877f13141df43c5898a0f121e3c4c5078d1f660108dd4844705bc111476f82d62b1a394c1cf21691bde23490788de31bc40ac890a8de31ca457889b315da1f64573884f00ca116425190670f021e0c3c287db0fa21f0c3b786f1158609e456a8a3f0dee019407f811d01b221448968ade95874824090485187f604ec10b823d028a17bc25f8ae90815213e575841988ca10623ecc46d15da42f4887884f10a21f6457984c108da185432e865b0d3218c42a991e68fb3419c3c087db15de1f643339119158542f623690bd221f2bac20cc4bb07fa03e420c50bd947e2bb483387810fb6213c07f920715e613048878adf0cee46bc56a8615042e42f28d7c62d235d481e33f86b2a3ef0c94225472995da2bc48fb8729136547fe1ed858320a11ca622c8af305162b5408182710e51473e1b483888e53129c26687810fb61ca48e744198c3210628fec45923fe419a8fbd1fd23ed48161b783a2a3fb119457589b323fa2b9c032827108b20a2c56a9067020647fe2af878ca3fb11b48fbc9b304e20a2c8d48ad515d6419c3c087db0e52040c8e7c62d23ed2bc657689b315e2481457984a7239e129c1428459240e47fc8fe520ba32218fa8ffc5f715d60ff48ff5207894e0a1422c846315d617dc8fecaef0a9247f2902caf1136648149058ae6a40b2bb49038af1136646a4902520795da481c578520595d6419c3c087db2409482e31191f3241303fc51f520788c62bac83387810fb626cc902c623147e03fc8d752038a36187c900c4f10aad47fe25d85ef01f210628d4c4bb07fa03e48d451fda1b2190a8fdc4c50646112a8fcc347089547de0bd8ac295d30bdc57447738ee61f528fac51f0ab1473e5738789a1fa1e243c2878b0f861f14378845f050a01942a691ce84f709ec312863ea36f03fc8db51f388be0a14032854d0de704843798640873b0dbc25883e3073947c607f8148a3df185432e51eda1be0b528f5c0d9228947a639f82d2a3cf19d43398500a3cb12348f1c49f0d391d563e187548237458c08d51e188ba04828e7d1cf0241477e32087bd23bb1f6c3ec86a28e471eec39151dba1c61902898c6330c2a44c28ecc67121fd444e88991d78846108483751d58c660a3c33051d38c2a0a5432d51398bb20ebc2c09138a3a3115c3389112a30b1894320507588ce41d2206c3fb081943668c287c0882b105486c830b0b3d473e2158640a39b0a0416a51cb863e0cfa85ec69d047608f401e90bca28711948a151c984e6471e0ff82d4a38b05a411d51c385ee0cea8b9c23b22e608f28dcc623050203fc22f91b9235d1dfe395824e8d8b00243bf86c4a0eb187483a50a782da429a8e0c0ff023d46fe1fd80d9081d1dce3c587729bcf390c6ed81911bcd1d863ed8760a2db19dc30a86988e4b188c8b6412382da1c9208dc1230846046a8b6c5ab0bbe1a9c88287a8a2870ff48b650d987fa450a3d6c3fd21b11eae3d687aaa37b10dc224865ca37707e416a516d8c2645b2567c1ff03f22b3a899c73f05a941d61fe84b922651d2679681b120e91c763a4871ca3731f6c39f87bd0dda0b5432081af024105ee0bd824ea36f19ac870c62320dd0b4607f82d121c243d23a0c7cf0e81466e8cd863ea2af03ec8ab51b5888e111413451b386de12828d8c6772235461e1fe84bb230d45fe253866722fd46be37b87d90292099e24086a284cb09942248266a2eb45d431e506fa0de0522887c671221d46b6245848d055946ae1fd85f7081d46a630e8418a34f0acc16851a58292438416a51a3877602ba8d0d0df05a5467e10b82890479467631e86a10b8a1a1a8cdd0850f7d466631190dca1d7115c25390eaa1770ff485d47338fa21cca8cbc3fb05ee102a8cac7db0e51464e3df863ea32344143de50fba1f644fa8c7c20d049546363ed86f70fb2462e8c59064a21b443416a50b987fa42e28c5c48121fd46261fe918781de119c20c51858f861e1426650fb8dee0acc87d47478e921d1a8c1c7e10ecb1eb43b251818c3a12e434c517f8d4645f688384cca2f7151c320510f826a443a264c45507ba13228bcc401094145de29c8558a2eb109c19f517381ea05e28b8c6330cb945be33390fea2b3199c8ac9064a2db12e420c51258e7e1d143ed878b0dee1e248928148a2d7445487e51698f1a0524380c7490e01459e125872b8f861caa8b2c11f22c71e148b0c7c30de1457e318862f0a01457625a9144a2b719c489f9159855643fa8abc0eb003d455626091538cee1a628a8c73f0e8a1f6c3c586f70f1205248a7c4790999437e86f87d88f6b1eec3da514d826a132c88ad1150f01445e88b86f6a21744bc0a446ff8dfe442c169514b87fa12dc20c51498276451e25f8144a28b0ff420c5143860a10528a0c4bf07ca0dbc1cf513f821243d289ec4a70e7e1e043e682d3099e1754346513b8a32167289cc367074944de1fe8414a26b1e2c3c4513381de1062898c28b0cb9) (ReplayFast.packedGroup 6 0x10420b52c389e613e42de52a58212189422b92c322f74a94266508d8efa4584846509f88ae0f7484f917aa603129c26546e98dd2038a97fc45f023d423622f908d158d4bf623e83aea11b423408f52fba0d61a6a8c8c63f23221a8297cc32307760d8a97bc377003d1eb623187aca5eb19ac34552b78ce24ada88bd11720c94bce19580ab078143e625190f8a5e312f4977c5990d354bb61dd83f4a5d70f34974c36907654b1608192c4a5cf160c335868ca25f04248979064a5cb075c42881dea5c7151c392435388ae0d4a885c0ff22154b8601f831aa5bf16a44f652dd88ee133296dd10709950d4e228845f144d0d161a9834508954b6629b853508954b5e251840ea5ab28ac22c8c2ca553146c95452b7a56e132a969c4a90ddd4b46081811ea59f369c3418daea59b0bdc206520b8cce482c35152cb8c7e438c26552c988be1df48b086410856047a963c00d03914b1607f8a72a58711e423b906ea58306fc280472f8e5e1f928cdc4510bee12ac8cd52bf958e4af68c891d8a2cf459c3ef4a3f861a03dc51f52a1a5420d6a95dd0c903714ae615f821723594ade8ee8780a56b45843c29066a56717dc31f52b184f23f9293cc5ab24f247c2957c7cf0df10a361469170a55b021400f52ab857e0baa954c51901c11dee3bd874a840315d410052a7a0ce4a968c68780a54713048b652a180760c6a94fc2f309414a3689a9066a14b42948719066a4eb1bc40ab9275122d49fe316917ea4fb128c2655117a22e419a93ac6f102b649d293cc2ab0d4d49d6378927924ea1bc493f927d1372128c4c9928f251949f6378927d24e94a76260929b8d5645b293ad27524f21bc294cc5430bbd45d68ba81190c8549d637892750de2419c3c0910502ae246c5768904a52f15f404581c8a1d310dc21a82bf21d14a5609a814aa5271cb439590e525231f7c8c5528f826a19c4889528da36226c293ed27f02ae49d48338781016249f48d8c13b057e46c293fd27524fe4402945c229055949f693e912d121149fe88280b124fa462c93f52898ade1402943d0e3158d4a1639482a8a5070aac8965209801a48228cec6670c464672940d0af05fd49fe0ab8906a4fb055c476527b83423e1a93cc157122949de0b987530e1549d60ab8912a4e7148c18b432f865e112a3e9c7d30d0d49c6084916f0c5a10b43ef43b185ea0e920a3c3b1028d49be1b983a4a4db1c043e3526ba26a1332934c44506c5499e19183bea4cb18bc2f65263893a0e8a930c5270631497e18f8dcca4bb128c22683d705ee481a92dc0ab003d43e687c840ea4b312fc8a0836f24af0c6429183a2a4ab48ec34e436b86da0dac85a5253844217b28bac7550efa45d2928c52b0635493e3b28786876310a41d8490b879a3732378c6f102a2242a926c2f50819492e88287610cce16a43508427076949262b7859ea48f126c34e52458a6616f28cdd19b081d1dce3b98686a4870ebc920d1830d4148fe260923d81f2051291dc49b074948e609d8677246548be3338623245d48de3b286fc80f7015403d5235a3ce1282919c69b0d32128429085730b3d46fe2f791bea46310ac31f522f8b521a82916c3710a0148ae31a821b0bd946a623091a88f9311843e4514d8c461a82088c1112299429e04290a6a437486c87f52298ce2489e31186a2a3d70bd41d0508d8bde47aa1ded08d077a0de28c2c27d2309489619183c0a447118c8d4522186e60e7a90fc10304fa048290ec62322fd45d62fb854722e91f0e08987c2a4371f8c90cd0e50299485e23586a909ad4856097921381b20512908c6670d0d483e2f7869ca10f421c205520d881a43e684290f8a41312fc85b5207881a42143c184ca8d9b1b343d751d581f2187a8e8c623236f199c35151af88b2134257ecafd06c1464e2a1865ea29b086406b510f86de0efa879c5ad0769436e22985f70956103c37790850856464a85ec4cb210e103a573cae7083942d63628778a15b160c2ec4dd58efa375432182f50bde1072852c5f7158d427e87184d08c87151c321507981621e0426850698cee0ab26eac7550efa151c19d84270c8137361b483ae95fb111432f4af3807e0c5a578c5ab0d4d2bbe1c984a095db199c88c4aeb8e121b6c04c4ae98c66197a573d0b104811f6e2d283c48fa300dc01d84168f97014c22547c9895e135a3e1c111003d10561fe84148f8304d48db47bb826a47423d9c62d02f51ec622c914c8f4f128c87947a582d637322c3c5050b0d1e560b68dcc8f27058c3d8478b85024292389c1670e25070e0b281c282c30584856421382ce084a108c167042108560b38214841f059c107417d82c605f20dcc165037106d60b281b4837705940dd41b782ca06da17fc2ed05fd0c06176830085fb0bb417e441187f61042207c3fb081d102e1fd840a8eb31e2c3ac40098f760022373c7bb0dcd1b463dd86d08f1f1f2c3d9442d8f8610b23bec7c30f811afe3e886be8ebf1f443af47778fb61dda398c7db0e611cf639e87a68ea71cf43a946e98f4a1ba23bdc7c90ef508263e482088dbf1f2436f44e38f26138a3bdc78f09c51de63ca84e289071df424147778ef2120a35fc77b090510b63bb842c80131afc0044adf8c462b56338813520dd2b1e3129068958711c48ea4a3f87fa436a06fc03301bd26ce0b28afc8f3305b43cc471f82d6))) (q (q (ReplayFast.packedGroup 6 0x2c561018c4d03e2247c62e829b18c6314a52dca5b1abd1c3e26285bf0406073c0e8870f1abe333452dc1a7034a36749cd8c6c8e1f4d7c26284c30e1e356c64085630a2200b40b9870b0d92162c1bd838307ea354a387c4c50986069c0d2870f00a2061429c8c8f1b3600b42b1851102e61c2c364858b06f60e0c1fa8d928e1f13142618c4118d600b42b1851102e61c2c364858b06f60e0c1fa8c6485bf328c64c81a7034a32a49cd8c4282fb35240be84c50b7e0b7c1018c710e1e131422084c3088610c449685a914b62d445aa933f16a64a9458a82dd04d91c3e16e8d8085bf0b7c3878cab19da07b4687470f8e1e07cc0f78c9e8e1f326c0f88cd285bf073c3878b1d19c60b7c6784b1d83e6328c0c68c988e1f33b46af818d199905f66a48ca11a32335c0cd8d2702fa07cc0f68d2d26b233d20bec4c502fa16fc696417d9a92328466b804b04920b2c6388493090a14c40be89b319ea074c0a28cd71a3212442208443090a08ac11b8d1504d61a741228b1c82fb1c5438b870f0e7205f415b824305320b2468f4d49898a026c05782031a32355c6a48cd6a57715a40f792ba9a9306649674c5b9a3a316c9ce8d48a753015c0c053978922110491585ed043e0b2216dcd3305b6347a6abc4c51aae328405780570e3e060429c82871a4e34640d892cf816a313a6abcd57259e32a429c8183030a0a1c0288ca30356310a967c1ad035e328c6218287273d355e26280af00ae1c7c0c08539050e02d4633cd57259e319a9b7cc5d035e35fa6abc1af0356355a624cc49031606546224c499892068465a511b85d232b2638cc7122364dbc1748d86a6df31c433f84c326dd4e069b68d86a6d3158c2c4511b98e2124c33f8441088612146c3936904924e0488d506d875641b29c0d38104d14b3e0d681af18ad446e68f8d6f9a9a064c0d581ad19c34e846714cb38926124488d4c718cfe130c6b782c726c231c414582530d624e5c6598cf11a66062c6674cc3998634740c58ce0996735bc9b082c718e219fc261828b0d624e5c16282170532090c0e892cf199e08d4389cd451b4e32cc0b08e3d0e2531c66b79361058a06fc163821718e24ea29c2d38503620694664538598ce069c6224c7188861104135867f09864d4c9c293ab049203043598c71034a333a9d5c16d0cfe124422084c3086205dc9cb82370d6248ac9d2865ea75335bc33f84c30d6635929d3c25b27414e9629c937c9adf0b846b7424984924e9c9d48d19031a06949d253a784924eac65e4d6f9ade0b649d381f704924ea49d5ccc1032606ac65a939b18894ea60c5819f034233749cd8c56a74f0b646b793a9274e0b7465e53a985ba34629d3c18d034a0b749d2c24919ae4e6c62753a380a206129d0c183030214e40288c66a73f01440c04d6f892612449cb8d6f050e089415882c8a73b064c6704d6f9ade07546d0cd331aca06ac0d6819318e236849cd8cf09adf4e5c24984910882110c967822d05620b241358d651ade0b74699539783a6073c9cb8cf1259e08cc6998d651adf06ac0d68c7100a2061429c8da098b734746a481ab035a316c6b7939b80a24e6629c8184a59f4b3c6bd53979af634cc0c992cf04663592674d397273232d40d18ce8a733065c0c58cc8a72f32f4693819119ad4e5665a81e919990866220844304d2086410d86eaa7270cc41f9539185460b129c7c493090a4e140a2538d8d62333a9c5c7030b1a08429bdd37b0e114e266b282cd1a654e1e26186930d654e1626180ed02bd4e0e26186b4a70308ac0a2537f892612442208443055a09ac163537d830a0054280537b8db6023a9bcc17f04d54dde116826aa6eb128c947537380a24dc629e8184a6df1acc6c3536d8922130c24286b30d6a185434e536b8ad206e29b4c4c30d5a0a4c359536784761acc30a86b4a6c34d84163536580a2007a003c215000e1e5a9b1c4c3059a330466786550d694d869a782c4a6bf0ba4667535d8b2214029adc4c5109d4d6626292458af649129abc0850b814d561188144a6a7124c2428144a6a308dc0a2534f892612449a7527d889a49f29a7c217056131de63b81cf18f54d3626285bea69714f438f5349898a021402b80b2849309246ab8d1903463302124c2491a4e069c65e4249833e06b46644247849210ac1235347834606a46fa5345805e0bfc8578090a68715d40e88798a68302040f081b8a67f1aac8f74c0b8b6a1a925fecbfd18360f6c1ec8c0aa64315bc2cd4bfd87b60f745fe4125809e0494990533d88ca12e43099136a46b12f491a533b86a2147401d831895fb11b457e533988aa0f44265530188aa4c0299bc45509a14cd63389118a2d3107c214916909954cce1ea85a926621a8421084270996493c1d753318fc21f8c3b29135075e107c265532f807614741a88316a65b15d429281d30b3d4cae061839ea323188c8c8532981de105a993c1cd03ad4c963d58786a647148c29380e0a64300dc03b531f84820354111531d82a649d298dc8c70a8e228a98cc12700e54c5e0a084a0a62b1cdc3828172a6270a6c7b55311a6224c4c45283db113d4c4e1ee83d7115d4c4646288a307a622d285ec44d21794c3e25291daa61b3f2c1228f44a3b7115c2a491db09994c2e47383db11bd4c2622b84cc87670ecc23a84caa60f12942655305894a0f6c2655303807a) (ReplayFast.packedGroup 6 0x32842f18c4f0e76063c62d8cd68b0f14e40c144438886161a631c5e70429161e0d181a1031632a462185871935312664c8cbd0887110c16345e3898604ac05a815e8887130c129828902be02d46244441858e0ab215bc5e3056e0b2c249848518c6051411a8231087e11042218431190a360c662807f19031454636c02d1629318e16384c305161ad22f1c5e3056d316e29c82530305178e2498485028a08c42f18cce9593130c09580c102bd178e64b8493090a178c11a81448bc700b403f8c631b5d161e129817c856f0adc2f182b70596316c9c780c70b0e0b2c00382c518da13146d58d9707562b242d58b0498e3124c248935304560b14158872926fd319e28f8c76856f0b2c0038c71056e05a4292938726a608ac8b942b798b6319c63882cb056e4e1c11d825b058d31de01c817898e30b2c9b64c6d8922124c158935b26fd319e62d82cb092612446338587058a0ac49bf872904761a4c9b64c6b842e0b1a633c2cb09861aca62dcc8718b6319668f8d4d059a359a62dc2cb271e361c0608c5b02e231949c28d4c98cb01fc16584c30d6a19240168d8318c7145458a4c5b818e03041658007091e10fc22084c3090a10c49b693870d6a197c28c8cc514860d741cf855918a713bc2cf4c4d86d2199c9994c45989a311465e81a5189d31160d5819f1889313668c8cc10342315a620c7370e46084258ec02d00fe2c569bd817294b700bc360474d816a4e3a39dccbd189e06a469347138a7206222f1d3891af50b7e35a869885b71d340b942b7856e346465e818d19ad0ade15b8cb5033e337215bc193031633020bec53900a20622065c5670371001e06582df058e31c4003817d05b60ada16fcc71000e05f40658d6f05b70b7c2428431044a08cc118914505b6338c6c18cb11a7206540cb85e7019a31746bf933b1afa00cc2048513054d0b7e0c181810a720144633936f05b70b6416340cb82fa001c0fb8493090a032c0a282870882110c16d42b783ee0ada16dc22b04d20ade1708da08197001c065871302fa05dc0b481f705be316c9c4873b26c2074c9b640cb85be1c4c121817d02ee05d40b4800703ee31c462d873b058a4d849c88299037a06fc9ad82b70e6e1c8c065817f26fa178c9cb82110c1a0b6c6a140cb830a13cc29c801f0196083c69b81ad1a7d1cee220844304d2086c6a681ad035635fc62e906327491c4e16f86f38882110c136826b0b0f4e449b042df82fa0926118935282fb001c0fb8249269a09c40be8ce9198631242a1806105be0a1c14582890b0e062c9ca936309862cc452a89c5166a115c31180ff0de5161e00381f704920b7c145828702fa4e0c67842df800e05f42c3818b05be0b1c67142df800e05f42c3818b05be338a2c3c007212a331416fc1f705b209220bec17d0306060429c805105be33240d78c4485bf068c0d093a082fb07dc1248253198a068c0d0873a800f05f400382df26c2161c68c81d126da35922c3c17d05be4d8438984430882001c9c8826b26b605b416281bf037a0a646388493090a296c0ba8177039e074c68a8d2d1a56161c9be9351272d161e12184f30a7205fc00f8d270196161c10787230f39296e52d817d05be4d8438984430882001c9c8826b26b605b416281bf037a0a641218c71049208e411d8cbf199a07446658b15163a13cc29c817f270a332401b8587003e1e6c065858d041d2c760c2937d00a2146c9c24b1589861834304938c94b71c4c2218441000e05f416f9361272209ac0b682c5037e06f414c824302e2069c0d28249047208ec0e88a5b270a31ac6298c410a72146c288802d26fa05cc2f1938a94b7014401b818509e614e400f8d9b191e34fc0658511005a083c71e817285bf1c4c003844108860b7c1368d4d198a069c0d2873b9afe4e6c62e4713800e05f416382df1a9a33140c681a7034a338216fcd1f02fa07549c0400782fa001c16f82c71a3d0b7e0be84c305161ad40be8d33000f13142df800685b7131459b85b517c9001e26182db000e0b7c9b686b503aa0a2c32a8cc51afe06440d48ce3273e3172385c5a916a90b7e16d8d87000f130c16382c526c24e44121828b04a60a640e781d10d6a33c46678da70e26351464b81630a6200b42b18511046a05cc6d787030e16179c2c6800685b7130c6c082c705161ad46d542198a7a060a0bec17d05c60b6a0bec17d1a3a0ba46bd417d9a920b2c638817d043232841248d19269a34b439d8d270362313c028818105be33d40e98d2b1c76161a39dc219269a34b41248d49194205f41658c710a72060c0c28051189e0b7c63b807f00461c3e15e808f0db61cea16fc9b30e2e1ce415b829b1a3e096c68a421982fa05ac6a48c71098a124c24782030b7e1c3c52d82df1abe33340ba8219011a36740d88c6d00a206040c2807309e6007c0738110843314e40c280150022002c0c184c50b7e05ac248848f02ee07542ab857f22464df49cb821885bf352488d8c71059635240be82030e1e296c16f81d5162a07c416e8d00962b13142488485125a16a45aa85a385d21a6a16fccb90b460b7a52dcc710e1e13142df8203059605c416f8a5b162a2c740d381a51a124e840f8934f123e35fc14d93a71a7d2c7667d85a38b4626ca58ac4c50b7e296c1018539030606149a78051162a069467d81f1123e353414d8c631a6d)) (q (ReplayFast.packedGroup 6 0x4e3483082e705b24e2c81c5061a71a0b2c3dd8583270a12b433f837b270e428c120938f20c23fe42fb8285144d4e3e0ea85a0a147055c12090a327164182851c67f0c7216840e985250b364c842778e391ff648442fb863b21462d5c7db81e51eed4e362f782cb257a1eea9c5c5f712fd4d8e27b9362a70b056c9c2425d84be0974225538585961eec2c1938706f64e2c9c282d920694e1633f84bb270a166c2ba85a1240e0b8c0eb5207897608cc903538b85961eec25d837b15ce17bc95e538984fa24fa95ec583095a484695e87cd24213fee7c38ffb0b9a3fda218c43109414e1e31c867f0d594e162908523083913de27484f70b354e0e0ad87ba9803114422d8c00a6630da41e685b526621a9a9c0c3cd260d3f3606c8fcca6ff46c4475525b8152496a9bec665244d4dee22b921ca6df055c9ad536d82ae262a9b3c4bb240f42ec90353638a42187a948c6fb25214d8613e86250efa1cac563824b0bde083411e535f82ae23929adc95126b303fc56f5353865602ac24e83c0a69f12ec20e518f8e56463a9a4c4c1268f1a6499fc49f028947ee25284cc89ff18d427f91fa822304dc08853298c46489c8e892210ce227da98dd28f11b14c6609d8217235a051297bc3cd17c51eee97b87bb02a2258a1dcc3b907e94bde3dd8bef1522486c50152e98a464b82843c3d705ee421c26551fb864647ec64287c28f771eec96a52e787860f1c19183f6a5ab055c4c347bb8f764b3e22b84ad099a4b363c092bda20a4742942c15711cd4516947895295cf2b9c8a25243850e0afc10b82eb04ca4a1411c4ae788c62b9a3ddc7bb157a490c0a98a36a48730e490f8781220a44bc61c5207a16210723ddc1530f7546160b4823898130f5c4b747bb8f762ad425289a708be13343c08785220a458460492291501302660491b114e1302609d84c1020609f490992fe8f7730249038c090f7604ec22f84c124362e5c13e92131f9930268d88c0901fe461490dd21f23e71e04882912f8c464882604cc09145e12943118457099a1e040589105225e274220ac463082944be35186a7090216942da814b1446026c83e83e911cd3026604815711fd1eee3dd8bc122b62e5a3ddc4a50f764a945b94c09a25e481c07f921b1812188c8f9512fa36244bc07f91b1230a12948d887bb02ae254a910cc4f0d45487e25290fca437055c90bd2a51281481e51792a513c1461656f8bc0a25f188c5178a0f13e6129422b83d7256d446e8e090f7a2c643f2874c581241d43760fe8930a1a303fc56a50bda65a08ea84ac2b305a11b362d690730d9a1772242c1fd0c4616ac24250738b5a4ba2831c74105a53ff623483e721ed3d3605891051e993f36081811f225e1bb4240910521fd3f2609a91a49ecf188c16a91a50e7e12048ee4f4da44e12048f84eed81fe44b483990d49daf02c4882814b0902489a71ec45f0506190271dc3851f3d35fe1b4831f1afd314e7b38fc90536400a10ec2f107fe112a085ce390a32314a06bc21d0216035a6f3c13906ee02326d7c16f02d609aa6d0cffd1dae10247f74d9d9eea3f3414d90149b270fec25486be906716a4353918325d120c64188833003d212e425884d003d360e07790b89afb0acc6be4d8187d248926bfc6230ce216a49214d7d8c4612a42fb90dc9adf12d423080f92289359e8e889449ab716a41e785dc9aaf12a49664d5382d64df26a4c16b27490ef624483bc9a8b042490d464388aa190a647c575191d350e28d90d09a7f00dc98c4d39834e4d1a69bc62d15e134b625190bc9a570d4c96a4d2788be461268fc45f243d31c62938c709a3b0a1c8744d19897e48823d2c1d10f49345622684a3240d343e25992169a1319dc8c04d018cce444a67dc3c507860cac97b4cf589920f743c387ab0bc11aee1fe86ba99e30f4418f83ae884b02c433590f5026a10943bb43bd810e0ef2676c2ef097633a607c841699c70acc9734ce1878e0fca66ec61501c1335e25f8cc4994b12ec6524cd388c212bc89b4ccf85de0bc427984eb08d20fc42ab835a999b17dc82e4cb5996a379c0ce81a91dd9332e1778ca4999319f42504cc585de0bcc1d24cc3a0923ea42e4904a99830fb41cf4cbf8b760f1a65cc8270a8e206265ace431e9a063c78c4cb1a6362312656c42b029132ae33b869a9953130417983ff194f04ec33b84a0994b119c9944ca385de0bc4038846f06b932862389130993f119464dc4bb082d32662328416992f11c41ff82f10c66043c2254c8f83a2167a643c28325fd32160548377078131c6209831898cb184c8aa468f8a6615dc28046898d1211dc3474c5da20e4762627c477090245aa624c701188b1f943524c4388be4af48c24ac9801600340594007800e0924378474d814616d4655473b82de05b415846f38afe1402153c0cd004a179c15345e380a201ca242c2d521be1a9a221d15105a90ade252928e8493092415b82cb088612149a98c65092612442f1822b058a0ac49a486f3058d178e3a68c44890b328c65282cd1941110e165938f04920adc26180bb194e31c4656936127224d9a124c2b70886329c1248443059633142f1938f18ba02ec0d08d1e8887124c2429355056e0b2c262844315921cec64c4ac985960adc2218c491592310c0c78c9b04a60b1a624c2cb056e110c262873b817602ba221cc490886) (ReplayFast.packedGroup 6 0x129c8b550f5894e446a831c0ff15be2e825b7c451256509ee22885f704f504f696e922681af04f406b4b67a4ae0e7a398c1ff03f22d9a2f8c13520ca44b44f2456588ae47dc3c6874705731e143be8781232a0ae2109d06308ae47dc3c687470f061f3c3c087310162129c09a82b304250a7e5b787ad053e2daa212c36f07ca0e8a14fc3dd1ba90a7606c92c8842719ac88e842521ea0a840a582d3053e1a342f88565020a020c0f1829d04254abe957911ca77b06f415853bb82f6237a9dcc09b02954e9e28b8172a4bf015c05646ff8dfe05221e5c3cb24bd4e2646a81fd11cd453e22b862301fe3d346278781229e41ba965c45723ed48c62559382994b0c146525211860a118c36a806906b943ee255911ca0c709dc87d468b856619ac831868aa3ef129c26651cd88ae4b2a8d2c1fd2349467e2119230853b0a740dc42b98c4a09dc084824f0c82065c16a417b82f6055415c5199a4522e7a838c4510952102a077c4bb01de05126d6c0ed233d364e31b91f69afb198c8aa4ad58d6e36b23a0c52306251be63a082ce857305ec37c84c10572364c0768ad524521f943a3898703fe473237ccd7d1b26262c4bf8987095a17dc37c4d9382a205ea37cc58324210ae615c86f902f5360e0a8896c9afb0ae40bd86f90976119c0778d830bde05444c584ad23320acc56ad3b112a120ce087828902591be60a8896082f70ae40bd93a727121be40ac88e10c46239c1e788330e4b028c46a46f99afa4e240ac88e715aa236425a837b0c46364c39288dd0df21ef41409070a0f717bc31e507186460f9c23488e308a218fc32085ef0a864ee483b46f98c46441476b86f90d4d1c962a383d911aa07f43924d93a35235f256ac1350c4619c491487dd0fbe1d5456a9071084610a404d91a911c6364c1b3907b11ba151c9dac3d923854e9e15c93b502f535f69c48d7d02b223aa909c0d90481135e23483e709ad426e84d863e86f315f41bc4d7d82b24ed49c493a711c6056425684b51afa474446c87dd027642149099382a7734a84291835aa47b04ec91e433b8eaa0cea9dbc15911cd4e9e25693b5271205648e887dd0f9e35bc9d385ef223a23629dad38902b2236a9d9c061275d4576230915ca75f11a419183e706b91b5617886d4a74f04ec9d75389a74e4ecc09d80ff096a3d3437693889a4f349c94853b3850a4ecc311815908be4ed43be85490c814ed63ef8af112414ece0ac8962a76304ec0a253ad82764eb29d7c0f9275b12d40a253a7a74e4d649d681590506121448f52d381b24b4a9d6c15912a54a861f3832308d24a847fe50dda1ba263a9d5c74305a90ee6141845f0c460ee237cc09b0b4a41fa35fc6bf0df14e9e0ac80ff15be251a0bdc2b902f628041408a01139e121451753a58fbe4e2e3be82810c7d435631282770c7d349e141877d22c21cac69390d5033a093a9c4d213190d4cfe0fc81ff16bd46e6245933e82f746e40bd53678276463e260814482f70a148c7817b0276130407f845f1e9a1bb4909811e98d70ac463582aea31f0ae49ac8ba6847f12740a2417b85722fcc9b38b81047e2e9c31280ff16624e5c5f385f7158e1ef48ca817a847f189407f82b906f644fc7ef86fb231e08fa9b3c2b917e6117c1bd9389042e188c905823f8bde17dc5f380f926ce08fa9c4c2b917e60ae43e08ba6a6df0fa483e5073879e028c839414f879e028c0a7923720e517062e08d4d26db04e425050bb8bde42ea9afc06502414c5614190948573054c15c5251892a0f1a919c4e52715332627e84f905e633222aac4eb09e615528b3d2d90aa932fe27982f109f20bcc65f515389da13d42ab506183a216827f1c04d01590ae60ad82b88e4b1c9446a4eff85ee25226a5d1050d4d2e460209250871f0bdc4f742b9871e418416587bb06a60ae41388b911466168c2a489f11a6f188c33891de97230ae4830815726de262c2d1c13b098219dc17382d92516454a15cd35f02ae0ae49b684c106f64d6c09d867705ba0abc5c881d10b452e4633b813b09820ba46c38d8524650ae69af81571a6e4e249b6936f1a6e04ec0ab84c120c20e3c16587bb06a60ae22fcd29304950ae631180ff05720b848a985ef077318fc3de80b1220a099c8f842b98c4619dc14c82cb06f60bac15782ad1a963f5410683b917221a4c9968fe31cde3bfc15c85f9005a4c5269bd36d23624dba5c8cb571722459c69b4137826e088a98fc62315e12f0e98f823a871f0e3c2f78d6f17864e5e09d93a0a6db41849b64bc3a0c20e3c2f784bb272e0b9c5e18699093e4e8607c939d897605129cbc37b071e17bc936c4bb01f22b9a1c7c15b071d3f860c0818300b643121c7c0f9071d353604581cc8d770c9c35d41cb8aea072a684c16902da075a1c7c4bb20c20dec6a6815713164e5c1738d0887170e2c23a838e9a9b41846a682cb0f7618e45e1861d244615242ae82e720b9353625d906106f635327efcac724da44fa6a6d39726d90ee67ef8d4d1f0612842ea85c91fba0ee47f053978c3a2b9a5e1ca3326b22f0a95ec435086e09aa830c15b20c24af42fb815712fd4e569c88523094219ec2cd538388a246aa95ed2bd27054e4629185730b35418607c9060a71b15d42cd538b89de166a9c1c2cb27054e1e2ba81cca70b10d421b8268a0c3056c83050a3809a01ca830d38502ae)))) (q (q (q (ReplayFast.packedGroup 6 0x1df422b87b901b24ec45d289e70bee45d22f8c78522c20bac263815f0aca104c22b86390be2190c5d28b9f13ce2eb4441828581b20a12441c783210a128c1f684bf098e051424f86b527d9190e3c291610f06421420984bf08ae18e426393b10d6a036432184a3081e17bc8aa8285140d17c63c184bf0f7203649d88ba5173e0fb42f847b9894e1e0c84284572356190a209c45701f21eb420991f709a21f145ea83c907aa2214441923f0f724d4c5e646fb86de0f0a2b2c4c705d6057c22b85650df61334833847908ee27fc07f90e08df70bac3c09105225e280a321c781220a44bc4ff45f18946421422b92428acb225c22b841323ee13441e4856511262fdc9ed923f06de4bcc3dc456581f21eb45e944138f02441491484bf247a47cc4f343b18b321a7215cd151238d0a9e22b82770212454416a86250572133423c90650df61df43958641032e093a0a4d2a502910a7e83382a684270e841d18413248d05265cd8151097e0bac22b8ad3029203640a080f915ae2b7456d91a50f061e148429161172627944ee85990762128c1e491eb081905265698b9b02a212fc22b93b1228e04bc88a930b02922dcc8d287810f061e1414f80b1210a1df425185f10aca084c2fb828327d6190c1f68b6aa617451c09784bf08ae10143d692b516e60a7c8fb87c517150a7e3c0878501620a7c10985f0a56b18748f15115a28e04bc5cd815105d6276495a8b7f222a419a95ac9d9170612fc3d68b790f160a72569cb9b02a20bac56980d901f22b5c56d92b5234b115c266906708f2277407f8283234a2c5a95acad70f0a45844d78b9381fe321a56ec4570aca0a0c87a4adb93c22e4c07f92b5190d2b5e4ec8b7f20ce1e148b0828495a72e6c0a884bf05d6115c9d88add15b62b4c83387c515ae488c56c4ad39736054425f93b115a61e04058912d135d0a7e22b89d705060a7a56ec6f1135e2b7498a8ad2a41f129c8fb87670d190ec62cc84bf076234b424d920e9737131c175815f01da2e6c9858907029312fc22b859923c6451c2f7812f093a0e8c1e484d10f021e14058877d02920a048cf53838946102a9bfc4030802088a5cdc2eb098e057c9368935128a084c4994b7396e6084c5cd532992664dd449e530b85d624d22b2c56508ae47dc3c19085094e084c4eb93b1247a03649c189dca4db03b48a452438bee4faa2f8d0650be22dda392c72511c1485e9528932a36713148d941478ec202c4240847d028d467606c93b085d7054c0ab82eb11ce0bac0ab921708ae500c1758157131e03fc56f91b112a52ff61b783e127dd0a7622b85470f8a0f743c2829d1ba90bae0a9815708ae18e4263926d05d62ff433f84a723ee1ab43c08783220a4214a00924301b203e48d58aed13992ff6936815305d6055c9bf940085d70bac07c926d02764e72175c2eb02ae4fcc5fe4c17a02a1a0c8284bfda54a24f2175d26d0276054c0ab84570c72131c15f91b12572085c68e82870d5a0ab41548265236a490c175849b0cf21ca406c80f9047617bc30f85210a4e146c1d28bfd094e47dc3c087830f0a44143e7877d23392ff607f84c7182e1e148b0811d00c20d845fe8d2d130949b60a9815708ae4fdca02930b254a49b431189db094a4f8a936c45702ae4fdc0a99405261613443c0910526524fdc936815702a64fdca028457261613443c0910527f949b630e926ca80b03fc9fb8157280e0f6ca02540795be252aa02c45723e613429fbc15302ae4fdc253931b27ee115ca01d1f323ed4fde0a98157229e4fdca00d2a511ad4fde8a793f6a7fb4ffc25193fca7ff48a44f753fd88ae13443c0910527c94fde0a9815711b223ac94784a327ee238a9fdc4bf27f5478e25f859923c6451a9fbc61d27ed4fee24e83a4a7f311e483753f7897e03e420e8287048212fc9fb849f228d4fde34e859914850ec62cc9147097e03641d88d14a7eb111402f428588ae0a148e053f3a3e6419a9f8c4bf2479476e14291da822303a4088526d850e49b29eac36f07c2499a34dc36f0982166434d80e107460f8424f849b27aa05128bcc50106ca45e29f7c4bf060a0e7a1d9c6fd01621d943c083b2a7d712fc9f553ed89821d442f793eb8816103c17a80d927d308fc1cf53e781f2460424f939ca7cb115c31186a7256e16ac4e153e3a56e275a60bc4d107b6287460b84a321f94f6e1ee93daa7c338dc787818f1e8d0a8615087dca7bf0f545e653dd8652112a998c4a526614bde1ed92f6a0f741ec34c4ba395be2e8a399cadf173d0a8639982a0a7b70f445f153d98a460c6a3ddc7bb17b54f5e09d873aa7ab0e94638c03f18e14f461ee93d0a7a7449416947c587ba13423dec63f027b1ef409e87c4a7a31e0499b53cfa216470423c90f6a79b160467a526ba4d61d1286cc62323be190423b90d8a3bf188c8ef4b1b83f22c6a212c4bd0b32109292cc3e524b10e3e1c789ea95d71454575817281cf026c9b740d781ce035a9e5c0a921014f1e22b93c6a79304240a653c78e7e1d1409ed105226a04f29e2d3250bbd4f0e0ba81d6a78315240ff85dea77f4414058922709020522959c16f02da0aa292bd32306351d5e3ab87869777026c84c4baf975e0f741e88bba975f2ebc1ea8bb2a2d71f7c3be863ca1df47448779230a1e70c7c87947b9897e12748448311073d016602c87b8a237) (ReplayFast.packedGroup 6 0x4142638813110a116443a878522c2470413886b310ea1e1c3d58783210a1e048828761016212fc8c58b8716fe2e0c253866725ae10342f782f50cb645042a18b7d07aa492c2d49333075a44e2442ca0713aa44244ec4875a0ce47dc5f64813970a2fe48848bea8cdb131c0af813b020a19b415f8217055a199440988d511ce23a488c84190fc64a344714813898e057c15f813b042e0ab4332810508b2204c20c87bb0f02441443a84c702be0afc6598d1d050e085c8da813b055a125c319844b0226106415492b30222452407a801f037a49d243ac80522321fc2409c98d125e26448fb9107223119b6082866d0832204c47588e32212235a409c1050cda106422c87bb0f0202c4882881290e7018c06e811c9027462c4a0894510232bb448e47bba3ee22223dcd18b13c2279457689c08e6703fc0a6466d91d226442b2c565128516c622c91f68acb129c22c917a827b115c09e437d81ea051217dc283238d041e7f783371fed04163998897098205241be810502a203b483a810f051217c417d908b00d601bc08384a5251e1fcc85b42fba0ea041c22b84a5099a1e0c842875f0f024a3c4a782fb07ae252217dd105244e199423e8eff10e5041e4ba84a3251e252a082c733112e052417584570c72131c56b8565094a13343c0910526fa1ccc263863905d6052444b815f15ae115c2b284a5099a1e0488287b90f76130422b84a5099a1e0c842875f0f0244148a78623251e489c3538ed70cda19bc9df8811102611f42d2809b020e04149b789ed079a21cc17d82f9013a16c485a4873a0e243a41c447b988ae052439984c70c720bac44b8ad70aca12942668781220a4df42b28457094a13343c091050f761e0c842875f0982453c947922713d211f41eb82f7071216043dc47bba29e4ffa2b2c8730946453c94789ea86fb1ccc1be8897029215940a89075054e4ca22b2c457054e159425284cd0f0244147a6922913ad1cce44b8893098e0bac44b837d0292115c31c87bb26ce036439984a5099a1e043c18785220a42148b08b930d6a222c4e6931f14511cce26387bb08ae18e443990670f0642143994873a29e28523ddc13b247d1cce35a888a8acb453c4ed437d93fa0bac44b814906fa03b48dc90750e6612943dd8289021e115c2668781220a21d443980ed09821594845806b00de42da3ddd2a5251e2da22b2c56508ae18e456d91988e672e849ba8bd686fb27f444b814905d6131c0af8ad3098e284c22b84a5099a1e04882849f247e15943c190852372036420682fb24ba1ccc1fd86650cfe18e43dd86b507b60df41f4888506d24cca1bed0151d1e0df43bb81330e1d2b4e17589fd0c72115c44b84c70292284c25284cd0f0a1df43dd86b50ea217bc2a48ad290eb48a443a4adb894a131c84385ef05bd2b5e35a93e695a7188c31e4a13a0c627ea4fec89711260bac0a484c702be284c07c80d915a627544fd89c520ce497431193310f0227e44fe91051dae0fa419186a70fb7026c3ed4ad3a4364fcc5eb4a13a6ce225a4eac0ed01f227fa44bd37b112e05440a48457229e28744ea84a50c4613343c091050d4e16ac51b489782920bac44b937b1262115c4be84a5099a1e343a382812375225e4b38457259a225a4dac27705a9225e8fb84cd094a2f72441c37301190c3e1ff929e8293220c187814905d618e426386b5097e03b444b85ef268d225e3118457112e133423b93a50d45225e311845727161e12449c0ed26cd220e441830f02a2115c311917f11121e04882922924da255a444d0671309220e187815120ea461c2f78ca508ae188c8bf888312e61f144c7488388ae188c8bf87810f0a44143be86a70c7a220c2a3898e9107303c2d58b4286230a2411c430f85d618e4263815f0d6a0c3c188914f08ae222444190670f8a28a2441c4bf0f021e0c3c29105210a1df4913922908ee199444189f307ba4f92441c457098e222c44185471451222631184571112133483384d108f211dc5148a0b07aa1a8c50f87e306de360487293b89113188c22b87810f06441476b908524521a9c04d8889111627a44f9908125bd222e9b3915501b217bc96b48899452282c2d49081143d1a6e06c91488623115c8a7862322fe222c51b90671126352c3c0430f85d618e426386b511120ff426382eb02be115c8a78623112e1334268847908ee0f2435187e321ca052c04d869b0f8a0f444128823144613148a0836f25e60c3c18883c121120ca491a469b88ae225c268914f2446283c1ea8a090d3626d244bc781220a489c33291809113115c8a7862322fe28dc44986a70fc644d426887c507aa22245fe8a24912716ac4ea488ba29e28b23dcc457229e1ee49ff4889a29e284a442c9fd01fe2e8a399c9f901fe1cca439d22910e509b6162826c8acb48a45d24413a7f605120a4c2eb08ae05240a884130ac91ee634e85ef2705104e20986438f0244149144413829203b40a884bf05d6104a2f8c16f230915968fb906712ce41d44af4413a762251a142c06b211505260a4811105d6115c263815f0aca104c142906709a21f14444888b179e0f241ea8bdf22820dbc19192f3190a0c2400f42858f024414914878522c20bac263815f0aca104c25f85f10a8e1ee432189e7175a0a143c2877d097e115c2638145093e220e31c86230d6a41ea3dcc3dd0f0a)) (q (ReplayFast.packedGroup 6 0x1f943a3898102aa448413f88e2a47b44644c05211a422260c8b6c6a9096645b2908c981242224a291acb9b0e7d4846242828302aa238a89ec14912e9440e1f186fa958707f49714a3f8c66440a489c05d03092006253845924d628fa169c1fd05a51ffe4c2880112fe23ec3ff8897130520064bf84a70cce24f48b7862d0fc6441489a917f227a133c22c82b307b6238c4a7926d12e91ffe31982cb0d66261440087ff2422253c09d9235021e0a3c561908d0a36085c13589130a7242440df9122a46b2614333897f11c611643dd8781220a48d2908c97f0cce0acc908913ca2fb115c8be9228a24b25fc47d923d13012dce39f8b73224a4414133c42104cd48f60a48975094a0f6c2678781173616ac49441498292244a91cc46b22631aa48985235a23224a290dc45507ba17843d791350f89486634c865b0cba14d48f351f382b625fa17dc10304fa047a0a4c98123e6260c0a4897f02b605544af88e311f63d3439f82fa829347cc4c1814911f547ce8f98615076147ce8f986a912fe1664260849b0cee0e8c4a783c920c623ea908d105266a24a2831d0631a3a1e028f9c59919b947ae30b85190cb51bce1ff8401092a125c37946038a26180a866c37f066a0bfa301c4090d9e433430143df8b8e0eac1ef4187886e095c0c351dd8ace06ea0c3c1870312016c22551d786a2156a8e3c1d318cd46d62e49368a357171c9b451a58a2605cc20486e98dd21c1a51fc275234d1eb613a92d08ab714742ad40eb87da28fc3d683051a3203ac90891568bf318b42fc5199831e068479a51859c4e0cdc80743c786ea0f1a496c92d03fe24828bac5cd0ba6417a8b9d2331c71438e22b85470992438c31e514ba2963edc2e58fb0a297173c2e6904ca27304ac039433f884610a419f46438c864452897c42b179d445622b84d0a20f199c35282ab23e143d62fb83b8a1d33ec47fa819f1e2943860088184a11b11c432e407780a201da845cef11e02065c771432fa18a0cba83dc62d049d41e62608caa883f1ea43d78761226a133c2688475083e0eba838c14d029610a4215847f090249041db506f866e0bfa3ccc5750f314196087863320c90ec625f83b0a0cb0a3c6d75063826a19c48eb84d097af44140588bd687671bf41d98765083e0ed2817d07922590ef624e83bca05b11349c14d578c6a494a600c457180135361ca93908d97113c6ab457d8afa3532361c25b05461b0c36581cc9dff09f48464dd588b6375276bc4c1247134062538d0099c712b46714d4b8aa21962146c4650d56184c1464d1d826a4414058867121d932b60828918994b16a45cd4c85a0ce16d45cf4c298b522e8a5fed02f205a17148154bdf8a7a423a5a9d18d16a52f5e0a5814d0902420a1d6d26d07592f568b284d0979f477439f4ba3a0ce2e7e3c08b9b8162441435286a7090232b25b9c73f0e8a4544882913525ba420a5b5c54b19e92d4e3c084ce9457458c08e481d8cce1a323dcc66d1739164e13982d4875b0eb408287b916a612fc9d880d9247a0b2c09d84c716d6085c40e87a70bde28ac33b915520ee166439d85930d6928ae359888b1471207610b84bf103a28b4515861520ee16642c9c28b0b252dae5b592a7097e48f45168a2b0c2a41dc2cc89b896d712fc4f189e50c2a41dc2cc89ae8b27164c8b94b53897e4ec45a1c0d908b209fc9e74a1f8a3e45da3dcc4c7075a0b2c0af867f0d662d0c5a9867f097e4ec407a80e901b248f450f90670f4e1e042f780b1220a1ee410b888b8516222a50fc9cd103a207c56e8a1f07ca0dbc97992592796007a5a9c459097e4ec406c827f21e92d0e25f84c7075a0b2c0af93b101b248f40828b43146a28ac4e99067220e2bb25a1c4a721fa1e0c8428781220a116433386a51686103417a914116a62bb456e8c2896a72d942d48b52968730c45768b5a95fb028c0a64add8cce302c56987e308462b6e89a91f695a7302c3f180a32431284e33386a4910b1bb48b080b10f0a22124fec3290781276e13c87b293ab055c378489b91364f6c5e9489b87ba4f7a44cc5ab189e1a943f18889a26a4394442d0fd08f247c2336c45901fe18b48bd8c4f27f10eb61d681051112055c9b3813b0cee1cec25f866d13aa281422684a30c2a45ec83b89d90b26166410b828b22e519b69b380f501b24fc425f84590cda085c9e78271110a185483b823b0b2616640bc4885989e116407f889911362cd45f584a320ce444c3c087830f0a04cc09880b1220a42148b0814d0d461a9496b840d023a027c31586270b5e144c01490b48cdb03fc9b380d927e212fc442861520ee16044ed847908ee128c3368b7e93b7116407f90fd22f61e0c3c2878716fe2e0c84291610f5610348e0811d05ea09c4030914116fa0f542d485d90a860cdc57e8b78910b116407f8b85110a45ea444c3ad27e212fc08284c702be46c494d88e901fe1164442917b1285221623c847709462e54336c62d20dd0eb61d6866c90eb11948a543ad82ae12fc08293b101b20eb44428875140e27544e290670f0244145768a0290eb085c25f93b1247a055c08284c708b221d43c08783220a421435980d91112222c2f792d7165e2fa45768bec911718cc11d865b0cba147c21b846d22ee09aa444cbf9166a2bb45fa488584e20a2c5028bf91027116487a43ad897e4ec406c923d02ae) (ReplayFast.packedGroup 6 0x57440247f9822a04f43fc88490c421f8c872912d104e057440347f989f213cc2dc81150aaa04f43fc883b07a6151c2d48d7f209620f41f787ec8ff3221c3fc845b0a8e056445982831a6d1fe691487e321ca44b440c815d0ff122ce0aa87e8915703e49a748878fee221c0ac888e910f0454443489d88c633b2443c89d020a20e2430c46119d921562269086903703fc20bcad310c9062617782f3097e330208ac1150312105c41c48178f024e0220bc855022a062440b881b082e223a0c4c18902ae1fc220bc135223647c405887010f021f9409e862120ce105a0c4c86109e613e42e182990036073409e85b5002a02cc0c488871d7e3a9c16e8ebb1d620a6c0f08eb704b63a8a443c4f90532006c0e680a3110e3da41708f78910f07b40f1882d04063e64798825b10f33e3c14d8f7c831313e400d81cd09e600540c482c91d7e3d0c0f68f6890c31fb440d880310aa1fa4892880490ab054c0a881150fed212e177800f003a006c00a8841267a212a41fc1991e69206e08a815b0c7f05643fb41158c7e045440d81590fd1206e0aa863f8c7e045441086a382a2200a31fc13d0c7e1a8c177881b109a4cf442090670f0244143108846903704f431f86a320c64a3c1ea84a3082d1a8e33584a70d4604d488946a3801e007400d80150d461e0488291d926fa20c2351c4a72672133c41d83c919461fb231fc115101e418c09e83d51049105e17788bf267a233208ac13d022a19ac20b863f01fe04d4569911b10c918fe335884308b2206c8fb441787fe045433f8299098604f425a8cc9025e11ac177863f0d4621040a084168d47441c2d48419117d18fe25581590fda18fc4024115822a21343388115027a0bbc99e88410d46210c833881b8f024414605882e8d4705643f64115827a44b438087e5022a188633885a90d49045689680b10f02106408a88c520ce22fa08ac46b098644b438087e5022e19c431081152262206a310c6210d45206e0ac880885a70b4c43147fda2ca47da187c4c3096a04ec187421d8c66087209ec13d02b21ff231fc2b31a3a1da409a87cd220e172440e413d90c204f445d9383103622d422c91f70f02441457688b6827b4e7443c88b5027a22cc251928f107d04f69a38887273a21e49c1881b116a1164177933d11720a0c311917d027a18fc25285ef10aa22ac07c91e2a73b4d1c4439391849232a29c5c7cf21f54e0e0a887fca6fb092464b5353898632a287cc45721f1106e233841a843b130c235821ca68f055c3fe5333892e1244225473d8e7a1c6a994c6330d6916de2b185b68d9f141c19b86cea62b073c63b530b8466196297ed1f7084246da3cbc1630a621e5a946c19f1e691a862d486a0a4a707f43a7524ba51a1f8a693c6250212349a8a6d24b024144ce0ac88ec96230c7c1e985a925fa4532587c18d1f091836306925291a705544694ad185061212527c0d9172526fe0ad86f09237246c8998b0e9237293c48d89bf16222264568491b82a2246a20dc0f308354a4e084929320f544ce0ac891a921f463413a91328e9f4684352432f8e9e0cba486c90f07ae2432971c63308954b7e93380871fc5276e08189daa0df00a48374115802a007408a821ca5af3cdc0d18f248be303b42f852d187da0e8a8f0c06523c1442e09a910aa2c7094c10c4eed80c23bb2371d1630f5916de2e385310756029c2db873d0dc54a7e0b28083008e0822367c0330d9d318e0668c62a53700ec9395287888a1962936c023070241ba935c38112d1225e33f88969dff040c77f51e9973644ca3b4cd1d056647a21dbc47d076d1c7638e8768a41711442fb86232415335668b8d13048a335292acd1b0d0634ba929c6732455491e9439308a33f12f42cc8caa8203011c080811ca1f317dc87c5183a3063732643c283233e321a43ac61910e933768358cdca17311c414a812c9ecf18848464b978b4a1a925c1c61923112c6e96c855894e303fc1418f6693c303e485c4941928229c40a889e094e329c407f9247170609fc4a08159172e11648a88b1b05a9492e8b093aaa48f055c4a05243897a166492a524188da0d8a91fc16f02d60992837c50920dd48f691e8ee7033a4f8291ec17103524f827b6ce4b20b60cdc8224def9eda0cdc6f752358b5648d48905211820a05ea8f9c5190b3544f68108f6303de3cfa871c2b305a5046e08d84cca18f431c0dc4de391ea05ec4ad4b15821a1f2a582c38526892b362888b14930b16ac2da8b04920b2b340ac8904930714d496c8343063211942ae497f8ab2155c3198de292eb3f64783818d1e7d257e25e859920ed253e280855706ca182410f92648d431d848828dcd084e1a8249ec62321c524a622c917e91f7043c134414991f61eec4c1814912be04148f948e3837a007a3ddc94f0292257c49e82bf257228fc94d810f130a238c3dd8781220a24a249ec93d12ea25fc471498187b6133a4bfd13d12fe19b447d492993022bb449447bba27a1eec4bf494f929e25fc89ec14902b6257a3ddc459243e44f43dd494f929e25d447188fb026a4a3c88d84a5227a2612892c8890fc64cd26c2c135223525d60a4815312bd1ffe6c28fe11e8905263ff814922491ffe0a487ff13010ede21383b6829348f44c2921111f6131c8ad893d029225d40bd9239130548464a79211130a48f63338929247a))) (q (q (ReplayFast.packedGroup 6 0x1f1628790cc8313030489c40eb831203aa3b1c4a510a9006600d80188403074c100474d8ade44ea03bc03900ed0ef665f811486f312541de408b81160de23a4c10326c11bae91f86ea8b8315ec2e044ff880213fa366c3dd1ba9084e25c82128d470f3c366468d88a621ca31fc459279d17e608485f88033006490445c381f24ad22dcc4550f89168e22c91c089d703e490344e9a61a3f9220fc135094e0acc9e9441b8cf2355a187c4bf09760c6a175c2eb061e1d240d681ab1bc90c3e1758de11e4a06bc79b42eb85d60c3c0ca81971c250c3e1758df5033a3e12175c193033606646fe424985d60924845819303363bda175c2eb25ae067c0d38f2c85d73b8c77081ad1dd109260c58191161d07a60f48f5103d63a820f4c1e903ce3b2a114ce5b1cd607cc727421d9e5e3ee40f98eae836f13a4900415d83ca15a414d81b6827b413482885c520a5045608a824902ba056c10e4115883e045431f888e822b107c114824902ba0454464817b115a188c8e887df0efa1a8c31c815f104206246588e3c822b05540ac8249022a0c3c332815d0452218409e880905020bac07f90f515a6218a175d20b103d08a620d8229049205742d184eb05d6200a2d1c15709d704144474229859608a408a441ba6a6045210ec2eb0835045608a841f043a21ea20fc249020a057220ec7630fbe2c4220bc5b50d4d092620b813d0492210c42383d509f2057422b8115106a13cc2dc85a91b5632a442684a725b648ba20bc24902ba105c31c81530d69105e08a8835027a0924423815d0c724b0c35a86ad0b5246c4654880f001e007400d8015106209f42d18d5e8493045441a824926a62132124c86102ba056c41c8115106a04f442085f708a219fc27e863909d6187c187866504921a348c84249801e007400d801504ee0a0c4188dad101d057612481590fda09240ac841702ba1fda20bc15b049108760ac87f282bb092420e815d043a03f408a813d082e1fcc9a988090cce2b4c3f8441782b209220aec24902ba05643f8415d827a028c165801509e6006c059813d09f2170c163815c8493107c124841b111d092620f8843022a21ec20e813d09f2006c2798015082e0924464874d195109263338249192e206c4104417908621bc08493911192199c20b474d90ca02cc2e1874c8ff30f342528421084e132c9278dcc883f107c20e87f90ff6217c09e88af07670f541d947fb883a107c09e83cd0ff21fec1d988668ff704f43fc83cd094a133c65287808ff3211c09e883d079a18742d4884b24fa1e043b0890b084e4cc441747bb835a069c6e846e9973e4cda1e5c45507961d8440b468d8b6a20ba321c46d06c10ece05185b5076641c230ec4a51899107e20e841f0fe2107c3f6813d05de1874404933d190a1eea30ec41f0fda04f456e87f0883f107c08a8151102a062443b8baf266e1e0430e80ff106918760588115027a20d457e885a8aab152c8e5441f827a0bbc179815719ae12fc2c0839f075a0f2441c88470b52107c2ee81fd105d12de25b8c98883b212420e8807022a22040ac83ad118d10764038151116204f44038159118e209c22c938110921e0407f80b115fa21a2114c007195105762da8ebe822b08a40ae811502ae201a169c62308ae4ada114c229020a0b4c0ae841b82ae200a169c15b02b908a60ae81570fd90576169822902ba221c08a841b1086333c3f6441b85de0bc40bd841b08d2333c3fd83eb02aa0d7477687e88837200c0c488ac85a708a409e82d302a2107432142d388361fa41148457110e04f420e84d10f0202c4141912d05a510761ea880485a7211c1148457110e04f41ea82d309a1106e1148457110e0574082880f05060624423883d260a0b4e3c68747224220ba114c115045204f40ae889d05a508a608a8159100d0576114815d01f212e4177861d083905760ae868d26220fcc20d81150aaa0bbc37488a5117e22bc17b854d20751ba60ae868d26220fcc20d81150aaa04f437485ad10ba0bbc2a3903b10be0bdc43146e9822a4c441f985550dd2151c961904a8dd34c4445188a1113e49f43c08761027a2174839883a8d1b0574114841b0d1a041466b859910591a36114815d19ae166442b441b822a04f4169c8c7119623041ea927d0f0202c44249295014621a2114c15d022a1554443813d0d6e08a420d82d3114e233c2a586e885a713f4275815d022a221c35b82290c3e15541698cb11192333445e42d389fa13ac0ae813d022a221c35b82290836187c2aa82ef07aa0b4c45488c30a8e49f4820905d0f0a102476f80ed10520a0c96442d3827a0454443815d0d6e08a420d83d518020acc25384cb0f061e343e78747223a17dc169441b914a232c46288cd117e0f4493e85f727161e0a114c115027a0bbc11488a51196231446683d1094e4c043c1878d0f9e1d1c88e85ef0836209414191a68453045409e8229118e229c46783d5260219ac15984a70f061f3c671868d1162160425b8cc4845312ec11481150aaa332c65c88290dd30acc80c4229880a04542aa82ef050612ec374866b056603e420e85ef0ff208a47fb47f9a1d632c2374c28311920a7445442298ff20bbc82084fd09d6475411482331dbe3f3c78d8033019a1ba40b947f985de4104289851720ba08cc78d415d822a1fe442388cb24521f8c872912d104a) (ReplayFast.packedGroup 6 0x41b2654c061247904fe09f837322f118861558620994746cc84948638686218a64ed25b26dd326622a84cc83d707ac5eb48678646219a267c3cd099e4baa33dd1b30cf60d948af93dc992f16d43fc9330990b18cc145865e899f493c267475b8b061d6a609c591264d0b7e246849f05bd22e6609823a84cb085c88f8265270a22e40df90c51aa531d60df81bd0a02007c31b937898c703c40ba823898c30f5c8e14c5d84fe46ea1dbc5b5082e0edc60541eb83d62e6a47dc63311f53136600826a8f1f144c05385fd0f1e1b82625c1750481307e1e49298982b2e7c1d083a3060e48b2609d1bf047130062258913a18a244a5dcd1930bc11a1662e90668a831a14087821701ae09ac00f93a3037a150499982b09763044c3e1868527792ebe2d59252973f165c9ae459383f2164a566c3d315992e3e25883e324092d3e06283a0968f2ebc5e08baf17622ebc1e98bb89623152c2ef4b0f8b5a33c23adc3db0bb9157e2c185da8aab1554032855f0eb52c0e5818c1f0b562d3a581c5b50b522d6227ac4f509f616f216ec49b093a0ab2124c2491f220b74802424985c2092256ec28f0c66423256dc48b09360e7a174c62323b509261748f8882fb05f41244acd814643ca551c51f0a52197a50ac5ab173526d67d383371c01233e55189b5182a233c6098889189e1f8c88c8b46936b20d450a48cf82b20522466d0ff04ea47b2465c25904ae0cba2aac45d00ca1552385c5ab0e1523261eb9336918f389c78388c583524062461c383102d046e22c811a9183123415848bf8cee0ac2179c489091a02320bec8bf05e605f44608f8703163ce2460c18d251922fe7818efd0356064c6ee817d1ddd0bce1798e1b033e3802179c1a524f50bc617882f3077e045245dc8bb077d22f621992869177429c94b83c090534b1c0bc460b895220a225cc4b90ce6182c34c438b87b20bdc1c544cb88ae132a45cc43d087609a245bc13b055d22d687c8148916716fc41692a0916307243ef48af893e1234977430389e20c0a142c10d0509087e10f85ec915b22b40d281ab1ded22b67c281a11e010936631819d049922a61ed90ac914f102434342fba20a44d497e41c9a2c21d2406c82fa838f072494b81c7027e1282452c28104fe09cc4f148a3898241da450c471052a47ba44fc5c526d12276287802f05fd223e0ea8a42910f024c36b87050d3d22062b481ef037121ee30285ec90ef12f41d1487388ca0c62437c465089521a628f855690cf11b41ae43539a560d4c2268453146121960b4852b0d8e364c280486393061562430c06523f91d9e3b38686905f147428d9136815b02b44178d9490bf2c242d48b0290a30a64428485d9b32368c31d8d5890b717242b183850b111fce03f87f290af1a0c6cf4855892a0ff42438b910d8e0d241d1484d87fa10e421793d90e8200ec1b1484b8a0a1622056c3810159212628a8172908713840dc48418d063162340c68103cb07949b5483b83ca15a485481b887ff1d4c36e8098804f009c65b8499090e4d5441d83ff19e633e4420819327363342420ccf907fe33cc0d68d069077312c1ff8cf3107606ac67c47a3816a428a1ffc83b004e32dc42081d5108633e41ff8c4b02d2125421d842f033206c46688d070ede14e428f86f322ee155c32e8cff0f4636042df4843804e32dc24c848726a121061ff883d004e32dc01e8c4b046205e467c851f0362341a41ac15102910ffe41e83ff009a02dc69f43ff907633e40138cb707fe31dc63384e51082341a1ffc027196e20f411b8d11107600e40b48499092e12541ff83fd0806121c0ea808d19fa1a74685801f0d06014441a8cd11a1631d467c8027196e125421d843d090e340c1d28385045609ac67b8245171d21060cd93a319a120ee0138cb7046220f241acb910d8e0d2c1d14027804e20d467c883b01820f7e171820a863700ec9ec4205812642bc06f4027909210bc21c884b004e0d7428e8205092a21041e08c4b092e10041fe818f19a214e46a48185001616fc18d85910afd009e4258d051896210464e8439092a0f0442480271086340c0c78cd122ee14642df8d0b07be3432421c849189614748bb818f19a121064218cf30176210c679820b10862104679484b908633cc41a8cf905c6210c679820b1086031c67948499a0e06a462548438342312a41cc5331071081642182051075211e32a86b6908720ec420c83505c633e23e3d0d50f8e1d1c4da483d8932121c0a2483b99e620ec0d18d06907720ec0c58cd0907720d467c81a1189605f41298cfe907310041ff8519251120d60c68cd1034e341c29c93a3034a312a418c51b23a910c6217843087bf0dfc1ef482f870a3622416c4e509ce16ea056c3831b19006e4bb88fd2422262200ac015003602b2414c44f232d209e25f8b66903f207c745903d0706410a412c33524d5208624a83be903f207c82883811d29207e1bf83851d1d206e16a90df0d49205e73988171ce9206625f83a2902f0dfc73848158b76423c630480f81760b74105476b866249ca2dbc04b0b6d0f7e3e2833521561dac1ef45b783e601fc2db46e58d6a1acc324869c8c6b18d43724809925607f44c34803a46a240a3fdcadb0fc51fde19b83008c0700cc30141878892061a018c03123491fce0168acc8fe3115c86c42fb88be0bea3f6c0851fc5)) (q (ReplayFast.packedGroup 6 0x3cfc38f818104ae431216dd0210a2e3a0c0178ebd05b626ca2b9d37307ff064479f43f583a2231483043459e0e145c017833124ee2272085c10b1f22389c57f8e830092042c7c883311c4e1d041a283c90406407c2928169005e02bc6bc8d771af6150c99686811ec61304040808f0dae1b4c85590c903ce079426c856b0ada408417f83010a661294226927d0f021e0c3c38777210a1eac09785d9028a036420785ef0d32479c84983e910090d161988203203e00bc17a901506be0e0404c86d70da642ac86482ff09b2079c9968f6283cf02049a081b91e7e078c0f34203805e0d12085ce271d06012405784c71af235ec10183ff03aa1494924810b271e167c26085710ae6031c859869907ea04e411992e724be3f640cc8f3e8217075417e82f5066240541af8b010a264e3c085861520450ffe741802f00920cc480f8345870a0ffc44e42039c4e3a0c02483311e0e145c101901f05fa2c041a29014918b3b5c3ca4345918a35e46bd818f034a3cfc7ec8dc70a72061c323834496030e049a242039e0e389c017889d0ea6231c0c786dd1e7e1b040f3c76f1d7901260248f9103ce080c80790b1265e3c1c486c1a32031216e05c807487e73d8c04081e484070fcc74181e700923e4405784c704064cb47b1885b202a030c1fb485b810200bc42d86e10da6406486484d703ca4082101cf9104063c1a42dcd050131080e0d1818b040640621f9ce83203e0e1428780491f2200bc0f380990dae1b7438286c910b640841f984d7203220960cb8cfc89af14cc8fa43f382e63c1a0f3c0491f22389c0f3900f21622d7a0f3ce8300923e4471384d703ce407c80a8023015e131c1f983a9101e4cb47b18081011e1b4c86486df03ca40841dd8ebd008e078c053480f9c4e1d065af8f9083cf405401180af098e143c1c280990dae1b4c36e90ab0dbe1b24837885b203240841f983a907763af4023807f014e079c79f900518b616860d58fd889af203c713804902ae3e447418d791af6135c412900f21621d0429184bb15e646e40a2813b0112075c8c085a0904b0cd41c08bcb167207f45fd44d79f223a0c80f85d507062c0426b8bfa901f012471380af098e203c41283f7202920967418d791af6209480790b10e82148c25d8af3121a4ec48dc808903ad302668683db1811203e74180af1a22407a26bc1df066a135a370c3330dc11f1604c90bf235501260248e83015e131c40790151a0a1f12407c0c507ed1f160608d0c8dc30e042ffc5092689012605784c70092405406383f680933a0c3e282fd009240647138d2b0046024436b90ab24da403c85881a91e0d0bf6040807f101e3d8a024ce27004602bc2638519191e45dc7b18f3f0102012417e901507ee0fcc05f83a91d7a07b405386e10bfe1b0217ec2fd1a570e0469542fd9c4e14648bb8f3f0092323c7b1808102ca008c04886d70da642ac36882fd1a57403c8588cf085fb389c176833505fa082417f806701b6144c6788edb046e408a3e2ce271d0602bc80f8d110f8a031c80a47c5a03e0e0c3e290190ba20ce45fd47c5a03e0e0c01180990dae42ac3e2900f2162147478391771a0d344626383f7202a0e0c686c97907ba25a2682c3830702407c94d900e99f70e0c1c2901519f30d2c8074cf19c4e3c1c463818f040714648bb8f3e81cb046407240af84060564057820296bf06847834aff835e4062057caff1f2205545af80af00f2389c0d781950356406479f8fd90aba0a2c2c34b5f859624b2057c4b502b602ba57fc15b0415135e858900e815f135c0578d051d791d3e333874e901f4d0c75e424983a6048a101c24904063e440ab82e090130eec84b42e1a67e2fbc0fd8b30840740144078cf104922bfc8028e83027635e46bd8ebd00fe080c5af83bd0752031c0608e27008e008c04786d30dbe029c1709021078a07cc2198447088a300479f42e1905a0b8479f816b04b614f4847909085c307b47b181cf031e3c1a101caff04060b1c802424999e209241708f9110122582170c20b0493054c12488fd19f233ec2368f91200a35e46bd82bf05c23f84685c1931e7d09260fb824895ff35e46bd8ed715fd33361ec897696bf2d7c2df9021184716ac6664b5f984616fc81085b516bd341e0c78f3e9a0b23d449080a312b933ee03c8e2711ca01944b64cf199f633c237fc1350dfd340e9dd88e899f7056c67d815719ff23f44c388e512a244b438087e5266a24aa67ed3731e7d02262ba857d0112073267dc15319e133e64c48cf7a42225da57fc5a115fe407a668ccd111b51afe09a86be99e73f647838975034a4dcc7134aff95fe246a340d32d0a4a3d8c99080810d024082518ca17134a05ec5184aff961a160c57f4cf1858a4012676cd1d0f99335e0ca8eee999b16a45a842e185c20b6466642e19fb20b847ea441d95da248219dc41d0a8e0cea668c06512b1333e2d585a9165933361739004997f0d9465f4ccb8fbe1cac3d94cc9a20a4cd44904cc591de07f447f4cc195a223ba496c1f9125932fe96082ae89ff105c2da918289fb13f427f4cb985e233ea44fc505113d0b9617288468fef14243fb4cb7817e4bb2658c5cb1961061e21e8186913b0e1444e421f8cf2087a43dc62f10f51f1601487c48033004400c4379891e0de24c1c4e513051ffe6c387fe89ff0fa427f4cb183e2) (q (ReplayFast.packedGroup 6 0x58638293a6827f012406f8f07025204942ba913b097a05b428c8d7b1c4e063c6788f3f27aa1e9429c8115027e048a094c0df20420494024837b03a23a0c7b182fd0ad214bc36990c9037226cc89e8ebd200a1dbc80c81a91c4e069c05b82d71fb1037e810901f024a01241bd81292032227c3cd879d219242ac0b0855b1c4e168479f80df1ec622040408e8281bf4c54294852b2046403c0cd80df1fb208c476d45a1807235e46bd872900a23d8c4d98ebd016e1c7c8518075273e043c23790c48ab70584810804906f6227c3d086db0ab6067479f455b824a01241bd87291ec63a0c0408023012d05860b090208a9f3a0c297c02d15f50586024837b113e1e743828f070d723a0a094d01f20420494024837b0252147c74181611c4e4c547b1808127363cfc2ad888082c30494741902100920dec01181610a3e158c39481cf1e7e05e452181630a6200f40cc900f1db63f64176850f046608948118fc503cf037c2f3877a8253407c810804906f63c1c741802d025205867b18081012e1b4c86489b301963af43b7913c82533c1c02481252042407c0f38e271d0600b41bd939b1e7e14bc75e807f0b6e025c80a86d7018a0d5c382807912ea04a40b08eda8a5f02dc3f641e79e0e3a0c0c78f3f1e0e1dbc3f98ebc824b3e44092901903ce065c0d683558a9e3cfa092c1e70c0204920f3cf91204201241bd81e71ec63a0c040855b03c9079e1aa81250a4a14bc0f3455b8ab61c62297c03903a605e226bc081107504960f38f9100920dec80f81252032135c80a8e830a5e141444f87c50f4200042adc6db0129135e09290191f22079c26b852f904a408226bd01f0092079c1aa81251d06135c80c837b113e1e8436d803900920dec2978ebd00fe025226bc1e70d0233e2092c35502d2079c024851f18ce076c092853307e615ec1d082ef2676475c280860710ea11948af82310cb904961aa81e70a3e00e40248d791af6408426b83a126760d442ac855d1306049443a44d7a03e3e4474181e706aa147c01c804906f60d5c26b8f3f0a5e3af403f809503261b747ec86c9046646d428690228a5f013442d44d786ae45da1f9c35709ad0d567c88f0707e63cfc1aa890c87e7062c7c84355a736079e7138f9115fe012440783551f22389c0f38e8300460dec04c86d321920fcc29785330ade4d2c89483f5a10216f21f9ce831f2240841f99021202a074c3cc8ebd01921bec1d5891083cf01241bd8397201e3a0c01480990dae1b4c85590c920de40642978e83072e403c0b4837b0a72449c71c833107c20bfc08a84d90a26079c8118f630aea448a1aac80f1c4e3e44024837b203e3a0c01180990da61b7486486c907ea3d8c1aa83a10ab62bfc741802300920dec04c86dd0d921b4c86483f51ec635e46bd852f02d214ac177857b0a661404020858721c21f0c31a81cd1802381c326821e8ab7405480f8f91204246ac2869023046616821fac56703ce40642e9884a86ab0dec1aa902107ea2bfa2a7d00522c63f621fac53310120fd4297c1951e7d0fd6299851f109e42042ac4355a36a065444f850f0a1a3cfc80c900f204614e402083490ab6186493043438cfe47d4434817914860cc431c8615007a403c81186031db5061e03c807500a23cfc0cd81868493143c5824189869242c20c3c12b1fb10606368806682174c9498240e584a64012057c25908950126057900f0092148c072831b265e40640c083f51f2206b408541819e0e02bc80780e5265e406401d818103463e420c0c1a703223f6479f80510311042e2758fd881cb389c74180af201e042c5c8802300920394047807d010209247b1410b9c4e02bc80780491e0e060471385231d060bf47838023011e1b4c86481a92032042c75e876f1a0d042e6478f6313664084299881524910126057900f05de0124741901f02160d2c01d932f19f6405480c85d1030e05a42958b91061e25e40348342834302042b38edb0b1200ac8604187a032407c80a8e831e0e00b428287c503221d02085d01f015e403c7418049021614ac020830f172205a471382ef030e40541a4901903423af40ce8f3f00ae0d0e07c90b6834302bc8078b911d06008c07286c0830f02bc8078e830092042c5c88e2700460e0c04c80e58dae1b9c20284eb01f23f640728eda830306847c8410b821640541a488c682173c1c2888e27004635e46bd83830f8a4084463818f19e6147486985331e7e061c3238342815f0124085833103020d547418f910d02407c3908357203214241e4802f05da02bc263932d1ec605940409345094a201475e80b925da40842e685690a5e079438a869721561e442a783010c4e06b42f991cc900b020401786c10da643240cb81e50e833cfc9b990208e433e447419015070200bc1a2809909b2142436990192192471c0f38f628d030cc410143558302042c1aa901f0b3f14941fac1d518ed0d560c0810b00920cc47418cfb06aa40541ab9019113a1c843d0850f015e131c9a2889f00fe408465b8ebc86ab227439087a10a1e4d148d5808100fe40847b18ebd039e429a0c0c10b1d0601241988f070a2e06047c88345202a0d5c4864345805e0b6e1c0928101310606741804902160d1480f82fd1e0e145c1988d791af64d141c0901506ae0d5480c83f51ec615cc16d8d791af601340d381911fb2) (ReplayFast.packedGroup 6 0x1e6c126867702764a2a3cdc24d05ce45523ccc79b0f32466466b479d81c208cc0ef424d82b609323cdc7991bba062c6f447999c02466477e4795872e077a3bdc453081d09360ab82870ef60934495898b0e5e24fa3bdc24d0ea7054c47242919572306c0bd8c3a849b0a1c126829102ae2512148c291049a19b40ab89028b4743dc2d14291849a0a423a0d2a514710a460ab829111d50936149824c8e7b116409d914701b21ff2126c24d02ae250c9658781220a359a126c15704e20a643a082e70e7a040c22c82cb0c4a4b2c3c08785232a1df48b08ac70c824bfc090800f056a093439b474da14a05223a0c1570e811cf6497873d12011d0614888e9020a2342397c9db0e5e45ba39ec109199645ba390d17b12891c76478817b12710ef63dc8a38802b00541de44f388b203fc51590fc84cb0ef405e84f28447447c0de8cb3256605d40bb87c304c900766508615114218bc5e18631237a1b0411e90b90446319c00e8cdc8e274f142664711942a24c2373c039006e0902370d17b1281181e15f86068dbb05bc0b488b88d9349fc4cb44f9942a247a279c4f309f216ec17846c182de471235cc64523f11a862048b02899313241ee854b27891a5e2e28fac8d030fa4433467d84e2090233dc51d10c50936391824c8ce717bc909464d879e1a82227c44f2769141613f85048c8f008c3604635851e23ea310c67310f518260b68c748aab131433d42ef85de2192298c45d0aa9133e25284ce876b028c298406f88de01ba0fac1f50e3a0ed214fd2ff053e347a303c10f147d0bee3e682fb0fa917fe39f8b730162441423c847721d917ce20c89f48bc7419c51445b7883205222d0c6092455167625f8ca281c71b9c07145739cda15cc7dd40f19f623e9c1c08e6c80df0a2408780f100de04b213cc27926bd15ee3ae83888af336446d28385192915de71a8dc1070a39222b9c3851f4d06460c88de88ab70bdc7b8454f8c66043c147826a8a632b3491b92948a5f47644a045299b5e4d9404c4505822e1e2c13c8b8489df378c4b242a18ce20a8225ec6212259123627784f10cf90ffe2da8a2287eb03fc37f43f3a34248a21efcd0311a10e9e22389128687074c521418183020d0a1cdc1d30f31095e1be8826815f095c057435580521fda1a1d0111c420cdc8034317897e4fa217fc4c1194d0bf628f81b98b0e14e49cc805d03710b5e39e8cb0840f11249fa4201809e1f2a0f3c48b074d072e245923a838f123493141b980b625fa0d3c18d1fad06862bb85ba830f14cc2df85bb105a15e491290d68303060480483391c3d060619983351c4505e6145865a82c30ff4437413f8ce64aa43474129a6161982092c51f21a5025e2958096824700648a481cc81cb10645c840cb8072178a04cc7c304d502560868b152171000604a80010131025e0208419063101e603a807908e22c52025cd751ad21024657404986620c5a007c125001e012c2b780490b3e07542928e270b3a025c80c819d02f23cfc0059370812f14cc1a14049801e012c024837b1e0e032c71393731e7e064480c912906620d5c1a89015201e025c01a851705fe3d8c3a986dd0a9d032e783856f00c2063c4638cf11e7e14cc3b783f4812f012c0078125009235e46bd81d102460244741807d097a0e6c3a6900f0dc24062048c56f03a21e540e386770e21012e007812500920dec80f804b2032141474180910252389c9b98f3f03363f6404b9015074217442959315046206847b14097801e04940948e2726e63cfc04880390092407c02590191d060dec062809701ca3af47b1807f03da032c38c86db15f600bc67c81868253003c0259019033a06c41aa40e5839e081a04bc0c5234502460259019001e3c1c2b988c68097407c00780490a66012c79f8e83012247d40728125001e147c06f8f63010214cc434804906f6008c0cc8afb1fb21b4c86491dd05324014149828b05810246024812500963cfc741901f06f63c1c0c78e2701223d8c0ee85670a5e1b4c86487931d7a02dc103409180963cfc783818f1c4e0124092800f1d0600b4679853306f6425c0948ebd210201fc2ac80970a3a1b5c048900e825302dc1ef40e59c4e0fcc1a883a081bf073c2bd8828812300d40b0404b801e14cc6bc8d7b0432061402e805b105a25fa007c00f2032049406f804b0b3e0754024837b14863a0c807918505fa17fa007c12501be012c2cf8e270a4a0754810804906f605e4521803d201e3b6c176800f1ec605942b480911e7e14c40cc8fd9046608948118fc50a26079a048c04b01be04940ea852502f200f476d800b0b3e389c741802305fa01241bd876f1b8e45dc3898ebd05160cc40238fd9012204640c086d6801f012c06f812503aa14940bc800f001a167c713804901ca08040e58f3f097a19dc34c823303323f62072cdc70a7205ac28c85750f4a44ec6a9858721ce106a025cf07009640640948f6307fe4084024837b034e3f64741852f0da643244d98ebd01ca4ea2094cf07009604a406f8f07203201241bd81231d0601f4016888680973c1c06f9021024a01241bd804b1ec615a409f913d1d060bf4863852e827f4084024837b0ede3af44d987190db6153a025c12501be3c1c810804906f64d0c75e813f27363cfc02581f31d060bf401680970dae1b4c36f8161201e0e5c80a83ab014d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9e22684a30ecd1fee40389bf100e05643fd88d3100d1fee40787fb122d204684093d5013616946248732901f44cc403c80f100e2452407c151122920261208c671909201e52489d513762c343fdc27f0ff5201620c87488ecb3d343768b92876f028c2da90710dfa1c043b287e5076d1fee91a890485430a8491442c985320b223f4c27f05a91f16143928e8f7345448e447738bde1a0c5dc4753832a0482155cc0b055641c23a6d1d107721f7c2f79161149e45723a4c1490e9205645834749948e1d3456c866d0e911d360828b0b0e9a1d4c3b9891b24ea0b2c3d0c3ad0f3b130409d8677042e0a2c30a8c6b217a41da3b9c753137211648fb8781220a2b2c5768b088ea71d340828b0b08e20a3c10b80ed1b5a20cc11c861718ed1d3641a8ae10ce226e494788891a3a0a1c3f187810d4a1694584885f0b724f5457a4749906a26e2355c1f70d561b823a0c16d25811cf6722818f1e9d1c862e585c71e2e3d2c0c78e408e23182445f46f5a2963efc82d85d720a51a5e34b8fa91f66171c7da46978d2e17442e58fb88d2f1a5c7d546e19986173c2ea90568d5717342eb904e8c1732a49f086f50fb1181e1b883a284f3117413c45d9894e199c17d86868b1f226459344f983f62c42248c3cf0c9a16a43d485d888ef28549e843ff9826077a178c6531635006e0ab801a822b327408a83e905e10ef62c187730c150afe604896d199a261a146c8af228d088e1ff89d08393125c24892d923cd006e0ad84770446072400d828d0292054c67f90670f02441415f88f311de4cd447f42bf89460ef200dc153044611dc0e486ab00360b2427c82bf0b6d13e647292b1127d0afe8338781220a0afc47991d911e10afe251844d057e1b8223bc223253a07260ad81c88827479c97d41c9839226240e489010b1e24bc44c898c8393054c11181c908260724111810523621d3423b84a30b86052223bc74d094a23e2209d1b111ca4d6c47e41c98392104c47841c982b6104c480801b082613e447e81c90fbe1e149138477261113e6390841389f2104c3d044f989f2104c3dc44f98826054c27c815b22b6254227cc15b11ca1fdc22f827d1f9a4522209c1051286054c082866d11d10ef68a282bfa202347427c42ad8a963042111c15b0446240c11188fd077a0afc111845911fe23bc15688f30ff64cd21dec2230e410afe11184131201088e111898b044624ac15f83bd12a24a0c5768986877b088c20982ad13110afe3a982238826088c4c882bf12ae4a3c25185b6857f1d041d6897d131e487c3888780855b0ef400d82bf247e181a111c223094e10640a4844d00360ab487e8783210a1b743038781220a4a3c48f8aed12a5181e1de8111057e04ec51f92b9223e00543a442ad855a0ef439e8111057e181c09d8a3f2572447c3f4874982260df4471473da0ca1f9a156c1532635088e253873d21fa1e0c842845908260ef400d8807251e255415f813b2632085c07c82ad029219e411188b88e7b104c2c7c15311d1104e209898b08260414481441388261fdc25381050e9a0ef415f931901b203e445a44138e7a23f420993970e7a054c3a444138e7a054c31c83530b1e2abc33384130fba47422c7c73d02a618e42c7874991ca202438087e523a1163e1de82bf0276085c1568679223e06f40df84bf06fa044400d86ad002a163c37581d1039e072c11d830724c1104e2fb84ab097e42143e784128e7b129c39e87488e9b45f4479473da72e1cf42538749a2fa1f1239ec45723ee1e0c842914901b21cf2209d23108161a1c06c82f50b02104a39ed23102910ef60ad83bd128a0ef449f83bd100a25042538459099a1e0488288108e5f037406d8008877b0ef44c583bd0e7a1cbc495473d8ea60ef639e83bd12051c860a988d08ce7182c339925c877b0ef420c81490946113439e87208e83054c475473d877a1b2620c874c8acb06b472243bd8d9226240a986c9077a23a42b289008d931b2449f86c913161cf400d86670f391cf63a986c9901e1d0436481051206006c07c873d11e648a43a487de8e7b03e4253810304fa12ec39e8ae70bde491a364c45702a61b22407c10511e120160a988d68f97041453a47418e8226243a0893f0e82262c3a088050f9520268968950900b09f4312814911fa17dc8cd817b1fbe03644bb87fda29225423e5c7530e831d040a98943077a1d3688481488e83054c1a98741020a1d3490e8a748e9b1d34481474182a60d4c311874122fe27923a0c15306a61b263a081050d911d063a089aa877b0ef455f47678b061d9c98246bf8d7e44b216ec2dd073d1e7645892268b1f006c95542e78bde08f2171c6b916350ade31185f722d6474200dc15700350a4e7bf829b1eb90a1e25284a3119d006e149801a849b163c835915f1a95006e0ad827105c6006c47e890111fe23e4311930e8037056c12682e300360a1c1738105056d0b9e90b8954856f0adc4bd42e38f96166417382e30f391fde67b88fc8f97055c14987cb13221f2c481815b0fdb04144c547cb82b61f2c3fe815b02a61fb408287f68ffb24044c484a7251d1fb613882870fd91fde3e088e48fdb23c446892bf1886482c2f7854d0292278423188f68f9709340ad895112aa1f1608288f28f73056c4c447a5a1b605223d0c15b127d1e6e89a911485b34c4c7e5424d85b2) (ReplayFast.packedGroup 6 0x256263815a803b007435a809502de18a204ac893003a1ad423884c1000e18a40768615052a09043dc8177051a4dfc3178095109518be317863105c7217c2a6869c851b185407684710982043c4198c8505c612640a2401d82aa007411c8893051a1ef45e28c1d094a4a3c55d47bd820a22ba146c0ed051918d61628634803b4a8c07691d3052a0072378c62308ae1ef2126c6a90499039e37880e6851b0a3407347418e82039a44dc89b01cd0ffe1ff80e68e231c440734887a5ca039a3cac79501cd21ee44380e690df318c07346098c12039a2a0c54101cd205643d80e68f9321bc07347b99896039a377d2f101cd19d69e180e6884b1094073461b902a039a2e1d24301cd16668cf80e68b2f170c0734595a3c6039a2c8d0a101cd15362a680e68973164407341d583aa039a0bac17501cd074e0e980e6839f073c07341d183a2039a0dfc1bf01cd07060e080e683bf077c07344af8b2e039a20ac59501cd05de0bb80e683af075c07341bd837a039a1d8c3b101cd099e2cc80e6849b1f2425784612286184c99e84b904ce44ac070803f0cea0e5c939824d0829104e20980e684cf4c8c30d8cd282b7056c11c87b902b2099a35fc6710d7d099e0aa88e70dde258c47f93ad01b209fc133892d05a91d4e07f866708a609d48c69293119a1bb43a946ef92a61bbc0aa88e68ddf258c458898f0dde23fa168c27f05a122c647f915b247225023dcc15b116222d44b1898d0472055447f88e702f60ee49ac89790bde1ee44a948b582b208e2458c15b047222c40ac898e916305644b1898d02aa239c47f874da1ea1d340a4415b82b608e696a82388ddf09fc84a423997de22d4517827f17de2ad445a8a2f04722f0407f933f1f9108e645a8a2f156a03fc0738bef04724e5c61586ef128222ec61b86b5050622c245dc6f10f391bbe09d824304ea22ea11cc8b5145e2ad407f8bef1872199c11c894104ea4a4c466929122c2349c61b84191856114c3a942398472085c61c86b3116a28bc55a80ff17de4ec49cb80d9185643bc2558c37111617bc13f86ee847330e455a88b5145e039c10b86b302762fbc24584bb18d630ac87a8c370516050c11c82e1039e09fc7c348bb8bf208341639068916b05444c348b1a2aa17bc260919f27624b4c60c48af82a223fa450c8670cbd08ee10b823a913f14e4434489d98622f149ba8aba854310cc22384451899072609a82a0802b00540e44413802a104a3a0c0150e81226e00a8c148e230054388424d802a0932294c0150a5104fe00a813e8133005404c4887802a32fa304c0150c11150600a854090f700545cf486f802a2ec22aac0150aa9219e00a915e90cb005492d4863802a253a430c01522f11f0e00a87c28d1f0054347485f802a479a42dc0152245213e00a91568dd70054375484b802a42da41dc01521110d9600a836490570054848454d802a41aa280c0150a01007e00a801e855b0ab461e854d181d0ab62a482ac831b36c40c68db2905325045c3858316f515661988558904f226c5e88be107a62fba412d0c504d5203e238865e9013342407341d983b2039a403c67727ad1ee64af80e684cf1d0c8b0873f220a02c48f882672381093e12793c88eb700540b692ac8967042422687b8853f005407091eb096611ac90c427d88b203fc13a888502410996081827d053d042e085875a802b099400a48058ce22e5a3fdc66718911d261998e2c8e4f082c7c641db83b6039a378c61512bd18a614a80ed0c2a08f200dc01b01cd07760ee80e6882f185c5518240848f036408d41678dc6419a0b1c16302ce091a127c04701b6009408186c5232a105c0ca824e882f1c9c3148215032a091a073c41701ce1d243fd8419195a23b420bc0e70e921fec3788419149a105c9bd891a8de31fec40284171236129c94786f1100e2b9220bc41701ce1d243fd84c72286055c56b48078ff6453c3fd880702a204144de4807900a105c07387490ff6450c48d84a7251e05444d8480581ce4e5c3a446f181ce201220bc0e701f21d22073c41701ce05443fd844d094613343c1908511da0414947828901da246440389090c2e085c37888b8900f043c6d6828901da2b94238880921711bc60878c772171105e07381510ff61134251890722f623b2073c7fb089a128c0738417135e45ec4c9441781ce1fec22684a3099a1e343a388070de209fc08a83af85aa0b9e0ff8940822b09fc22684a3099a1e343a38781232a040c83d82d5032a47f2073c7fb089a128c2668781220a039c9478a3b266a292a073c0e7147a26c456087fb11322b8a073c7fb089a128c2668781220a201c263815f05ce203c1d7811517462f5c2d280e6822b0fa4088882b082e169408a926701ea12249d8441787d2209c35243af8ff6113425184cd0f0244143b08829148a28ec41284170b6a11f421383af07aa292a414c7fb100e113425184cd0f1a1d1c3788ba3159e261416a827f135920965228c0b14750b9e1738993147620942d58a4a904f001c09d86650cce31ac48d929705fe10e445d4825900e1bc43fd844d094613343c091050d4e10ac41242e7842e1fec08283ad104e26f44db828b24ba1d8c06c82e6904f1fec40386f101fe209613f8860901f1fec22684a3099a1e048828807148204141d68af90f3a246c5628aed15ed201e20282cb2639)) (q (ReplayFast.packedGroup 6 0xfe4243867f0d3a15340e9852d004e05941248d471a2e353c6b08d3518fe0bb428985e70536020401782bb0e6e1cd439190ab0f6a1e44864820f042a0c042fe856d0ad606d406780d1080e189424181e10efd092624b883d045608dc243869d02d210042a68231049210ec21e826b003614a42a8871a8a53006c21d842f0cbe1c6a124c497107a08dc243869d03a605a4200854d007a10e421785390c7505760cd815d004e074c694883d0462356421d843d045609241358529035a227c6cc45298336057401381d31a5220f41188d590456092421d843d04d608dc217865f0aa24e8c0d58c6882bb10ec21e883d046208ac124826b0486066c0bb8237007a032c0b481b30b0e14a46a38d611ab234d42f3829b120a084441c870d1aba1c5c0ae45879a5e346c6898d290bce0a6c1088c790e1a020438b81bb0ac2166a294c83d045606cc21d843d04620924135803d02d210e421785870c7606cc21d843d04d6126424a84030a721c7c04685290f2d161e121803d0b0e214c0d68d3c90a706cc21d843d04d6126424a84030a721c7c04685291175161e166829b041e214a124c5870492009a2c3c19b107a08c40e98d291ab2161c0c98cea8b0f10e42178587273e0d82482c439085e18ea124c169019620f401e8231046e08ac0cd8249036610e421785870c7522ee0d58c508f2f06ac62c463b86c20d6c482863a8493006c21d842f0492197c379871b81da1412379cd171aaa065c66d42498366076c00d8839048a0d5c1248c7f1a2e353c6b08d3519b6357404082ed0a26179c2b487970e360792124c6f30492064c45d8c728493125c24c81b30562344c66a829b049122ee24b849903660ac4166819319b23394673829b07022e82379cd1b1a8e064c66f42458de6091468d8cdf032a3162379cd1719b6065462a424580361bcc24b849903660ac414d8245059a3354124424596d2335412281ab188d1bce6898c51032a3362124cb6904fe03b44eb419b82ee006c41e822b046e08c4065833102d2126424b843b087a121c0e781d5004e0ac434e819b0de609ac1248d711ab235046488ceb053609145b680ad03320d5c63446f3887210bc29c86f326e6082c063835c849322ec6b48249190522ee21d843d04d622ec4838683121a092463e890918e5243669d8ce512130a6c1228b76920f363c1248c92917731fc1248d4e833720f411b8497090e075434e84990456073c158802704620cc4483819b1175241e21c842f06b60d84062883d0c77014469f419b887610bc32f819b121209246498c7d18fe3234483829b0c762f22484c43b087a09ac217865f1b1e353c69d8ce51b161a0c122863b1739066e6a38d6d0336337a45dc83d046222ec6cc490799061a0c64949058932125420180690172023400f424981020922065c90507d60fb40b48499092a100421c843b087a121c217801b074a099c40a914701da08c411b822b12120d8432f80cb120d242621d843d0a721544483c26b0d6e14146b14905892a121c1cf47bb83621eea463c339066a3a223e4c3390f923f9a039c20100e522ee6ac819b19d51f1e21e84390806231a21bc433086e017a320d0171c4a06c47eb450780ca22ea132c3cd239d092e08182d50f8e1cfc3a18745232a1df48b09135049619048fb850704c923ee16a873f0e8a441489a92dd21fd1b8e22c86e30b6123e613f91e091db09d488644b1896211ac2aad099171e111c21c84af0aa9239e252898091c70b2c0af48c188aa31820b7d1a902dd0a8621f82a091431b04450429f8d520a7a13cc10304f100d601a93a690f720ec2504541851215022ced34d0b390b7e00d82de8b6b4acc43d453187a614c2155c0a30b6a0aaa2adc1f70ab51e2e24588c08a0b1e2c45285051409234e00d8964918f017c00f48c58d8e077a45acceb19de1a0c66f4857892e125445a88571ad922ee7138e4d0d06392207ac0f501d2007a45bc0e901ea1d6a26fc2670741083e864858d041e084400284df037522d66cd8d9909410c4610b831091632eac5d3810514ed203e319880e816702cc2e785d520bd02ce82885c920a5005e00b8013016522be78683371bb5208e0a4895905ee256a3e4c337066638420cfc19f1bf91b8645686e103523bc2102c02f04090e661cc8aee825704ac061815e865f17a419747bd817a057a370c1af11591aae22c902e8d2f154444d46298cee22da2c5d0bf0b1513462f0932509a1182634b86ab0ba61b820b0c86702c1178e878902c8ab706cc2c081da851b066479342238ab60a3411189a7250a18a43ce916d075a08e22d0d19d0f4d0a364f98223134e456c68e89410f020a343149067247208e2111c9a7146e088c4f981351a02056a111c2230ab725044d3918d0f024a14501815b054e178a111c9a70c520a2c10b8111146e0a342558405250a208c9db823902be1acc1d6844d1746419c50c85a50f021e0c5eb9085013622e44e8822326de05d45c8817703e2283c2ad82698c660a2c1348217054a16843e4860884d3085c134911f037a1f0a2f1ca350832178a3dcc267171d18a651a810502b50a360ad828d0c5220d45144629897618a45c181510c624dec4c64631987a041455e4629946e10649bd8a34851b0074514828d098e239c0ab816e851b46a411c416fa7ce106435a4153a6ea254a00ec153003a) (ReplayFast.packedGroup 6 0x4d44a3812f08d619fc1f5895d0fea155223cc155019623d433391591a8a11ec04d8479102242644ac831d08ba49c223cc8f522b211e48c687cd0eda1bb48ad894702aa032c07f84b50cce256c2c186870bde27840a484530906467420644838292114c17a840910464ecc08e43eb92ce199c47a82ab1241066e0aa82b680e701cc4a3819b07d6259a20ec7010fca1072039c2b70516085c11e823b007a248406c88f50336001c31980cb01fe259c2298667056e0aac4ae807319a204743768a1512c501ce2368811004e197403986b301ca4eba1f5c0cb124223d489687010fca2bb44b142b786ae259c065896511ea258c1f586af098e13bc37b87c112b2251c2a3845f056e082a1abc9650876066e1ab819a88af100c0a4442d88d645c21abc40312ca188c065845307f623d40af835701fe256c4b1892124f22bc424087df0fc62b4c21690e512ba0c745dd814c887b259421dc15507d5101e4b0928f11e9100e2018947080e23d48ad92391269101e201894712c6258425180cb08a613346648780880745b40af43f9942a24821f5c961020a23d21efc10515290d5e47a921112c90c06260869c85f746e435e42f38f962e72165cf1b1dde06746ee428d9dd63c5c0ce8dd884ef09fc065426d9bee0a347c041c1819603fc08188f08197070447588d50cce006c46d815d11ca088c9c485ab15da1f743f087cf0f56032c46f84ad0abe160c2a185dd0d0e356c1e483d90bde238446e8d6f11663ff496f907c8197006c46d81c111d609b415988d902760574472822311aa2bb43ee9085096a199c3f39147049603640a488d1095643bc15588e911c20f8c1b780cb073e108c926426d838223ac00d88db04464e2446a85ab0e9d092e07c91468493006c0af41c18036236c0e088d711a20b1c8ad88d9027641a40af820d0bf209dc8b688e883830924319801b11b6235411193890b5623445cd91e90f52070413888e508d61aa46878c1f0cc1092600d88db11aa23a411185ab263e23443f1910521ca070447283df0f722384392907083831e040ae88eb0596419c0cdc16f029105760ae819b094e09249478897038225543648932849323c493f937b089a16dc48041c181da452416588970492070449c4249a212082e9cb8148838319fc26386b303822504364898c83830bec25386670b06239c1ed86870f022d4c2f79105128646dc14a8f668337066c07681e1083205248338783210a0a3c17d81c10b2201bc0ba85ef21f623cc4a48d010ce604bc8a3894a8383066c07681e10cce10640a490670f02441435285a5021e42e4238828f0c66105c08882cb000e419417d820b0436070413642458932080441d41c1894e014441d801f028a46e42438489218a14040e082f30afe026c2c08bd7103a0acc479420b81da18d40f0c4710c66043c85c9065042e0c442a7803900a215020cdd37b05f6129c3338901251e25546d683ad0bde25ec34385831319057626388e2824f0a0c22b824a819f09fc91a40cb896a481425c84af06de130c09d84b110c2026c194814d221e1c042d28c44815b09fc033408d8932125404687c680670bb40198355253e1d2a013c02702ba02b2013c0ad00820ff45c88169087610f4217801b019e032c1a1802706a2066c11b822b0cbe049c379826b0e35049e24c840300a2007c44181270f45009e05680cb0686009c1fe8b9102d2100440a8397019e126421c842f06c614e48a3843b087a08ac135824481a3096c10c40cb815a006c065867f07fa2e4429584950876121c217885507460fac0cd82370cbe1adc0f080d1001d066e0cd80ac819f02b400d83fd17221254243888f019d078620083fd0c3e2b52068c6831b49032e06580ad07fa08dc068419b87fa0342065c0ad019605761fe8b91093208c48a340cb815a032c1fe822b01a32e4424c914681970ff40568b910932125c06581f7076203441cb81d3004e0ac40ae819b03c235546a38d351aa20a6c2eb8bc683c3034406581f702ba066c00d843b085e197c28280ed0479066e0e9802707fa02b45c881690802205499d8539048a08f20aec3fd015a2e4406881d302d2100440a8397092e0ec400d80cb008212642018439087610f4217826b02fe14e400f8363110602d486e896681a305741fe80ad1722125c1d8801b07fa02b45c884950876121c21788550746197c1f580d082bb0ff40568b91092e0ec400d80cb092a10ec243842f10aa4b441d1865f07d61adc00782cd12cd032e05680cb07fa2e4424c849700360ec40ae8d171a36344c69481d3004e0ac414d8bad05761cd4139820e82bb0ff45c884970762126421d842f111e073c6b88d4110aa009c158865f10ba0a6c5e440d18d6e358a065c01b090e160405683fd1722125406580cfa5a2082a065c01b092e121c34e83fd015a2e4424a843b085e34c442a83a30cbe0fac35b40ad8662032c41e8231046e006c0cd80cf02ba03440568d2124aa07841c28c7883c32f7413f80ed143902b6198883d046208dc067815d01a2160424c8487015a06b40d5819310ae22d429c93a3108231ba056c331019620f411880cf02ba034400d8331015a0b346b48203190502b62c08bdd035a06ac0f08c891b16317c1ab80ac83c30dfc1c28c8b191a0d5c61f40d19a9e080c63f40cf833620f4115823704620cc40b484970802))) (q (q (ReplayFast.packedGroup 6 0x4145c2886b10da0a640d880d9276212241728b7d079a099420486890d0e0ad40a38737013a028439742e588da0fa46c09267016a169497c8543115225020d8c01b08b2204c279840d00c206ac0d882f50d02250497b85e085af006c0ac8b8104fe006c5c08b19246a25020ecc01b02b207645338b81020a0b5a0ecc15902a20b9c0ec89df020a0b920ecc2e702b203ac20c81d905e62e620ecc41901f209fc25d9095276207645b842e782b205440758a7514de265c2d884a70f061f3c07c8419272e29cc0ec878905664bd485d8a6885cb10644f142d788322e12161c06901e903ae0a8801b05ae03ac17283ab052e006c0ac8a6f05ce0b0c35a8fe485cf4e5c17343ab82b203ac53782e505ae1064173ca6d20ce1e343a391bb14a10b9616b80eb04fe265a16bc01b14ce03ae00d80eb05ae05645c042d782b203ac4a082d702a2277a16bc27f246a2c62075c2d701d6054417385ff05aa09fc20c89dd12822e8c2d589c081d7054400d82d701d610645bf40eb803603ac5b4894100360eb45bd89d9094a13041ed919d08b2168c27987a7035606c42f784d10b02228a16bc01b05ae04145c242d781d613040828b7502a204144f188a5233a18fa075c01b020a0b5c5c28871251e347425184a50dda2e545c6815101d6278c5c492c511f10b5e16b85ff251e0544251841913ba09fc1d742d7803610649ba8b7e858317fc16a425984b206540d78f4684b33ea40ce8f2a84a3217c34c421980360b02104cfe71fe60e1440b41ed92e625b493f893683b32dd40828a64834f308c11c419b86e64db2093c625024d06661b789fc827304e4441418b996a1c843054157a7f6451a071c35126764cbc43a855c819b310415a40af8c3e475464d4011815e131c008801b02b607643934073803601ca057c01b015d03160ae8902815f00440af901f00e61acc00e81ff0e4d017636380970b2e1ada02dc155044500ce1988c708023004480b80331e0a062c0d4805a802300cc0ee8f05031635c46b980cd09ca139c28d80c51c4a038c79e8183030a004402e81cd034a3f5c12980af04a2195c8d6855d20ee11a4172901e81c700cc78280c5031e3892062c0331e0a4e6c79e80e3203603140d340e3905a0332062c0cd0a3a402c73f818b018a404c1c0939b1e7a2d3c0ab8eb90b4a07cc1d58b4526de0fac80f40cd8316016c6b98d7103723cf4019818f1e09024e4d9852d0e3100ce0c5803300b703047124033831600cc0e78f60806700cc80b8e7f0046055c75c804700fe016c79e819903da3f5c1188ed901c61014119901d0812402c5c8822506f63f0c06681650125038e019901700b63cf40cc8fd704623b640ab8eb91cfe008c1128fc3019a066c270879301c61c520cdc0cd02ca008c023807f0412155202dc51f1ae235cc0dc403380c2150c0ce86411e7a062c0ab8eb90e523d841128fc30336059473f8023008e01fc11882331db2407406680332016016c2028b9106f6024e04986d70da60024864884280b7062c0ab8eb900b6031c809405b9ec2066c6b9833905ae406c8b1937104320aa4629805b04b22c8435d8b2280671024019419b83e207b480d8f3d22c6400a0c5cf8d0316405c0cb81af035a3cf47128fd7273e094c801418b9f1a066c79e818b03263c147eb8233003608c40ac91b90602211c80f419b9ae235cc17e81de82af02f48098e7f0336402c1c080b51c4a0cd41d080bb03b63e340ab8b4b1672173c1af87b72035055e8098e7f03360e840ab80bb03b63e342db85cf0906406c3db90168b6f404c805838103f22f6a0cdc0b51c4a02ec0ed81df1f1a066c02081951e7a015c3ad852b00820c3c074884a8b1341d40a4458794f22ed48a789e88aff3b4c7cc8f930d423e6a2b6c8cb1fc115ae08682010259157e5918b2f16ba273458b880116ad10f6370843c8aab1b4c323454f86622bca16bc2d71365151e2a3905b20b217247db4547a2ea3eec2e285d31f7d13ee6d492d889db13b427d859b033515068a6912f05a914b636d86468a5310d4934421f843e1402277ce13066a3fa2258d0430ba64102248c4911c56409419b902a892312447148339204d124619a8748843b3e5c1998f9283d307a410e4487827620aa241c5d10bae3e321efc3df17e511ee40b838111863faa23cc45917a9115e5bc876316f510f67098d391ba510ee147880e883b10742e885cb1e39107678885c51e25101e28783850b1242fc00042059462286c082899e805301fc1024025804a00a472a4403a65209aa1fcc02f0a1e0e1486143eb8caa15721f1c6670b061242059c0b31f763efc2e38fb084df1f0c137422f858e08bc35e432d8dde099c0e5425d865a09721abc1d70112077a15bc5150a2e40fa126c05d00b64b8c7f041d983fe01ca0cdc16902da0762039c073029210644b2843b056d01ce0398961089a128c0cd893522f623d20cdc07302be01cc4b084a30336101c4a3419b81da078421e40738fea066c039824d12cd01ce0cd83e312c611ac0398479126901ce1f5814912c60d5c4ad8583095a199c47a815500e617bc34383f90f990fae20c819a87c725742db83eb02aa100a1abc7f507c625741f58357049b0554126845687c7258c1f1815501960adc687896708f623d420e91f088f7066c47a896302aa032c07f84b508f6026c20e814c88f7) (ReplayFast.packedGroup 6 0x31447e87f701da1ff48e887dd0f9e0acc1f981c90ab61a22062c0cf00e60414062461980e6033c08b8249098e056c56888ef00e61d3423445f58cd217d43b345898d66003a23dc0d901f21e92234c469019e1dfc498847b098e05540ad8ad1019511ee48184690fda033a234c98f0efe24c42d5846904fe200a234c0cb08d205540a4898b1746240a234c0cb0c32461a191d10d235d0c46191805a851317bc1249187029217dc3f6890281af11a402d40cf9202035c0aa80cb11a60254067892e84170f241ec840881af035c4aa847b019624044c488d302ba4dd42c4899081af11ec06580ed1312234c09d80d70416043c1448311042e21bc0bb815d13221834388420b82761f244808989128645ec226820a8f93262425184a50292092c4bd406f81da01bc0a2447b822e0922104c7c91fe105860b0831880bb11ec104401b803601722afc01b0abd0f7e00d83de8807006c201422f803608ba3f3c01b1161141600d85048257006c095416f803605ba3dec01b0f791f8600d88268f3b006c3ce47cb8036333a170c01b05c11b9600d86e48883006c22040078036001a3e3c01b11211f0600d88948f73006c41b47b5803622323d0c01b15111e5e00d8bda8f13006c5ec477f8036259a3b4c01b17c51d3e00d8b2c8e97006c545474980362f8239bc01b17491cbe00d89fe8e53006c5f3472780362faa392c01b17c91c8600d8bf68e37006c5f9471780362fb2386c01b17f11be600d8bdc8def006c4fd46f380362812370c01b140d1b2600d8a008d77006c5d546b78036279a35ac01b174d1ac600d86b08d67006c35946af80361ad2162c01b05891aa600d8b368d43006c58f468180362caa339c01b165d198600d8b308cbf006c599465780362c4a320c01b138918ee00d8a928c6b006c547461f80362a422ffc01b14cd17ee00d8a8c8be3006c53b45b7803629522c3c01b1529161600d899a852f006c14b42c780360b1a2aac01b17e9151600d8bf08a5b006c5f444e780362ea2270c01b18d5088600d82b1055e088416344cd982e4152242c7c31899120e236887288eb14a42369241088e300222bc3fd004e1b1a038c07100b5110e1199376884b0d7c02d406f81da17c4142883b00de04dc437441f86de1026933805a87a33ec40608e3e875f3ddc14d8fce8757006c59a42f383b6075c16bc5250b350b062d683d109f213243d484750ec22c3a14fc8ed235d07ae2c1801083b307fc3f4415f83fe107a02dc05b02b2057c4b7405b85ae1064179805b02be2a7460190670f0207ac59f415f875e07fc02dc05b02be0564491415f82be016c17981d9075e295c4e381ed84fe0b020ecc3af02aa07b202dc15f075e076414f805b03da088a14fc1d9053e0d060ac815501950a7e0ec815f075e07b417985ab05ae10645058ba3133907660af82d703b20bcc0ac916d12de25cc2d583af0cce099613f881a83b30ebc0ec8265153907661d782d70832226454c90670f1a1d1c62e415f85ae10641d7815f02aa0bcc0ec8151053e05745db9375180d0a7e0a88149003a05541799375174616ac59041d982be05541798a7903b22a648338781153a441499a8a5683b3106416b415f82be29e454e8671133a0b5c1d788cd14d2106454c8a57266a2ebc3f182b3226a2a84833923905e5057e0af8bb313d207641a082f283b305644a4415f875e1da416b8d1d0e7e0b54138815f05e605644b986150d820a7a0afc01b05ae131c9ba9063251e057c25283ab07aa076420c8c07084a0a1a1d5cc0f1806165c5fd434191322c8216bc2d7068205640aa88dc86830ebc1d5834114210b5e1d78409153e0b5c1d544098812110c0ac845726b2252222bc409088605644b8444380360ebc08b82f30756161c6c29375182205bc6024409875e10240ac815105e60eac5088a9f181a22645a044098812055446e8409098e0ebc47b897102f61d9434d89688813006c1d781ed02bd0fae0ff82c087af16142fd85d8875f006c4ac801b150e006c59483af05e605444fc889917a50f363fd912c875f006c0ac895886d7099c43b41ed85e6224c1d7844d06d605440f6436b85e60ebc1b583ab20ce1e0488281e1181a2bb45a0436b91260bcc1d790670f02441405883ab06d630440f08b8a875f4e5c41a43ab87560544179810511ed0eae1798105133a0bcc8a78283153a121452b41e181da07821b5d16f23162a821a0c15112e10bce00d8bd105e62a6a19ec2b319c607f437c432189360c02179cd83141a056c0678b3c85cf40547418381201d0b9600d86b7001d0b5e0ac88f683b325ac0ec815917fd07660ec8a968573006c3d041d99676006c0ec8a09179a09962ff8c5c83b305444b541b18212116413a8442828f10e41504137827604da075c85b0cb502865168ab3225a2efa04ec09d01d605444cb81590036299c53a8a6f0b621e343a38c5d14a102760a8809d02b2277c07589e503b2277422691f70f02270450a8940813b006c07582d7013a02845c3801b1b0a2da204ec2d7013a028613f845901fe0ae44a0409d8036076416b83ad050e03ac5c38b7f1052006c22c84cd0f0a45843aa8783210a1d7c1d68b7b10d621b407f809d16f2115c032868d0d960bdc1eb85f50bf60d0406d833d07121514190836a813b006c22c84cd0f0e1eac3c187cf210a1d7c3c083ad16f6)) (q (ReplayFast.packedGroup 6 0xa4c10ec25b275105861ca834304ce075403b804f019212e425f837b02c20d3410e825904ae14e413e81951cb909f601181951e46135c7aa4257800e0104295845702d2095c4344259800e0104295845702d20494299825790ce216c02c865d0462212a10ec39500820d0c13381d500ee0dec25f804f019205a40b0834d097214ac6e08df30002020436990c903ca392c71785331136218c84e84fd043105860b08e451b8237cc00080810da643240f28e4b2696065c6f44161808205a40ca816100ae212c11881ab035e3fda0b0c1af1e9d038e0108f751d1e413401184d720a606749a58f4880ef013c0648159008205a425f805b16ce025c00d80f9272e0b942ae884b00ae4bcc029827704b20082029cfb11c020ce47db404f82d2056425f803900ee124c24e813b107601a40298051009e0874292859f03a6099c25c80c302824cac0b092f301c6006c12b827d1f623edc3f08b4705660ab213ec277209a065c7a442778fc22d1c16682b3055a3ddc7fb829b044a3f3a12bcf3f1f22065c80c421d80ee030c0e3407780ee12fc0618145007205a4074821d00d2007c68c83730686206210ec4bf028a03e403b80c30d8e074c1d04077897e051405a80c3018200e40b4815100c205640ed88830a4a09f403b80f9045608c407a82570632496402784950936137c158821d04ee1acc6858fd8843b08c41158237000e08742ae82f1111608647ce8fe503263d1210ec05b05021f845a382b3050a100c10c873104390a16159865b05260ab41668ff685030a0432d8ff507a2367416687e68503100c10c8f951e82064c7ee427d82d20b0a13bc1d504ce1acc7c842138976071c109814484e70d8402d4265817a0052127c4c110f509268589223172101ee02090b117220c3c294846301f2001c03d884a83c302ec00a41d9918a055a0e0c1df0a4207220c0c2190a0a3f920b1cb1d0a06145428b8319208d0576432801482ab179c0664153835615920a4c7cb206d043e0ac8014819f377c19b8f2881970d7c0c0805a80e740341c08e80802b00540394075866e016a025c5510c85005600a84c700e900560ad80cb019e012c00a916d11fa24ac06580cf002a092450a873f021e078449f410f8b2624aa065c04b002a19dc09d807502aa032c039845f021e16641339147076213541d080d9042617bc17a814908221dd484284dd0f7e321a087c075098e056c0aa80cb00e6043c5688cc524222492087ca71198101e6357915480eb09240258893002901be911805a802b0054067807900de23cc082895080df005406780730ce201bc0a484510502477c2a4815280df005406792290fca1d1c311807300de032c8688c5d11dd01be83a804a802b01e400a8419029201bc03a88f3254e254203ad15b0d0a23f2037c07911e224cc9ba893e802b0574319807900e6012c2608007051618343608163021e11c421d80ed082e005441982410b2a01bc2c8869d00ea167c0ec416380f209220a9c0790472054c47f415d8c2a012a084c26703bd01e603c81550196131c039804b02ba04240b180cf02f61d941dc894b01b217bc2ca4163a472012a084c155019603fc0258adf021105760aa80cb00f203fc03984c702b6057413b81ff1f91057603984c702b605540658079126607fc487407982aa032c263815b00e623cc338807911e207fc4664079809601e4084d239019d01e60aa80cb098e056c660807280970424025807308d2058c478824f02ba033c44b807882bb012c0b181c11282012c0b1893f08d204242d887830f9e129c127804b02c623c462783ad1272160c34385ef02b90706025816311e2042408b81c108d2131c0ad8667083205740a485ef095609940588b9b194a05342d2893b013641fc881805b077a24e2132c4690956093c0b1810900961db43e6877b0d0e03642c191491271093e025816311e204240398469126644b4058873f0f0216c40ad90e31239058e084807308d2199c31688cd125207fc0ad415d8212045c0b18d6f04910426039846902ba012c0658155127e11a4039916f0fbe1cac47e810904e61ecc49541d98ad60a141fb82bf1a4635ac1668d508393077c9c681d682c7045c0a4807302c6072413b8073009648d448e41c980e605243a9846882c701cc234875300962502062c275222e419c0d888890dc609f409987810e5a02c40b1824e80f31c74141847b2291012e039804b0682025423480790cce23bc66285ab04c901e6062804b06820254039807905161644360842d09aa072439f81d8839304440588b9b194a285439985a5013632e44934079818a012c0e484690cce0d0420c814908a612ac2f7809500f2247c47982ab142a25343b687cd0d0e102c2c0858305ea0e744a54079818a012c2348419029212ac2f7807306821a2c03c8cc48393031402583410832052422984690956185c1458111012a11ac25a84c30c6604ec10b837d051209a40e482b1090e125c91988250226212c11b81dc85131fac36e87ef142a1db20e4c217027612ac30b81110bde45241be80d9046e09a43bd82b103ba1dc433285810fa501e6957912c809701cc234815d08d2031420c8149049203b40f0807311fa2544159804b0bde33b487d404b821e42e4003828f08e218cc21d8add0dce4cec02586b900f103160398469019e186406581550512) (ReplayFast.packedGroup 6 0x1e04058912d178e006c45c88890fc64884313862b174647c409981310e661f546278633023e17bc32e859108da08ec0b1411f802a11648338783210a128c45c887f10fa1e9c2f1868701ba16042878563216a077c0ee8407008e030474286c3031a39e200dc4a311121f544428c4f08b203fc00a801b172209fc8f091c11fde39e410188a6813f0a2c11c81510446116407f804b0832007435983ad042e0a1c87e91510f06421404f88b90dba0a2c10b811f047a185c08893b10f1605d4134411f846e222a04fc41918ba2d62025c239003a1c8425384190a5a187c3e387c1002a054411180ff21fa4a3c3c0878509ce02c48829161075a197c3cb83b707ae284c88d92210e661da42d285b30b5e04c409986270136027c9b787790d8a1a3402d401d8096047c00e815b044619b408289410aaa05bc15c852d26ea139a08fc1f9023e056c00e82230096131c1d6866d0d5e1e744a041f98096007411184c1023e056c2638c4f0d5e05bc30a81f9177a128c889812f168605120fcc6ab0f8a0f2413783b0823f056c025811f003a088c5a19348823f056c0b7804b020a13042f78615113a1684618404b823e187c00e822302de2ac40ad81151282012c090c0e70f39012e00e822302de2ac430f815b0096419a08fcabb0c3e00741118283023e0b549e3815a823f29840fc861e80971e048828a810a5e1e048828a81009648e408f404b8f024414540804b023f48a455d404b84fe08e422c860d0f0a45843c091050982211414586150ce2420c090811f00c20364120859502ee039403282e300b60c94025425b84b638fa0b1ce8502c63c220c8c2cb0e7a06a40c8428988724942142c05b07e20052126c24d030905460a880148503044c42540c98192005213cc24904f2005406081de84f30c6c911929a84ef08ac046426f8d22079a135cdef06660ce46f6425d9ee63dbc19a8df082c30d7c02d825d04d605846fd426b86660ce46fc425d86be016c7d4825d1bf901d603a88c71b79097619a8fa084b7413419b903c80eb3a1c6dd8e8d06be01d211dc2c7042e0b1210fc3e700b5081e11c87490b5a19820ecca33056627c20e5c46f00b5067e1ef870c830718ec3d886f282ff216c433821e82b310f43dd88ad033e375a05ec5370a660f1204ec28b0475009e21c802719c1023609d82b080a71244212404f82d203d2014c4a32419006e0ac805307da00a4027801b02ae072c11b83010d6501de3c087850f1a02c48b0874704f2088c8e486b7227e1612027c007009e05040298077005205641f6809c809f0564027805307da00a405e808d0732041e34886b2811b14940b484bf085e12640a2803d046208dc13384b903a61ac40468a1f1141038e07f8fc8813b1acc35782672286076204bc6b30d5e184c4514077818e014a014c053018e013c0ac805307da016c0b484bf000e05440ba8177017a025c04e802924de0e940ab81cb015e12541b88237045608c403b84730aba038c3e1922b0a0203ae31b882480ef219c932865d0cb6140429c84368053013c0298151017a0fb404b809d02ea0f940b484bf03a604e403b8029015f03d4425402982ea12e40e9813902d205dc43380af005204a421b81830a7a041c11b9149058a38bc0758f9c820f196c1189149058a38bc2bf80eb835e40ca014c1750972074c09c816902ee219c057837b224e14e421b80eb0cba08c48a482c51d823b747429029005240e2075c2370466452416287ff1f3a064c7f240af82d204443e1801f015e449c29c853700bd02be14581690cb603ac0bf844280ef014c05e81d3027212e41c9804f02b205441f68097013a01dc0bb8175000e016c1f28169097e11cc2ae80e302221f0c00f8107040e023498b80ae840f001c0bf8d5308020cbc9154107800e125c8dc822b04620a84626805f0bd618dc6a940e38a0a0a5c0838e1a815f45240bb8175000e05a405780e30ada089414b8207058a09ba071c4b9000e08f40c0922b0dd6097440a40af800e05a4119822d015e06042f48484813b05d40b484bf01f24e5c25b88ab1936212c0ab82330c1e10dc40a817f0301025e003805b097e0e5c22b80970d8e076c2ae80f9272e46e42e082c50a8e088c0328e2e80ef0cb42cb86c680a7096c25f8077073e0e842928371093a123c24a9141062e2b6c027816902b20dec13381d303aa0274064843508921114433835d00b6459c11580530562003c13b80e2813b01dc56d83170742346425f839f093a096c02780c902d208c40e9822b01ea0ac402a8057058a09ac274809c84b701dc1d0815904b3099c35941619f3e0cdc7d440bb88ca0164427407782b201dc0f384bf038e05141d180bb06e601040278169046e006c11580e90d5e1b549328697248102ee03b81c704961b1c0b484bf028a0e8c1b980f5046208ac11b8151091e079c020852b08ae013c0b080bb0192073c1588259037211d429481810bda05fc44d4259840e10dc162826f0cba060205dc0bb00ae380441f8f8682c305a425f8077038e05141d1837301ea08c4115823706e2123c0f3804f03ee03240ed805500ae15f4220845724564af4177407782b2099c35983950686099c0ea8077009e032425c84bf06f6003c0b08e6d1c023d7400080810da6432412d8fbf26963cd40ce8fb7069a096212dcf5d0ad222040dd8f351f3a)))) (q (q (q (ReplayFast.packedGroup 6 0x3e40b8843105b20bc4087825d01960c1c32d8691091a0a649d4824302aa1f640d5820882ab083c19c83331c1e381471982cd02a9083e27782cd056a06ac39a820f1c110976135825c85b30a74212809501ae2e44133801b0d621bd2028c2d9019201449b8939b03a60a7216cd34b07361dbc14e42bf9eb23e2c7bd8487057d046e80282d902350d3607c82f0869718843574349960600a40d343478b9a006a1a1c0d708c20bc21a0c1cb08ce0bc219fc5bf05390cee29c8558866b391c2e88e4286631d3c1598b54865f027c02d432d8532221a193c525072e092499043258a66156218dc36b09361bba18cc2990f3d0c5608f820100b50afe14d806e853b182400d411b855201be037829c818b06c400d406f821e031408d90670f1a1d1c03782bf18ba294a189c31104de0b2a16fc5a9121507fe0ff801a8237046c53e8737057f0afc08780c505870fac00d42bf80de09fc14e429f87b6006a081c223020508fe9e6801a8237106408d4213891208fa08dc10f018a084c08d829e82970b7413c805a8237052c03782bf229e2a141418459098e1bc408a87f10bde0b7c8c793a101b229f425181af02350afe0378a83164e0a9e44c801a8297006c153810f018a225c0a542a780de043c541858f0189084e35d81050be106c603285b907ba152c3c2875522c20cfc47c40fb86de0a3a01dc03b05dd010e07d87d126060b0c021406f82a201ba0a5d37b150501be00d810f018a01bc4f689990766270a037c999018a01bc4fb86b7112e27d420c89ef089a084c4f5814b0b4a0a9c085414b842627ac062806f13ee225c4fa841913de06c447387850eaa1e04058821313d60f6c25291690296026c120854b11810906188826f078906c606286b7112e27d420c89ef089a084c4f588e70f0e1eac3c1875f0362275c14586330b060f6c252847f09020e243b3920f071e02540ff877280df084c4f580c507b60904188806f13de49f43c0899904de2f5c3ed8b9a80df01bc120c241133203e410989eb228648444fa42419332031410989eb11921e0c3af878107b612944f7838f24ba178c06c85ef231e04bc8f28581071211f48884213848227dc10989988483043c12080c507ba4c043c0910515da270a120c241021e0afc1b784bf018a0e7c15f8311221e1694155831313dd090625f89ed04820c641a0831513de04c4674431993da16a41e9810f018a1ba44cc424193da09044f78341062b16a4062831397462662120c2f513da0aac2f9831f07a6116c19d4213821e03141208267021e03142608213240a27bc61489ec84830f24184801513da16a437441778b220444120817705ae006437542a783fa270a14fc10f01890a7600d86a10be2054435b810f113203120aec30902ba032213ac3dd0a9615647d441b182a206c413a8419018a007495389ee836306c40624275818a0a9c33689f4836300744cc4167889a059a093c54105aa10845e741158982188c84d82d50bde1cfc88292270cca1abc34c40c58d6a29fc0a889f104fe031400d4103813e0b72062d2351649028618883c4803b028433f801c8143006c050845904ea040c0628115036218fc8a8912101b21cc42608145025e445c591411584ea29f4833878d0e8e448452940c58036028413a8103097619b454280c514f6084c1e4801508f20a7406c91431505031622c8103260a0f6c3c2847901b2450c5418625213e04c477f401d814200741898a84803b006c05082750b621e343a39121098e090c08b885914a6031400e84bb0abd0286050801b022a07fc0d841158982116413a811503fe0a7c16a83c907b61d0c8b087ad01b2051424e836b024e2a9a08ac45904ea106447d81fd022a2972050c80101420c4e39881b08143006c4008731100209d408b829f05aa0f241ee83d507b61cfc3a28aad155202c489a836f097e0e7c83382ab01410c3604a831100b50a3e18883c0802b0a3c00a426f84de0052036c06d002901a6034801480e301c400a430b87de0052184c3e50029031e0638014817f02fc00a40c18182005205cc0b90029030e0618014815702ac00a40a98152005205ac0b5002902de05b8014841308242124027892a009a056c02301590916249824483b3076436442c183f60b02110c67904410a4e1498f908427099c1094029889a00a20cdc4bf033500960118024856f142c15b4307866211ca182c33106250bc6198831885df0cc418a42e58662157202dc36300b50b761ad805a85970d7402d42c3861a016a15fc3e100b50ae61a4805a855b0d2c02d42ab860a016a150c30900b50a3e1f6805a84df0fa402d423d869a016a036c06d00b508ee185805a84730c1c02d42238aa2016a0fcc34700b506361ac805a82eb154c02d416386a2016a0adc34f00b501a6034805a80d701ac02d413188c6016a08fc32700b5027e192805a812b11b402d404ba35a0b7200ec6e3242a446a00dc0950472006c04f801d0472047c22c91f70f1a1d1c00d804b112e31745b2404b803a006c0258238823f0544111409f8c3e04142aa404ba6f62aea00ec01b003a18c411c401b8472012c00d81510446106455890670f1a1d1c62e8a60803708e40a88223003619b44a0401b82a2088c20c8239003a027c00d8c331b0a2ef200dc23902a2088c22c828b0096419c3c19085094600743598419013e) (ReplayFast.packedGroup 6 0x56e0ad8015228e057402081d7019216fc05588b682e70a840aa934d002a12fc1d181e7038e12541b9859d0a7614cc29e80af00d20c5421b81e102e301040ef416b808215f40ee4159808200540ae888702b1057600a81e102b303ec2df4155802a202427a81e101f5054e5ae8c2f15661c5c51681fd03d9051e01f834c82530a6c7e3411f897e12e4303411ba72e01ba089c6b322861aba086c5230219044615981ea81e71acc78440ef8ade0f1a044c0ef04de010406381d703be005404380f30d2a1a44291808b021a001c17f8088821b0ff4970883c81e703bc00a8041010e03cc15c82ad058a03aa079c4c11afa4ec2077c0c700821e540ef81d70a4615d40248305001a00fc25d93b1039903ae7849033035238ba072c04103be4ec4291854e81a30a941624087818e077c29181c880d71bd400d40519b2e34cc2e78daa808b08640aa404180a201145c8852b00820124035804517220144079852b008205a418780d1109501ae0b4806b107603ba028c04501ca014202bc0871ebd01460228b910a560104024813104920c3c4f080f9045a4ec40878051039e1ac40964051808a2e4407c810f0a56010418793b109d60924358818100a20b147ce4051808a2e44275852b0082012409889e1045a0c3c07c8169109601a422b8007023e044c225805101d6064c0d581531bd20ae438f80c880a301447c381951e72098c7f24045821e056413386b302b20e5c0ea816900820544295830f03a605ac08880c9003612e4022806f000e003c08680570462089414b884b02363674149825500aa175c0a383ae821b14ac020830f02d2120c43381290446095a02bc15902d201040a8852b061e074c0b58111001e0e5c13381d5008a01bc0b88057021a0a4a088c7a300d204e4057410d82d2006c037818105c204441ea815d03f60cc202bc04502a205640ea816b0a560104187800708ae05a4115884b028a01a4086818100ae015410d881513060baa0b8c52b00820c3c0b48fb11b3a3fd40d5822b0a0a40c4010814504be056c122416b82b20e5c13384b903a607540a8804500de010429582f101f21064358816b044a08b40c0821b058a05da0b5c01b1b3a0a4c1ee82e082b314ac020830f008a001c22b815903b605ac00a801b05e2092c2cb8419093e1ac417285c10a8d05ae0ed80450afa20620acc045039e031c0f381c7228e08dc11583b1058a0556359811a828f010422b867a825b0b1408d410d802a03240ea81c681d3219c35840df9e763e240ca8e1c811b09dc8a44045808a0232068c0410a560d04086918901e608cc096408d811a001c020852b08ae0c3c8a4813b01a2128411583910562073c0644045811a001c020852b08ae05a4187813b02a2043c0cd87bd008a02bc00380410a56115c0b48055015613840e781bf067e260c43140d1800e0104295845702d20c3c9cb819b05e202fe03480ae811b043c046801503ce07540e9852b02d20d9404f82ab0cf219dc24d837b05ea1acc05f868f0a72058c1df80d10d360d22068cfbf1c9609f474b40bf8cee1acc046801503ce07540e9801b02d2127c24580410dea02fc8a480e902ba16fa05fc16900d202d444180ae811b127c020852b04960bc2043c1b3055201bc14d8fc080f70bfc037405384ba1092028c0511bd601ec0298e1503a605646db80511bd6014c70a81d31ba601ec6fa801b010e385c2e78e111c36023470c8515163a09946e2408d8a321a4c32481c906161ac2029c07b1bea014c00d407b828e01446f581d11c2a073c00d85c70ba2385c0468e1280a717242e98e17010e384a028c1b300f6014c0eb8db703b602fc04080871bea382c9a580511b8a0c9c0f18e0f14b61b4c86481b5053638340688e02817f01ec029808705d501ee02981551c2602fc0aa8e1301be385402981b303ba382c70c86830a66159c28f8db70ab202041fc8e0f00820ae4187807a82ab037c70a801b0ba2051e0638e1081bf014c0ea8db71ba60204016808f0dae1c144248e19017e1a7c70940bf9a86386a029ce1700a6384405f801b0b8e172c70a8e1303aa051a05fc0531c22037c70b40539c2e014c6fa81b31b6e075c04081e50e321b6c0478001005e0dec7078189068e384a029ce17036602fc00d8dc500a636dc04187190db6023c000802d005e0dec6e98e0f03aa062470a85c51c25051e0a381b318ae31546db81dd0102146404781b90da64aec6f041479ba600b46db40df9bea02462e7801a811b374c70a85110a66425c6db802d02e61c2436d808d1b8a0eec7088383000102366db87f31c29021e30087b703b501ee70c8e1100f638542868e0b0d06021c6e9851f01be36dc6f583830ace162c00040879c22386403d8e151b6e0e0c0168aea80f7315c62a80911bd607546db8dd301023202029cdc51bd626cc70b405182d601ec0b0808d0866014406480572696051c029871f02aa20ec04381450f160b120aac03d1592084c1df41478192055403dc52b08ae01040b580c9011a015c9a5807b0686120c1a0883b04960c1c16c408d80a2076c29280c900ae05ac0468041061e212c07c82f1065e1c7a046c0510192051c8dc808d02ab0874029408d811a014a0a3c2310456014c38f93a9028e14fc1309333011b023416240878a7a05ac272805701ea021c14e822b0286050411b823101da)) (q (ReplayFast.packedGroup 6 0xff426280a9017504ee06c811d00c2032209cc17b0a8904de09b815105920a5c7f2413782a21412096c041025a09cc21f8439074d04b602093a30186034a072c4d30ca61ab206bc0d705b901be072806e803b0a6400e409d813a01ba04bc09700dd01e603c806e82470a649c34121844201ba08fc29906ad042617d806e820708bc03740fd8d7a01ba079c62900dd03a6403806e81cf048403740e38e8201ba06fc5b500dd032e45f806e817f228c037409985324d5a046c41b00dd01de655806e80eb41e4037407189c201ba02fd3b100dd01669b3806e80af4e54037405598ca01ba029d15500dd0146415806e809719dc0374045855e01ba019c13b00dd005e151806e802b085c037401385320b12005d2d90ab1000600580c70002004c08440018016022406380c30002006c1858309002a16fc3598f6d0f9607fc7d38e01066e3eda009c00b0112170c133823702ad00060058089002a00042e1861505c900060198013002e076c25f800b01120e942be8299091e125417e8157046249bc13280c302a2147c0b4801506f608dc192855901ea14dc02f80fd009601140f4822900021b6439c8051038a09b2028cfbd1d6607cc79940458016006c1848015061601140288b51139e09fc298405180160c2c022801b002a0eb40d88994808b0114330404b8016006c18582e103fe07ec022c3ad0b6d005e00582650186054401980130a3e05a425f8309002a0c2c0e984b9027201140a2803d0462005c081833b04560aa404c82c6802f08c401e81d30b02147c0b4801b079208ac081833b058a026406f801700ae0b84166933703f601dc32b4045801600cc0e982650186004c28f8169097e0c2c00a84990926127c09d814105fa156427885370cea055402f8281026e0112019c00b018e002c061803303be146400a833b0f3100ce005830b0d65004e063800a801b072c03882ca8017002c00d84bf001a004c02583a303ce48141d082130066054408780c107620144029813d07a60f745108507184d014e25f804b07460e8408781e70026084c01983b10d65014625f804b0746084c1d0803f002614741a6404b80260034005801b03ee1604257804b0a86075408781e101821bec2ac8539243601440d38e4b1e42063c7aa4051821e0962025c2670b02004c005801b03ee012c02a839506de032c0a8810f00a6005e02883d307ba005c3a4405380aa0e54025800b03a2014c0ea8013001a006c1bd82990a9601d400080810da643240dd84d90ad231b478c4055895e004c006800b003607dc25f839f02a2043c0f086fb028e099c2c0914900de01541e983dd14421d24555801707e90156028854b202101460378051056601543a48635076a198202ac4a716d50146028801708aa152c26840518d521c6c16087248097030400540138016004c11c83a10a32006606084248027043c25f80130746012c00c831b01ce1aba00cc013038e079c08784bf07460e84155800b04260364025873b03c20bd41b88373091e1254006841f01ea014400c81cf06923a5c7678f210fe6417a028c6b101d202540bf82230629012e0b583a08027043c00584bf04ce004c1cf8495091e03040ea84250372012c35982c501e63d140c78e2e8097002c25f810f00260e7c24e81d115b61382009c4bf0016003420f82670556004c09d80c1028a0bd408f804103a21acc06c80190cf20d247258f210352063c82d8d491ea9006609d84e08027002c06081e102a201bc1558267001a107c00d801301b2006402586e10b0e1c6c39283d50d55012e17a801b03ee01042c4801702a6419c2f1878d0bde1d1c33e82d48033002c0a8806f0556099c2c081f70cd60064025920f0846113422c89a30dfe1cba025c00d00de107c159801b0d660b140a44019801a107c0a8806f04ce162415981d90c6a081c1e6401385560bd413381f700821624037801b00260acc00b802916ba30841d98ab2802f01bc15981d9157209fc071401380de004c00b87490e52076431a8661040e028c229910b1b96069474e4017805217ec6c2872e80271c6c0148716801b002c2df800d03c20662006c4bf0b7e0dbc1cf80410c35002e00684bf073e0dbc2df800a801b002c006856f0082075c091800b001a12bc0a0803f017e4e84178400d82e20e82005c0550032006c00580b3001a3464257834d002d002e02a8019003602cc005804103a60232005c80900320ffc07a805503ae005c404801b016612bc08f8051003201ac08182e50ab214e400583fd08ca0162005c01300160bc413482c70096089c0be410390ce14d42ab4019897e051400c8317027601041ff4055821e015426f86b280b3080402c80c881a702540814055821e010408486b2802f043c0ad801b083e202425f80b300a2146408f812d03a6048c06c814101a60bd415082ab072a058c11e80c9002e1d6c443834900aa13ec43040d382b6006c0598519023e04b409181d300a2202425f839f1a3212542be81b90f3201a403681f9031a007c06a80d300964b644bf82c6825b075c0208317011b2b6c046822b0259056e087829d04b201aa0acc1bd00dd055640484bf033602ba07dc32b01560f0205fc015097e055407d8317073e346456d8141092a16742998425006e02fa07dc1730ade00540ac86010b7e16ec07d80b5065d05660ad813b02b1) (ReplayFast.packedGroup 6 0x9c4145835323f61e04882809905860b145314099a3a2274a045c99513820bc44e6403f807e0bba01bc03f006e1092042c14102860a9203ec26f0811010e042851b00fa0b9490191530aae06dc09883fd097614d429b8831000e010c225815105020a5a042c10f00fa054414b80850d6208cc0758253032101f6119828b0c96193c003865100fa02147f08190810b08cc06081c080fb08d441e407b8a4207e2035c1db03be01042b9881f00d60c2c821851f03fa01ec822406b83be010440f857303b601ac74a820103fa3a4474b851f00f74914192826e80d7077c0208579103e15cc1c280c30aee01ac0d7905880d7369c28f819503723d4a01ac25b084900c60618035018200c40ef823300821334070881f033100d606080c31d1e00c405a8ec9006a413411c903d005e296c36b86d30e0a432403581d3274e3c52035cfb11d1e075c7ba81e3038608946ce40358a8600b403581d70ade08c4119934905ad00c67d88e8f0062077c05990510082080481e904d0406147c1924031901200c405a8ec880633fd48748e8f00fe3ec402081d30a4a40f47ba8a5b03c61b4c86481e50386414c6ce81ad045e08b4826813f0ea100b600281a3000a0d1c0e98099005a3c4c5ef81971dcd00b60618005068e074c0168031011222bc5ef8035066e065c6e74035832e3b92018c02d000a0d1c0e9857503a202643ec80c9198e3c4c19b807b02ba3c2a016c005068e074c2ba81d10132150c01680c9198e3c4c212807b02b900b600281d304de16fc1a381af1bb500160e981d10132001477a80891de600b46e8833704de022c13280891de6374419b82851dfa013477d8e57197632f474c86470dae42ac3678ed10062050c98b4031820e3bf2016c1d1000a074c04c80c31de9001600281d1013239940d480c31b6900160e88099000a00b40d48dfa805b00b4002807f03a206a41328dc2800b074c0e88005009a3e440e981d1000a070433f857504a20264016807d00fe027c01a87070e72048c15d402d8a1631b2002c50b163a02640e8857504a2027c285800501863aaa002c02d03a607440b680b9010a3ebc4248c6d0e0600142c68030809b1a4c0e04031809a00c476a8037003e03547bd85e7065a085204fcf9f01723aa204cc1b5013e02dc0e8857503a602641288e631de6142c58e80b51d51026605b81d30aea07440da81ab0792150c0b082ab0a4607e4064807b1df206a46ff407b843a02649a6807a816f06d404f81b1016e05c47d140b7839e06c405b8e59018206a46df40b781ae02dc2858b1c816f03040e780b70362150c5ef828c81af073c0d880d703c23a6a06bc1b1035207840608dc8816f06ac0d883c90a863a4c187850b163a3b2c05b81a9065d027e2a182f507920ccc21280c1013e06c40da850906660d14734409f866614240da81ab03a20d1473581b503a60744284833305b60bd41e48543013e035a16dce6d1dfa00b416d40d78aea20b40fc409f813e052c06b80950d5d027e04f83112139094613c815d8a4607e209ec15d02ea088c128410d8a4635341178408803704f400d400180020432088c111003501be000806e810f000404340b38166006a024c00100910cd600093928317062c00d42df85be006a13ac27500350bbe00082ee8077000401d430580020c12198cbfd00350cbe19a801a829700040a542498002092213cc00104f1070600081c0864f17d400d431b88ee006a105c20b0035072600081c885e7000417940278002009a0afc15f00350c5e00087c4862b0cf400d42d780020b5a187c41d00350c2e258801a840b00041024309800213b2183c3e300350bfe000925685fb239c00d42fb89a2006a178c4b300350bae3b3801a8217042c00d429180020a42174c4f900350a1e000828685bb132400d42d98e26006a16ac00114610b2e5b5801a858b0ba400d42c1897a006a15cc64d00350ade227801a856b285400d42b1a63e006a157c38b00350ab6385801a8557000442642a98c3a006a152c001219d0a8e00092e885432b0c00d429da1c6006a14dd23500350a6600091f2852724f400d408b8002022a13ecaf1003509de000917284db329400d426980024f62133d3c10035098e0009232829f053c00d4261800213aa02bc00100ad097e000938e84bb000427b425980024d8a12bcffb00350956351801a849733d400d424599c6006a11cc001265d08de8ff801a845f0004990422980024b82113d33500350886576801a843b00041bc421b8d9a006a10cc0010cc5085e2d3801a841f152400d42098b56006a103c5a9003508062e9801a83fb172400d41fb8b06006a0fcc0010b3507ae0008a1683d3000453541e78002233a0ecc0010f4107360008aa68397000455241c780021e220e2c5d5003506fe1e7801a837b0f6400d41b58bae006a0d8c5d1003506ae2e5801a834f176c00d41a58bba006a0cdc54b0035066600086f88327000437b418f800228720c6c001133d06262d6801a8303177c00d417f83fa006a0bec5e1003505de00089c882e700045a4416b80021a020b4c0011551058e0008a5882bb4aa43028223082503b6076805882b700045a6415980021daa0abc03300e104e609c8634821308c4112810882ab0adc58e4153815603d20a4c1591bcd051e4e783b7144104e600081390f11051608786348177))) (q (q (ReplayFast.packedGroup 6 0x89c2db400f800e006c0a28459260e1e04882800f003a09bc3a582070ff21a9a00ec10f003a016400d81450f72003c0158095007e1d2c01880b500d2052407a403f800e1164983878522c21e043b084a5040e133c16f809b063a10a409d814b03ee00ee2a182d88063025402c803309820c34189822302ea04f4322864904520b8c04b80bb02420744064402b800e043c00e804b0066006c0a28459260e1e143be84c10d5e01e431d80770bde01c4311802d0c79006e00e84c1001e043c01581390f6a00c42029143267a184c00d8041011208ec317803b0e920edc330403b861a02ec111861b014100c6003802b001e043c39483fb095200c416086bf225a1d241b3870104de10243f288048063001c015810f0e52114c254800f0272025407f801d00b2036433083b7056a1d24376876d023a103403082f5062500ae0039211003a003c252866d054e4a3c02c80d90b4609c40b780e90cae19cc1d58d2d012a17bc05f808d15d2088c2a6401d8076007401d810f0d6600c4015800f0b0e022c04f403b800e003c087802b012a1acc018871b03f602643a4826f06260434828401d821e1acc018802b001e0a9c354808b01321d3a007c10f001e00ec087801d083200ae0038003033d0076003800f08ba043c01f802b003a015402981390bde129498382930f02021c31d401d801e00fc015810f002640c4044933d003900ae007803f021e1abc015933d0c2603dc020808902b201240ee830109ca147484780d1066100fe087803b8bf61ca418d86728057043c08980590bf61aac394401b800e043c030803104f21abc99e85fb0e521294279928f016d003e003810f080a0bdc00780c3016a00c401d8ec30d66401c743807f0cfe00fc015870e801f043c00d8589001e00fc35780d9231e018c30a91e480c7001c17b8405082a0c140328e1e8037001c17b810f022e006c3de8089066a031c1d480630d663b1471a806b1d163e9c023807f0c8e098c36986df014e08240f19045211e3dc2031c007021e00fc06c918f00c616048f285ef0ec6185409c4063800e19fc01f82bd0e6a1b7c08b810f01b2463c09780590ce2037400d8335075202243de82f709520fec031836d0e1e39446dc82af008e029c3ae82b50149018e00387770af5006e00382f7080a043c00d8e31207a3a1c03186b30d5e19fc01f80d9023246e47f3870f0caa192c040903b060200b4135403f800e0bdc08786cb1a2a1db431a82b50cc1006e0208305007e139428e85230a4e46e40ee8301211e1acc00d409f8e9602660038667095a07ec04a8369060e0ae42a1875d0f9a0e2434382f50bde22f4139408b800e02541378313021a08da014c2270cc1007609c8007022e12941698182800f001c059801d021e072a00ec08b0132007401482a702b500a600e808b08b20264153914f189e221444487e324421a94313820702de079c143831720ce444c02c8781026603645eb80290f4e04043c7401d803a027c0f380cd0f4e17bc143809902d2131c0e6917d00f10076045809902d2027c0f3801d03d2419c3c091050172039a066c09902d2027c0f390670f02441406c80590173089c0b1401d803a059c05bc0d900b1027e04c816f02d1022e04c808b03ce05440b7818e8117101404f83170115027e04c809f02d203b40c6409fa0ce1e040a8809e813302dc08780990236079c0b181cb2496088205bc007016707fc00380b3021e09fc0f6829b02e502ce0a8810f03d6081420c81e720ce1e0404fc2b502ed026604f800702a202cc08781cb0b621e343a380988167063404fc151000e0acc168800702be043c0f54099853a058a045c1510319001e00381510325001e08781c703b20a9c0b540038cfe07ec35880070006022c04c8d651ac63f647fc82b304c6027c0198e79023630b412c859104d23fbc6d0838105ee050c0428ff521661464063826f0b7a095a04fc67f000e026435881fb1ff21ac413b820f1fed0266045800302a209fc16a408b800604e2043c2b50755005606390508007021c00a82fd0f061d7c3c09105053e12b40fd82a91a022f5c8db8b9b0bb211fc099862b0bca085c1c4838d05da00bc289808f0dae1b4c3c886df0006029a043c01505fa015e15a8780802b4dec53192cf0c7605fc0a889a908b20052003c67f000e022c13891bb00ae1cfa00ac2090215001e33f80990d6207ec09c829f000e021c1d5867f008609c400a8672810f04e414f84ad010e4b342654015895a0a7c26587850efa0c9c2fb8b6f204618940668fd3020a00542ff408783f619fc358809902720a7c003872724fa1e0402bd1050441001e33f8033000e010c1fe88ab09760984043805720a1026633f8043095a026409c829f0166027c39391870305027e33f8099016604e414f8043095a027c2fd87b102a21cba059c1390cd602cc2fb82ea816712b42a2829f02a2060a04fc4ad04e2278425d80f9026206f409c84cb04361e1204cc271062a022e359808b0cd60acc08882450f9a1f5c882874701320b2480240998d6609c4145827720321a941a382ce8117022c04c828b16c205ec52f40998116010c04c8b19139e45bc8c382950fbe2d5c5b0877d04f502660458b1914be046c3a98b56811707ec14f81510236026404586b304e20b1c1919031021240d40fb812b039214640754099895a) (ReplayFast.packedGroup 6 0xae0df8006805306f40034021853e001a00fc003184d00760018c2e8033000c5124017800626aa00ac0031465004e0bf800e8023000c5aa400d80062d8a005c0031571000600081e1000e003c001800b021e00440068ab9053e00040fb82410b4a054406082fd13561e1c22c87ab0056099c55f400d802600040058311001a052c09881e1051e084c10c82a30641003600081e10019004e00081e10002002c00c800d8016061c1204001800e000c007810f002200340008ab9053e077c0eb81c9005a14640ff8fa88003003c00688090016043c2608001002601a403680b510960a3c1bb801f01aa00840ff8014802700340ef81d71012032405480ab10a203d402c400d9012002c0068249002603242128313015202ac28f809501ea084c869807c80271304005803900d202d4014828e801b001c001800f0016043c188801115721294020800d1356004c03080b5051e09fc12382128027001c001800f001600440878ab9053e109418980e50e623ec2005c00b0092002c00988090ab200f41928329015202ac1df80f50425004e28c851f03bd002e0038003037a00440fb800b0b4a004c2a183250a32043c0c087af226a232455c804d2551004e00580110b4a004c00381f7037a066c8248e8d021e05440608387002e0b744d24013800e07dc0de8581021e054406081a50f5e44d446480171349002e00381bd098a021c0f083c506560ca400981d5030a002c060860a802707841e18377078a0ca41958013030a084c060804f0315004e0f083c3093612241e2831d0866000c0038543002200f4172882f021e007455c8ab311921d5c460400b888e10cc28c800a8023004400980370a3200d40098037002218040284037821e004c01b80550d66013629981a10099015601b80130022043c0f083c30912126c372405183c20282026cd43060100de0038013002200dc0de81e104820a3c1098601103e147411e821913c208a201bc00700223a3c01b903d103e07540e88f151eea145c0408c6c806f00dc009851d00220784147821301f208a201bc0130a3a004401ac1e10079004e0038011002600dc0de80c11c7e00d4826804103523c5201bc003000e013421282f50622016c098830d021e004c008921103c20a3c10980d9006e0bfc1488c35053e3452009c013021e013418686ae809b03040084013821e1abc359804d0026039c1634017800e06f40cd8016809b001c0de819b2055005e0328e368023004400b804d000e000c00781bd03be075c2ba802d05321cc47d4404d8022077c0eb8017009a014400381df082a06f40eb802d019209e401e8f0f1d1a055476340518156214445b8058809b001c00781bd03be01340ff8fb0802f202400b80c9051e01a4036848900530ddc057402183be2024359834b0a9a034c3574017802200040ef81d70aea202405a80a901560cb42128033053203d48c7401581e2001a000c1df03ae15d440484c50002094408680c9015202ac00b884f0545004602080110426005403e828f016a0c4c212809502490056003810f0022084c07d91b9107a202426281bd0052016412780390042032404d92950dfa02c43d5878105fa0b847cf8e65066e0052014c007001e06f402882f703fe001c00181bd1f6239943588029193e14941318275185d0146001800f0e623e7a024c007001e06f40ff819b1f5100f605e85588023003c003803d028208c402481c501220044166805d00a20e047ed80551fd9014673780551ced00460038141002201cc02a8fff070239ea024c007007a06f40a0880900a2398c7c9838300923e8a028c007007a06f40a0880906fe0e047348e610093015410580a106ee054a01ec007001e00f47d882e7059a08c47fa403d8092074c292810f0286050401e8809098a018c03b86b30d22021c250837702a60f1465c832901aa004c02840878872208203bc6b303a603cc8008f65045604a2031c4c50282050c024806300aa400400782cd04623f7202ac525045e074c02a406383a6149469182a51f2a0156009822b0195012602a800f000e0124166823100b90126024801080ab00a47324017898246e408f8058802b0e140be4003821e000c33f8588800719fc359800f002a19fc00181f90ae20acc131825d01c6055a00ac007001e015412182b303f601ac74a80c703c2030440f8ecd1c92010432390351e3e077436b8b1d002e1c8c26d82111fa1000e0038055000607ec416806320be003c003800300c60acc00a851f0a36027200ac00700d607ec82c81ab0029018e28c852102f10156003800f056607ec33f82c7206a098c12e803301be3a1428185190a4a40cc784802d18da02047b54049800e39f41c29006807f0bf4003403b83de07cc7524031800e028c12a4019818e0062015c007053e129404a83110482016c2d2803a8053001c71d8faa801f0544087800f000d007620a86110601003e00786410d920bf43c082b50b09006e3d481a4801f001c087800f079206f414f81bf02721ed431a8749012a03fc188801b0cc2082415a87a90f9a0074359871b03f612b43338687142617bc3f190e5029a026c050828f105a0c0c1ba88670a02088c32c401d812a13040a5804b0a8604f437282e10b02069a00dc007001e0a7c0878635225a1c043f28028801f001c00d814508b24c1c3c09105001e)) (q (ReplayFast.packedGroup 5 0x1e04063800104da272a004c00700ae00fa003c1510006043c16a89cf001228840008089267a289c10480010792001c1374009801204d408789cf00560184214842b0119002608780090002051a004c003021e0b54044933d144e00cc8c780d9139e051c15a826f0eda016a003c19b05d21ea43d791050eb21a9c2138090800b087c0004003821e0014063800501861acc00180050112002c0248009000e26d411f4005800a0034000800500120044045807680170034002c0050b02002c0878013001200a40a88015011201040ee81b3002e0c7c0c480a303e9005e000801f013e006200ac0050b02043c00a86b3010100560028581002900160098009000a01241654005800a002c009810f0062007c0008015821e031c05440058016004c08780310012005426280010112001404b80c702a21ef403d81d705e614942b78289010a327c00e804d1d523d5c0f88fa4800b004c0048029021e012464c87870f560694125800b006200542d28013000a000404484c504c6043c00480c702a21ef406182f3136a0a2401d80ef0d62033c219824c802b002418d801e8017043c004800b02a2029400b4009821e002403580a7018e078406086b31d1e3b2471f8023008e191c36b87050da2026c7fa804320aa212478a825f00820202004c00302a202a42c0806b014e00242a1817d0f521ebc0589135007e002c00f801501fe2bf40064009815201a40448265018601ec0eb82f30ade009c2928093005e31ec7278e631b6a397c042808305da00940238165011e394c38a90ab0da200241aa80db00cd00be0348265018602a4044807b05e615bc04981d7005e3ad46e186b1033a02540968e9e805f02a4034808904ca030c03d82f30ade01fc01786d32192023c3598f5c811f15843c989b303763cc443c83191f3100be03f8647011e00bc6fc40939eb63ab47338dfd01263ed203dc57503a6001414c807b1d5a399c0aa8ef680d302a403580a71f621ac40348575000a0a647d440698c72349469182630612075c02085251f3e021415f8ed5045a01a47d740a98d66001a053c0210056007a035c26f0001001e0358006801f045400740a5818a003a050c127001d027e0f6800e813b0c8c0074003801e000c398409b815a003a04ccc97000d025e001829081230adc003408d89fe001a045c0030559021e466800e8103207c003407d9036003a03bc3cb000d01ce150800e80db484400340698006180a031c267001d01860a7800680bb05ec003405b8d96001a02acfc9001d014692e8006809f0be4003404d85ee001a024c4a5000d00f613f800e80730a0c007403783fe003a01ac0030bf9) (q (ReplayFast.packedGroup 4 0x19c40038005000229bc01b80868007000c004800d00160004025803300b2040c16380bf00a603f4022802d041a07440088013001e2c62008cf830caa3e5a007c5f914bd003601e80048017000c000800b009601e4081805880171abc09b80018002002c003c00501fe001a005c005001200043388037007a002c555806b00ca0282005c005007a00dc0008671040e01f2004c005004200dc01e809c8003000c00080e70d5d000600180e70006001403a858100a617bc02c80d90066012c00080090016003422c82fb005a01c2006cb61156e082415a801a80170014001803908be003a004c013001201b45b087a727422d6a004ca5f14c6001401c86f080030f24010802b00022aac02e8c24800f00dc01e8054800b001c0a88009135200144d0802b021e269402484cb0f0e1eac4ca818900c5001600083c9000e054400489a9132a01cc15880050fc61e6c4d24009821e000c00381510c722694010800913420004044933d134649f43c09105132a0824113827d0d4a00cc313862b0cde463c06c802124fa1e0c842844d0092001c0a8880d10163454207804f09c6432c01a400982a2001c04c8994800f05440048007007e1e0413689cb000209bc00184c1000e0084004906300be0364005806d13a601bc028933d1399002e0048007007e) (ReplayFast.packedGroup 0 0x8780090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30327 : (runProg 6 (evenMask 217) (s30327,get4 s30327 0) p30327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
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
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h31 h63 h64 h70 h78 h79 h80 h87 h90 h94 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30327 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4028 u8 8),(R (R Z7770 u31 31) u94 94),(R u1 Z4 1)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5016,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5802,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2971 u26 26),(R Z6828 u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u1 Z200 1),Z4544,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z1431 20),(R (R Z5264 u79 79) u120 120),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u45 Z2311 45),(R Z6064 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3165,(R (R Z7006 u70 70) u94 94),Z3165,Z3165⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4781 u8 8) u79 79),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1755,(R (R Z5484 u22 22) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R Z6420 u31 31),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3467,Z7448,Z3467,Z3467⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z4890 u8 8) u120 120),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1956,Z5667,Z1956,Z1956⟩,⟨Z2734,(R Z6620 u31 31),Z2734,Z2734⟩,⟨Z3758,(R Z7643 u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z35,Z4104,(R (R Z7795 u64 64) u94 94),Z35⟩,⟨Z1293,Z5037,Z1293,Z1293⟩,⟨(R u43 Z2213 43),Z5841,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,(R Z6850 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z318,Z4600,Z318,Z318⟩,⟨(R Z1490 u31 31),(R Z5283 u79 79),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u109 Z2328 109),Z6124,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),Z7091,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4816 u8 8) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u43 Z1793 43),(R Z5533 u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2553 113),Z6466,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3553,(R Z7487 u64 64),Z3553,Z3553⟩⟩,⟨⟨(R u20 Z1001 20),(R Z4930 u79 79),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1992 u70 70),Z5709,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2784 u120 120),(R Z6688 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3816,Z7668,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4232 u79 79),(R Z7826 u64 64),(R u65 Z71 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5213 u22 22) u79 79),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2236 107),(R Z5956 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3077 u64 64),Z6874,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u80 Z396 80),Z4684,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R (R Z1619 u79 79) u87 87),(R (R Z5420 u22 22) u87 87),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6312,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3322,(R (R Z7151 u31 31) u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z4845 u8 8) u120 120),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1863,(R Z5556 u87 87),Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z6518,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3615,(R Z7540 u31 31),Z3615,Z3615⟩⟩,⟨⟨Z1078,(R Z4967 u87 87),Z1078,Z1078⟩,⟨Z2044,(R Z5743 u120 120),Z2044,Z2044⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R Z6730 u64 64) u70 70),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩,⟨Z3860,(R Z7689 u31 31),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z141,(R Z4396 u87 87),(R Z7851 u64 64),Z141⟩,⟨Z1403,(R (R (R Z5231 u79 79) u87 87) u120 120),Z1403,Z1403⟩,⟨(R u107 Z2269 107),Z6005,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3103,(R (R Z6974 u31 31) u70 70),Z3103,Z3103⟩⟩,⟨⟨(R Z483 u26 26),(R Z4744 u8 8),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u80 Z1661 80),(R Z5458 u22 22),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u49 Z2500 49),(R Z6368 u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3384,Z7399,Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4863 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1887,(R Z5578 u87 87),Z1887,Z1887⟩,⟨Z2681,Z6562,Z2681,Z2681⟩,⟨Z3680,(R Z7601 u94 94),Z3680,Z3680⟩⟩,⟨⟨Z1149,(R Z4998 u120 120),Z1149,Z1149⟩,⟨Z2076,Z5769,Z2076,Z2076⟩,⟨(R Z2866 u64 64),Z6796,(R Z2866 u64 64),(R Z2866 u64 64)⟩,⟨Z3884,(R Z7745 u31 31),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4044 u8 8),(R Z7777 u94 94),(R u1 Z18 1)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5022,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2175,(R Z5807 u120 120),Z2175,Z2175⟩,⟨(R u90 Z2976 90),Z6834,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u65 Z237 65),Z4566,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1442 90),(R Z5269 u79 79),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2315 109),(R Z6074 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3180 u64 64),(R Z7017 u70 70),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4802 u8 8) u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1770,(R (R Z5495 u22 22) u120 120),Z1770,Z1770⟩,⟨(R u49 Z2525 49),Z6432,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3495,(R (R Z7467 u31 31) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R Z988 u87 87),(R Z4895 u8 8),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1964,Z5677,Z1964,Z1964⟩,⟨(R Z2757 u22 22),Z6630,(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3762,(R (R Z7652 u31 31) u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4116,(R (R Z7802 u31 31) u64 64),(R u1 Z39 1)⟩,⟨(R u90 Z1337 90),(R Z5043 u120 120),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2223 43),(R Z5847 u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3015 43),(R Z6856 u31 31),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z330,Z4616,Z330,Z330⟩,⟨(R Z1513 u94 94),(R Z5290 u79 79),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2334 45),Z6152,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3302,Z7111,Z3302,Z3302⟩⟩,⟨⟨Z605,(R (R Z4820 u8 8) u87 87),Z605,Z605⟩,⟨(R u107 Z1827 107),(R Z5542 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),Z6478,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3572,Z7505,Z3572,Z3572⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4934 u79 79),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1996,(R Z5713 u120 120),Z1996,Z1996⟩,⟨(R u63 Z2795 63),(R Z6706 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩,⟨Z3826,Z7673,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4244 u79 79),Z7833,(R u1 Z91 1)⟩,⟨(R Z1382 u31 31),(R (R Z5217 u22 22) u79 79),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u107 Z2240 107),Z5976,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3089,(R Z6880 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R Z402 u70 70),Z4704,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R Z5424 u22 22) u87 87),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6332,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3328,(R Z7162 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z4850 u8 8),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1875,(R Z5561 u87 87),Z1875,Z1875⟩,⟨(R u20 Z2646 20),(R Z6536 u94 94),(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨Z3620,(R Z7556 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R Z1091 u87 87),(R Z4971 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2049,Z5750,Z2049,Z2049⟩,⟨Z2844,Z6744,Z2844,Z2844⟩,⟨Z3866,(R Z7708 u31 31),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z174,(R Z4412 u87 87),Z174,Z174⟩,⟨Z1409,(R Z5249 u79 79),Z1409,Z1409⟩,⟨(R u107 Z2273 107),Z6014,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3111 45),(R Z6978 u70 70),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4748 u8 8),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u80 Z1671 80),(R Z5465 u22 22),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2508 113),Z6384,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3417,Z7406,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4868 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1892 45),Z5653,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),(R Z6574 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3688,(R Z7609 u31 31),Z3688,Z3688⟩⟩,⟨⟨Z1155,Z5003,Z1155,Z1155⟩,⟨Z2082,(R Z5775 u120 120),Z2082,Z2082⟩,⟨(R u113 Z2921 113),(R Z6805 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R Z3976 u8 8),Z7749,(R Z3976 u8 8),(R Z3976 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4077,(R Z7782 u94 94),(R u65 Z24 65)⟩,⟨(R Z1276 u26 26),Z5026,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2179,Z5814,Z2179,Z2179⟩,⟨Z2983,Z6842,Z2983,Z2983⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4573 u120 120),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u90 Z1451 90),(R (R Z5273 u79 79) u120 120),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2320 109),(R Z6086 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3186,(R (R Z7030 u64 64) u70 70),Z3186,Z3186⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4806 u8 8) u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1775,(R (R Z5504 u22 22) u120 120),Z1775,Z1775⟩,⟨(R u49 Z2529 49),Z6442,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3517,Z7475,Z3517,Z3517⟩⟩,⟨⟨(R u20 Z993 20),(R Z4901 u8 8),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1970,Z5693,Z1970,Z1970⟩,⟨Z2770,(R Z6650 u64 64),Z2770,Z2770⟩,⟨Z3769,(R (R Z7659 u64 64) u94 94),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4206 u79 79),(R (R Z7807 u31 31) u64 64),(R u1 Z43 1)⟩,⟨(R u90 Z1347 90),Z5048,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2227 107),(R Z5857 u120 120),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3033 107),Z6863,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4640,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨(R Z1517 u94 94),(R (R Z5299 u79 79) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2357 109),(R Z6204 u31 31),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3313 u127 127),Z7115,(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4824 u8 8) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1837,(R Z5546 u87 87),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z6490 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3589,Z7509,Z3589,Z3589⟩⟩,⟨⟨(R u20 Z1009 20),(R Z4955 u22 22),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z2018 u47 47),Z5720,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u63 Z2804 63),(R Z6716 u70 70),(R u63 Z2804 63),(R u63 Z2804 63)⟩,⟨Z3842,(R Z7677 u64 64),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4332 u22 22),(R Z7839 u64 64),(R u65 Z117 65)⟩,⟨Z1388,(R (R Z5223 u79 79) u87 87),Z1388,Z1388⟩,⟨(R u43 Z2245 43),Z5986,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3094,(R Z6894 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4734 u8 8) u79 79),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R Z5429 u22 22) u87 87),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6350,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3353,Z7190,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4854 u8 8),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1879,(R Z5567 u87 87),Z1879,Z1879⟩,⟨Z2662,Z6546,Z2662,Z2662⟩,⟨Z3639,Z7561,Z3639,Z3639⟩⟩,⟨⟨Z1125,(R (R Z4975 u87 87) u120 120),Z1125,Z1125⟩,⟨Z2054,Z5756,Z2054,Z2054⟩,⟨Z2852,Z6781,Z2852,Z2852⟩,⟨Z3875,(R Z7729 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z185,Z4502,Z185,Z185⟩,⟨Z1413,(R (R Z5254 u79 79) u120 120),Z1413,Z1413⟩,⟨(R u107 Z2278 107),(R Z6028 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z6994 u70 70),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4772 u8 8) u79 79),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5470 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6400 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,Z7424,Z3434,Z3434⟩⟩,⟨⟨Z883,(R Z4873 u8 8),Z883,Z883⟩,⟨(R u109 Z1924 109),Z5658,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2712 113),(R Z6586 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3710,(R Z7617 u64 64),Z3710,Z3710⟩⟩,⟨⟨Z1164,Z5007,Z1164,Z1164⟩,⟨Z2093,Z5780,Z2093,Z2093⟩,⟨Z2947,Z6813,Z2947,Z2947⟩,⟨(R (R Z3996 u8 8) u87 87),Z7754,(R (R Z3996 u8 8) u87 87),(R (R Z3996 u8 8) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4088,(R (R Z7790 u64 64) u94 94),(R u65 Z29 65)⟩,⟨(R u90 Z1283 90),(R Z5032 u120 120),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2204,(R Z5828 u120 120),Z2204,Z2204⟩,⟨(R u90 Z2988 90),Z6846,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z4577,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1466,(R Z5279 u79 79),Z1466,Z1466⟩,⟨(R u109 Z2324 109),Z6112,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3207 u94 94),Z7070,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z579,(R (R Z4810 u8 8) u22 22),Z579,Z579⟩,⟨Z1781,(R Z5527 u87 87),Z1781,Z1781⟩,⟨(R u113 Z2549 113),Z6456,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3524,Z7480,Z3524,Z3524⟩⟩,⟨⟨(R u20 Z997 20),(R Z4926 u79 79),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1983,Z5700,Z1983,Z1983⟩,⟨Z2780,Z6674,Z2780,Z2780⟩,⟨Z3795,(R Z7664 u31 31),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4216 u79 79),(R (R Z7817 u31 31) u64 64),(R u65 Z64 65)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5054,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2232 107),(R Z5864 u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3052,Z6870,Z3052,Z3052⟩⟩,⟨⟨Z386,Z4664,Z386,Z386⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5305 u79 79),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2361 109),Z6300,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3317,(R Z7141 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4841 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1856,(R Z5551 u87 87),Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z6504 u31 31),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3602,(R Z7530 u64 64),Z3602,Z3602⟩⟩,⟨⟨(R Z1065 u22 22),(R Z4960 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2025,Z5733,Z2025,Z2025⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z6724 u70 70),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩,⟨Z3848,Z7682,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4379 u87 87),(R Z7845 u64 64),(R u65 Z127 65)⟩,⟨Z1395,(R (R Z5227 u79 79) u87 87),Z1395,Z1395⟩,⟨(R u43 Z2249 43),(R Z5994 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3099,(R Z6942 u70 70),Z3099,Z3099⟩⟩,⟨⟨Z459,(R Z4740 u8 8),Z459,Z459⟩,⟨(R u80 Z1657 80),(R Z5448 u22 22),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2491 49),Z6358,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3376,(R Z7261 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4859 u8 8),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1883,(R (R Z5573 u87 87) u120 120),Z1883,Z1883⟩,⟨(R (R Z2677 u84 84) u120 120),Z6554,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3658,Z7572,Z3658,Z3658⟩⟩,⟨⟨(R Z1143 u94 94),Z4992,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2061,Z5763,Z2061,Z2061⟩,⟨(R Z2861 u64 64),Z6789,(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3880,(R (R Z7740 u64 64) u94 94),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4528,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u20 Z1421 20),(R Z5259 u79 79),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2301 45),(R Z6054 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3150 109),(R (R Z7000 u64 64) u70 70),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4776 u8 8) u79 79),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1748,(R Z5478 u22 22),Z1748,Z1748⟩,⟨(R u113 Z2516 113),Z6410,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3462,Z7431,Z3462,Z3462⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4879 u8 8) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1939,Z5663,Z1939,Z1939⟩,⟨(R u113 Z2719 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3733,(R Z7631 u64 64),Z3733,Z3733⟩⟩,⟨⟨(R u20 Z1206 20),Z5012,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2102,Z5786,Z2102,Z2102⟩,⟨Z2960,Z6822,Z2960,Z2960⟩,⟨(R Z4016 u8 8),(R Z7765 u64 64),(R Z4016 u8 8),(R Z4016 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4032 u8 8),(R (R Z7772 u31 31) u94 94),(R u1 Z10 1)⟩,⟨Z1241,(R Z5017 u120 120),Z1241,Z1241⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5803 u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2972 u26 26),Z6829,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u1 Z206 1),Z4554,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1432,(R Z5265 u79 79),Z1432,Z1432⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z6066 u70 70) u94 94),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3176,(R (R (R Z7008 u64 64) u70 70) u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4782 u8 8) u79 79),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1756,(R Z5488 u22 22),Z1756,Z1756⟩,⟨Z2522,Z6422,Z2522,Z2522⟩,⟨Z3488,(R Z7452 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z4891 u8 8),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1959,(R Z5668 u120 120),Z1959,Z1959⟩,⟨Z2748,(R Z6624 u31 31),Z2748,Z2748⟩,⟨Z3759,(R Z7644 u31 31),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4106 u120 120),(R (R Z7796 u64 64) u94 94),(R u1 Z36 1)⟩,⟨Z1306,(R Z5038 u120 120),Z1306,Z1306⟩,⟨(R u43 Z2214 43),(R Z5843 u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z6851 u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z320,Z4604,Z320,Z320⟩,⟨Z1503,(R Z5286 u79 79),Z1503,Z1503⟩,⟨(R u45 Z2330 45),Z6132,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64),Z7092,(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4817 u8 8) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u107 Z1815 107),(R Z5536 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),Z6470,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3557,(R Z7500 u64 64),Z3557,Z3557⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4931 u79 79),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1993 u70 70),Z5710,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2786 u120 120),Z6694,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3817,Z7669,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4236 u79 79),(R Z7829 u64 64),(R Z87 u70 70)⟩,⟨Z1360,(R (R Z5214 u22 22) u79 79),Z1360,Z1360⟩,⟨(R u107 Z2237 107),Z5960,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3078 u64 64),Z6875,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u80 Z397 80),Z4688,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R Z1621 u79 79) u127 127),(R (R Z5421 u22 22) u87 87),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6316 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3324,Z7152,Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4846 u8 8),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1866,(R Z5557 u87 87),Z1866,Z1866⟩,⟨Z2628,Z6524,Z2628,Z2628⟩,⟨Z3616,(R Z7543 u31 31),Z3616,Z3616⟩⟩,⟨⟨Z1088,(R Z4968 u87 87),Z1088,Z1088⟩,⟨Z2046,Z5745,Z2046,Z2046⟩,⟨(R (R Z2839 u87 87) u127 127),Z6736,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩,⟨Z3861,(R Z7701 u94 94),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z156,(R Z4400 u87 87),Z156,Z156⟩,⟨Z1404,(R (R Z5232 u79 79) u87 87),Z1404,Z1404⟩,⟨(R u107 Z2270 107),Z6006,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3104,(R Z6975 u70 70),Z3104,Z3104⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4745 u8 8),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u80 Z1668 80),(R (R Z5460 u22 22) u120 120),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2505 49),(R Z6372 u31 31),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3390,Z7401,Z3390,Z3390⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4864 u8 8) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1888,(R Z5579 u87 87),Z1888,Z1888⟩,⟨(R u49 Z2682 49),(R Z6566 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3683,(R (R Z7604 u64 64) u94 94),Z3683,Z3683⟩⟩,⟨⟨Z1151,Z4999,Z1151,Z1151⟩,⟨Z2077,(R Z5770 u120 120),Z2077,Z2077⟩,⟨Z2893,Z6800,Z2893,Z2893⟩,⟨Z3885,(R Z7746 u31 31),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4053 u79 79),(R Z7778 u94 94),(R u65 Z19 65)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z5023,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z2176,Z5809,Z2176,Z2176⟩,⟨Z2978,(R Z6839 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z239 65),Z4568,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1443 90),(R Z5270 u79 79),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2316 109),(R Z6078 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3181 u64 64),(R (R Z7021 u64 64) u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4803 u8 8) u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1771,(R Z5496 u22 22),Z1771,Z1771⟩,⟨(R u49 Z2526 49),Z6434,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3496,Z7468,Z3496,Z3496⟩⟩,⟨⟨(R u20 Z990 20),(R Z4896 u8 8),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1966,Z5678,Z1966,Z1966⟩,⟨(R Z2759 u22 22),Z6634,(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3763,(R Z7654 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4194 u22 22) u79 79),(R Z7803 u31 31),(R u1 Z40 1)⟩,⟨(R u90 Z1341 90),Z5044,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2224 43),(R Z5853 u120 120),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z6857 u31 31),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z333,Z4624,Z333,Z333⟩,⟨(R Z1514 u94 94),(R Z5293 u79 79),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2335 45),Z6160,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3303,Z7112,Z3303,Z3303⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4821 u8 8) u87 87),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u107 Z1828 107),(R Z5543 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),Z6480,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3575,Z7506,Z3575,Z3575⟩⟩,⟨⟨(R u20 Z1006 20),(R Z4935 u79 79),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z2006,Z5714,Z2006,Z2006⟩,⟨(R u63 Z2796 63),(R Z6708 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩,⟨Z3829,Z7674,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4246 u79 79),Z7834,(R u1 Z100 1)⟩,⟨(R Z1383 u31 31),(R (R (R Z5218 u22 22) u79 79) u120 120),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2241 107),Z5978,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3091,(R Z6882 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z406,(R Z4712 u120 120),Z406,Z406⟩,⟨Z1625,(R (R Z5425 u22 22) u87 87),Z1625,Z1625⟩,⟨(R (R Z2457 u16 16) u47 47),Z6336,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3331,Z7167,Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z4851 u8 8),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1876,(R (R Z5562 u87 87) u120 120),Z1876,Z1876⟩,⟨(R u20 Z2647 20),(R Z6538 u31 31),(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3632,Z7557,Z3632,Z3632⟩⟩,⟨⟨Z1093,(R Z4972 u87 87),Z1093,Z1093⟩,⟨Z2050,Z5753,Z2050,Z2050⟩,⟨Z2846,Z6745,Z2846,Z2846⟩,⟨Z3868,(R (R Z7711 u31 31) u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z176,Z4473,Z176,Z176⟩,⟨Z1410,(R Z5250 u79 79),Z1410,Z1410⟩,⟨(R u107 Z2274 107),Z6016,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u45 Z3115 45),(R Z6979 u70 70),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4749 u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1673 u94 94),(R Z5467 u22 22),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2509 113),Z6386,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3418,Z7407,Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4869 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1898 45),Z5654,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2699 49),(R Z6578 u94 94),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3691,(R (R Z7611 u31 31) u64 64),Z3691,Z3691⟩⟩,⟨⟨Z1158,Z5004,Z1158,Z1158⟩,⟨Z2086,Z5776,Z2086,Z2086⟩,⟨(R u113 Z2930 113),Z6808,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨(R (R Z3982 u8 8) u79 79),Z7750,(R (R Z3982 u8 8) u79 79),(R (R Z3982 u8 8) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4079,(R Z7783 u94 94),(R u65 Z25 65)⟩,⟨(R Z1278 u26 26),Z5027,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2201,Z5823,Z2201,Z2201⟩,⟨Z2984,Z6843,Z2984,Z2984⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z4574 u120 120),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u90 Z1452 90),(R Z5274 u79 79),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2321 109),(R Z6094 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3195,(R Z7031 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4807 u8 8) u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1778,(R Z5522 u87 87),Z1778,Z1778⟩,⟨(R u49 Z2530 49),Z6450,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3519,Z7476,Z3519,Z3519⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4922 u22 22) u79 79),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1972,(R Z5694 u120 120),Z1972,Z1972⟩,⟨Z2777,Z6656,Z2777,Z2777⟩,⟨Z3771,(R Z7660 u31 31),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4208 u79 79),(R (R Z7811 u31 31) u64 64),(R u1 Z44 1)⟩,⟨(R u90 Z1348 90),Z5049,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2228 107),(R Z5858 u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3035 107),Z6867,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4652,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1523,(R Z5301 u79 79),Z1523,Z1523⟩,⟨(R u109 Z2358 109),(R Z6232 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3314 u120 120) u127 127),Z7116,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4838 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1849,(R (R Z5547 u87 87) u120 120),Z1849,Z1849⟩,⟨(R u113 Z2602 113),(R Z6492 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3591,Z7510,Z3591,Z3591⟩⟩,⟨⟨Z1042,(R Z4956 u22 22),Z1042,Z1042⟩,⟨(R Z2020 u47 47),(R Z5721 u120 120),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u63 Z2805 63),(R Z6717 u70 70),(R u63 Z2805 63),(R u63 Z2805 63)⟩,⟨Z3843,Z7678,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4338 u22 22),(R Z7841 u64 64),(R u65 Z118 65)⟩,⟨Z1391,(R (R Z5224 u79 79) u87 87),Z1391,Z1391⟩,⟨(R u43 Z2246 43),Z5988,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3095,(R Z6905 u70 70),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4736 u8 8) u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R Z5443 u22 22),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u80 Z2480 80),Z6352,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3372,(R Z7230 u31 31),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z4855 u8 8) u120 120),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1880,(R Z5569 u87 87),Z1880,Z1880⟩,⟨Z2668,Z6548,Z2668,Z2668⟩,⟨Z3641,(R Z7563 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z1128,(R Z4976 u87 87),Z1128,Z1128⟩,⟨Z2055,(R Z5757 u120 120),Z2055,Z2055⟩,⟨Z2853,Z6783,Z2853,Z2853⟩,⟨Z3876,(R Z7732 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4514,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1418 20),(R Z5255 u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2294,(R Z6046 u70 70),Z2294,Z2294⟩,⟨(R u109 Z3137 109),(R Z6995 u70 70),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4773 u8 8) u79 79),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5471 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),Z6402,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3437,Z7427,Z3437,Z3437⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4874 u8 8),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u109 Z1925 109),(R Z5659 u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),(R Z6588 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3713,Z7618,Z3713,Z3713⟩⟩,⟨⟨Z1167,(R Z5008 u120 120),Z1167,Z1167⟩,⟨(R Z2096 u120 120),Z5781,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2949,(R Z6817 u64 64),Z2949,Z2949⟩,⟨(R Z4008 u8 8),Z7755,(R Z4008 u8 8),(R Z4008 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4096,(R Z7791 u94 94),(R u65 Z30 65)⟩,⟨(R u90 Z1284 90),Z5033,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2205,Z5830,Z2205,Z2205⟩,⟨Z2989,(R Z6847 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z300,Z4579,Z300,Z300⟩,⟨Z1471,(R Z5280 u79 79),Z1471,Z1471⟩,⟨(R u109 Z2325 109),Z6116,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3208 u94 94),Z7078,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4811 u8 8) u22 22),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1782,(R (R Z5528 u87 87) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2550 113),(R Z6458 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3525,(R Z7482 u64 64),Z3525,Z3525⟩⟩,⟨⟨(R u20 Z998 20),(R Z4927 u79 79),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1986,(R Z5703 u120 120),Z1986,Z1986⟩,⟨(R Z2781 u120 120),Z6676,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3810,(R Z7665 u31 31),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4220 u79 79),Z7818,(R u65 Z65 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (R Z5208 u22 22) u79 79) u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2233 107),Z5866,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3067,Z6871,Z3067,Z3067⟩⟩,⟨⟨(R u80 Z387 80),Z4668,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z5307 u79 79) u120 120),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6302,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3318,(R Z7142 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4842 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1858,(R Z5552 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2612 113),Z6506,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3603,(R (R Z7531 u31 31) u94 94),Z3603,Z3603⟩⟩,⟨⟨(R Z1067 u22 22),(R Z4961 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2032,(R Z5734 u120 120),Z2032,Z2032⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z6725 u70 70),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩,⟨Z3854,(R Z7684 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4380 u87 87),(R Z7847 u64 64),(R u65 Z128 65)⟩,⟨Z1397,(R (R Z5228 u79 79) u87 87),Z1397,Z1397⟩,⟨(R u43 Z2250 43),(R Z5996 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3100,(R Z6947 u70 70),Z3100,Z3100⟩⟩,⟨⟨Z463,(R Z4741 u8 8),Z463,Z463⟩,⟨Z1658,(R (R Z5450 u22 22) u120 120),Z1658,Z1658⟩,⟨(R u49 Z2492 49),Z6362,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3378,(R (R Z7264 u64 64) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4860 u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1884,(R Z5574 u87 87),Z1884,Z1884⟩,⟨(R Z2678 u84 84),Z6556,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3660,Z7573,Z3660,Z3660⟩⟩,⟨⟨(R (R Z1145 u70 70) u94 94),Z4994,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2063,(R Z5764 u120 120),Z2063,Z2063⟩,⟨(R Z2862 u64 64),Z6790,(R Z2862 u64 64),(R Z2862 u64 64)⟩,⟨Z3881,(R Z7741 u31 31),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z193 u84 84),Z4536,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u20 Z1422 20),(R Z5260 u79 79),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2308 45),(R Z6056 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3151 109),(R (R (R Z7001 u31 31) u70 70) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4778 u8 8) u79 79),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1749,(R Z5481 u22 22),Z1749,Z1749⟩,⟨(R u113 Z2517 113),Z6412,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3463,Z7432,Z3463,Z3463⟩⟩,⟨⟨(R u20 Z941 20),(R Z4880 u8 8),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1943,Z5664,Z1943,Z1943⟩,⟨(R u113 Z2720 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3735,Z7637,Z3735,Z3735⟩⟩,⟨⟨(R u20 Z1208 20),Z5013,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5792 u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2963,Z6823,Z2963,Z2963⟩,⟨(R Z4020 u8 8),(R Z7767 u64 64),(R Z4020 u8 8),(R Z4020 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4036 u8 8) u120 120),(R (R (R Z7775 u31 31) u64 64) u94 94),(R u1 Z12 1)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z5018,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2155,Z5804,Z2155,Z2155⟩,⟨Z2973,Z6832,Z2973,Z2973⟩⟩,⟨⟨(R u65 Z232 65),Z4556,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1433 20),(R Z5266 u79 79),(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨(R u109 Z2313 109),(R (R Z6070 u31 31) u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3177,(R (R (R Z7015 u31 31) u64 64) u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4799 u8 8) u22 22) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1768,(R (R Z5490 u22 22) u120 120),Z1768,Z1768⟩,⟨(R u49 Z2523 49),Z6426,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3491,(R Z7457 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4892 u8 8),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1962,Z5669,Z1962,Z1962⟩,⟨Z2751,(R (R Z6626 u31 31) u64 64),Z2751,Z2751⟩,⟨Z3760,Z7647,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4108 u120 120),(R Z7797 u31 31),(R u1 Z37 1)⟩,⟨(R u90 Z1335 90),Z5040,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2218 43),Z5844,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3009 43),(R Z6852 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4608 u120 120),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1507,(R Z5287 u79 79),Z1507,Z1507⟩,⟨(R u45 Z2331 45),(R Z6136 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64),Z7095,(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨Z593,(R (R Z4818 u8 8) u87 87),Z593,Z593⟩,⟨(R u107 Z1818 107),(R Z5537 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),Z6472,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3559,Z7502,Z3559,Z3559⟩⟩,⟨⟨(R u20 Z1003 20),(R Z4932 u79 79),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1994 u70 70),Z5711,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2787,(R Z6698 u64 64),Z2787,Z2787⟩,⟨Z3823,Z7670,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4238 u79 79) u120 120),(R Z7831 u64 64),Z88⟩,⟨Z1362,(R (R Z5215 u22 22) u79 79),Z1362,Z1362⟩,⟨(R u107 Z2238 107),Z5972,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3083,(R Z6877 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z398,(R Z4696 u120 120),Z398,Z398⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R Z5422 u22 22) u87 87),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6320 u31 31),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3325,(R Z7157 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4847 u8 8),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1869,(R Z5559 u87 87),Z1869,Z1869⟩,⟨(R u20 Z2638 20),(R Z6532 u64 64),(R u20 Z2638 20),(R u20 Z2638 20)⟩,⟨Z3618,(R (R Z7545 u31 31) u64 64),Z3618,Z3618⟩⟩,⟨⟨(R Z1089 u87 87),(R Z4969 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2047,(R Z5747 u120 120),Z2047,Z2047⟩,⟨Z2841,Z6738,Z2841,Z2841⟩,⟨Z3863,(R (R Z7704 u64 64) u94 94),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4404 u87 87),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1407,(R Z5247 u79 79),Z1407,Z1407⟩,⟨(R u107 Z2271 107),Z6008,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3105,(R Z6976 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4746 u8 8),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1669,(R Z5461 u22 22),Z1669,Z1669⟩,⟨(R u113 Z2506 113),Z6374,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3412,Z7404,Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4865 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1889,(R (R Z5581 u87 87) u120 120),Z1889,Z1889⟩,⟨(R u49 Z2687 49),(R Z6568 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3684,(R Z7606 u31 31),Z3684,Z3684⟩⟩,⟨⟨Z1152,Z5000,Z1152,Z1152⟩,⟨Z2079,Z5772,Z2079,Z2079⟩,⟨(R u49 Z2895 49),Z6801,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3886,(R (R Z7747 u31 31) u64 64),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4055 u79 79),(R Z7779 u94 94),(R u65 Z20 65)⟩,⟨Z1254,Z5024,Z1254,Z1254⟩,⟨Z2177,(R Z5811 u120 120),Z2177,Z2177⟩,⟨(R u90 Z2979 90),(R Z6840 u31 31),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z244 u70 70),Z4570,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1446,(R Z5271 u79 79),Z1446,Z1446⟩,⟨(R u109 Z2317 109),(R Z6082 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3182 u64 64),(R Z7022 u70 70),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4804 u8 8) u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1772,(R (R Z5499 u22 22) u120 120),Z1772,Z1772⟩,⟨(R u49 Z2527 49),Z6438,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3500,Z7471,Z3500,Z3500⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4898 u8 8) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1967,Z5684,Z1967,Z1967⟩,⟨(R Z2760 u22 22),Z6638,(R Z2760 u22 22),(R Z2760 u22 22)⟩,⟨Z3764,(R Z7656 u94 94),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4196 u22 22) u79 79),(R Z7804 u31 31),(R u1 Z41 1)⟩,⟨(R u90 Z1342 90),Z5045,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R (R u43 Z2225 43) u47 47),Z5854,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z6858 u31 31),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4632,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R Z1515 u94 94),(R Z5296 u79 79),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2337 45),(R Z6168 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3311 u120 120) u127 127),Z7113,(R (R Z3311 u120 120) u127 127),(R (R Z3311 u120 120) u127 127)⟩⟩,⟨⟨Z615,(R (R (R Z4822 u8 8) u87 87) u120 120),Z615,Z615⟩,⟨(R u107 Z1830 107),(R Z5544 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2575,Z6484,Z2575,Z2575⟩,⟨Z3578,Z7507,Z3578,Z3578⟩⟩,⟨⟨(R u20 Z1007 20),(R (R Z4952 u22 22) u87 87),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z2009,Z5715,Z2009,Z2009⟩,⟨Z2797,(R Z6710 u64 64),Z2797,Z2797⟩,⟨Z3830,Z7675,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4248 u79 79),(R Z7836 u64 64),(R u65 Z115 65)⟩,⟨Z1384,(R (R Z5219 u22 22) u79 79),Z1384,Z1384⟩,⟨(R u43 Z2243 43),Z5980,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3092,(R Z6883 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z414 1),(R Z4716 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1636,(R (R Z5426 u22 22) u87 87),Z1636,Z1636⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6340,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3337,(R Z7169 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R Z4852 u8 8),(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨Z1877,(R Z5564 u87 87),Z1877,Z1877⟩,⟨(R u20 Z2648 20),(R Z6540 u31 31),(R u20 Z2648 20),(R u20 Z2648 20)⟩,⟨Z3635,Z7558,Z3635,Z3635⟩⟩,⟨⟨(R Z1094 u87 87),(R Z4973 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2051,Z5754,Z2051,Z2051⟩,⟨Z2847,Z6758,Z2847,Z2847⟩,⟨Z3873,(R Z7722 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z180,Z4475,Z180,Z180⟩,⟨Z1411,(R Z5252 u79 79),Z1411,Z1411⟩,⟨(R u107 Z2276 107),Z6020,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R Z6981 u64 64) u70 70),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R (R Z4769 u8 8) u22 22) u79 79),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5468 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),Z6392,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3432,Z7408,Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4871 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1899 45),Z5655,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2700 49),(R Z6582 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3707,Z7612,Z3707,Z3707⟩⟩,⟨⟨Z1160,Z5005,Z1160,Z1160⟩,⟨Z2088,Z5777,Z2088,Z2088⟩,⟨Z2942,Z6811,Z2942,Z2942⟩,⟨(R (R Z3984 u8 8) u79 79),Z7751,(R (R Z3984 u8 8) u79 79),(R (R Z3984 u8 8) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4080,(R (R Z7786 u64 64) u94 94),(R u65 Z27 65)⟩,⟨(R Z1279 u26 26),Z5030,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2202,(R Z5824 u120 120),Z2202,Z2202⟩,⟨(R u90 Z2985 90),Z6844,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),(R Z4575 u120 120),(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1455 90),(R Z5275 u79 79),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2322 109),(R (R Z6098 u64 64) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3198,(R (R Z7033 u64 64) u70 70),Z3198,Z3198⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4808 u8 8) u22 22),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1779,(R Z5525 u87 87),Z1779,Z1779⟩,⟨(R u49 Z2531 49),Z6452,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3521,(R Z7478 u64 64),Z3521,Z3521⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4923 u79 79) u87 87),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1975,Z5695,Z1975,Z1975⟩,⟨Z2778,Z6658,Z2778,Z2778⟩,⟨Z3773,(R Z7661 u31 31),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4212 u79 79),(R (R Z7814 u31 31) u64 64),(R u1 Z45 1)⟩,⟨(R u90 Z1349 90),(R Z5051 u120 120),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2229 107),Z5860,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),(R Z6868 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 Z384 80),Z4656,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z5303 u79 79) u120 120),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6296,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7117 u64 64),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4839 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1850,(R Z5548 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6494,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3598,(R Z7511 u64 64),Z3598,Z3598⟩⟩,⟨⟨(R Z1063 u22 22),(R Z4957 u22 22),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R Z2021 u47 47),Z5722,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u63 Z2807 63),(R Z6719 u70 70),(R u63 Z2807 63),(R u63 Z2807 63)⟩,⟨Z3845,Z7679,Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4344 u22 22),(R Z7842 u64 64),(R u65 Z125 65)⟩,⟨Z1393,(R (R Z5225 u79 79) u87 87),Z1393,Z1393⟩,⟨(R u43 Z2247 43),Z5990,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3096,(R Z6910 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4737 u8 8) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z5444 u22 22),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u80 Z2481 80),Z6354,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3373,Z7232,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4856 u8 8),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1881,(R Z5570 u87 87),Z1881,Z1881⟩,⟨(R Z2675 u120 120),Z6550,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3654,(R Z7565 u64 64),Z3654,Z3654⟩⟩,⟨⟨Z1134,(R Z4977 u87 87),Z1134,Z1134⟩,⟨Z2057,Z5759,Z2057,Z2057⟩,⟨Z2856,Z6787,Z2856,Z2856⟩,⟨Z3878,(R (R Z7733 u31 31) u94 94),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4516,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1419,(R Z5256 u79 79),Z1419,Z1419⟩,⟨(R u45 Z2299 45),(R Z6050 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3139 109),(R Z6997 u70 70),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4774 u8 8) u79 79),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1731,(R Z5475 u22 22),Z1731,Z1731⟩,⟨(R u113 Z2514 113),Z6404,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3439,Z7428,Z3439,Z3439⟩⟩,⟨⟨(R u90 Z926 90),(R Z4877 u8 8),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u109 Z1930 109),Z5660,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),(R Z6594 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3715,(R Z7622 u64 64),Z3715,Z3715⟩⟩,⟨⟨(R Z1172 u31 31),Z5009,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R Z2099 u120 120),(R Z5783 u120 120),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2952,Z6819,Z2952,Z2952⟩,⟨(R Z4010 u8 8),(R Z7758 u64 64),(R Z4010 u8 8),(R Z4010 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4098,(R Z7792 u94 94),(R u65 Z32 65)⟩,⟨(R u90 Z1286 90),Z5034,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2206,(R Z5832 u120 120),Z2206,Z2206⟩,⟨(R u90 Z2991 90),(R (R Z6848 u31 31) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z315,Z4580,Z315,Z315⟩,⟨Z1474,(R (R Z5281 u79 79) u120 120),Z1474,Z1474⟩,⟨(R u109 Z2326 109),Z6118,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3209 u94 94),Z7079,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4814 u8 8) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1784,(R Z5530 u87 87),Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R Z6460 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3543,Z7483,Z3543,Z3543⟩⟩,⟨⟨(R u20 Z999 20),(R Z4928 u79 79),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1990,Z5705,Z1990,Z1990⟩,⟨(R Z2782 u120 120),Z6680,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3813,(R (R Z7666 u31 31) u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4224 u79 79),(R Z7822 u64 64),(R u65 Z69 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5211 u22 22) u79 79),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2234 107),(R Z5869 u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3073 u64 64),Z6872,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 Z388 80),Z4676,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5308 u79 79) u120 120),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2363 109),Z6304,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,(R (R Z7144 u64 64) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u109 Z663 109),(R Z4843 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1859,(R Z5554 u87 87),Z1859,Z1859⟩,⟨(R u113 Z2614 113),Z6514,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3613,(R Z7535 u94 94),Z3613,Z3613⟩⟩,⟨⟨Z1076,(R Z4963 u22 22),Z1076,Z1076⟩,⟨Z2038,(R Z5739 u120 120),Z2038,Z2038⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6726 u70 70),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,⟨Z3858,Z7685,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4388 u87 87),(R Z7848 u64 64),(R u65 Z130 65)⟩,⟨Z1398,(R (R Z5229 u79 79) u87 87),Z1398,Z1398⟩,⟨(R u43 Z2251 43),(R Z6000 u31 31),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3101,(R (R Z6958 u64 64) u70 70),Z3101,Z3101⟩⟩,⟨⟨Z474,(R Z4742 u8 8),Z474,Z474⟩,⟨(R u80 Z1659 80),(R Z5452 u22 22),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2494 49),Z6364,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3380,(R (R Z7271 u31 31) u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u80 Z821 80),(R Z4861 u8 8),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1885,(R Z5575 u87 87),Z1885,Z1885⟩,⟨(R (R Z2679 u84 84) u120 120),Z6558,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3671,(R Z7577 u64 64),Z3671,Z3671⟩⟩,⟨⟨(R (R Z1146 u70 70) u94 94),Z4996,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2066,Z5766,Z2066,Z2066⟩,⟨(R Z2864 u64 64),(R Z6792 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,⟨Z3882,(R Z7742 u31 31),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z194,(R Z4537 u120 120),Z194,Z194⟩,⟨Z1423,(R Z5262 u79 79),Z1423,Z1423⟩,⟨(R u45 Z2309 45),(R Z6058 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3153 u127 127),(R (R Z7003 u70 70) u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z512,(R (R Z4779 u8 8) u79 79),Z512,Z512⟩,⟨Z1753,(R Z5482 u22 22),Z1753,Z1753⟩,⟨(R u113 Z2518 113),(R Z6414 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3464,(R Z7433 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z962,(R Z4881 u8 8),Z962,Z962⟩,⟨Z1950,Z5665,Z1950,Z1950⟩,⟨(R u113 Z2726 113),(R Z6604 u31 31),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3737,Z7640,Z3737,Z3737⟩⟩,⟨⟨Z1210,Z5014,Z1210,Z1210⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5794,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2968 u26 26),Z6824,(R Z2968 u26 26),(R Z2968 u26 26)⟩,⟨(R Z4024 u8 8),(R Z7768 u64 64),(R Z4024 u8 8),(R Z4024 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4040 u8 8),(R Z7776 u94 94),(R u1 Z16 1)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),Z5019,(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2172,Z5805,Z2172,Z2172⟩,⟨Z2975,Z6833,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z233 65),Z4564,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1440 90),(R Z5268 u79 79),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2314 109),(R (R Z6072 u31 31) u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3179 u64 64),(R Z7016 u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4801 u8 8) u22 22),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1769,(R Z5494 u22 22),Z1769,Z1769⟩,⟨(R u49 Z2524 49),Z6430,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,(R (R Z7460 u64 64) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4894 u8 8) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1963,Z5670,Z1963,Z1963⟩,⟨(R Z2756 u22 22),(R (R Z6628 u31 31) u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3761,(R Z7651 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4112,(R Z7798 u31 31),(R u1 Z38 1)⟩,⟨(R u90 Z1336 90),Z5042,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2222 43),Z5845,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R Z6855 u64 64) u94 94),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R Z323 u8 8),Z4612,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1509,(R Z5289 u79 79),Z1509,Z1509⟩,⟨(R u45 Z2332 45),(R Z6140 u31 31),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64),Z7104,(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4819 u8 8) u87 87),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u107 Z1819 107),(R Z5539 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),Z6476,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3560,(R Z7503 u94 94),Z3560,Z3560⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4933 u79 79) u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1995 u70 70),Z5712,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u63 Z2789 63),(R Z6700 u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩,⟨Z3825,(R Z7672 u64 64),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4240 u79 79) u120 120),(R Z7832 u64 64),(R u1 Z89 1)⟩,⟨(R Z1381 u31 31),(R (R Z5216 u22 22) u79 79),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u107 Z2239 107),Z5974,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3087,Z6878,Z3087,Z3087⟩⟩,⟨⟨(R u80 Z399 80),Z4700,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R Z5423 u22 22) u87 87),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨Z2435,Z6326,Z2435,Z2435⟩,⟨Z3326,Z7158,Z3326,Z3326⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4849 u8 8),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1873,(R Z5560 u87 87),Z1873,Z1873⟩,⟨Z2645,(R Z6534 u94 94),Z2645,Z2645⟩,⟨Z3619,Z7552,Z3619,Z3619⟩⟩,⟨⟨(R Z1090 u87 87),(R Z4970 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2048,(R Z5748 u120 120),Z2048,Z2048⟩,⟨Z2843,Z6742,Z2843,Z2843⟩,⟨Z3864,(R Z7706 u31 31),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4408 u87 87) u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1408,(R Z5248 u79 79),Z1408,Z1408⟩,⟨(R u107 Z2272 107),Z6012,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z6977 u70 70),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4747 u8 8) u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u80 Z1670 80),(R Z5464 u22 22),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2507 113),Z6378,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3415,Z7405,Z3415,Z3415⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4866 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1890,(R (R Z5582 u87 87) u120 120),Z1890,Z1890⟩,⟨(R u49 Z2688 49),(R (R Z6572 u31 31) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3686,(R Z7608 u31 31),Z3686,Z3686⟩⟩,⟨⟨Z1154,Z5002,Z1154,Z1154⟩,⟨Z2080,Z5774,Z2080,Z2080⟩,⟨(R u49 Z2902 49),Z6803,(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨(R Z3974 u8 8),Z7748,(R Z3974 u8 8),(R Z3974 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4056 u79 79),(R (R Z7781 u64 64) u94 94),(R u65 Z23 65)⟩,⟨(R Z1275 u26 26),(R Z5025 u120 120),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2178,(R Z5812 u120 120),Z2178,Z2178⟩,⟨(R u90 Z2982 90),Z6841,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z4572,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1449,(R Z5272 u79 79),Z1449,Z1449⟩,⟨(R u109 Z2319 109),(R Z6084 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3184 u64 64),(R (R Z7026 u64 64) u70 70),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4805 u8 8) u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1774,(R Z5501 u22 22),Z1774,Z1774⟩,⟨(R u49 Z2528 49),Z6440,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3501,Z7474,Z3501,Z3501⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4899 u8 8) u120 120),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1969,Z5685,Z1969,Z1969⟩,⟨Z2769,Z6646,Z2769,Z2769⟩,⟨Z3765,(R Z7657 u94 94),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4200 u79 79) u87 87),(R Z7805 u31 31),(R u1 Z42 1)⟩,⟨(R u90 Z1343 90),(R Z5047 u120 120),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2226 107),Z5855,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3028 107),(R (R Z6862 u31 31) u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z4636 u120 120),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨(R Z1516 u94 94),(R Z5298 u79 79),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2356 109),(R Z6198 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3312 u120 120) u127 127),Z7114,(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩⟩,⟨⟨Z618,(R (R Z4823 u8 8) u87 87),Z618,Z618⟩,⟨Z1833,(R Z5545 u87 87),Z1833,Z1833⟩,⟨(R u49 Z2576 49),Z6486,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3579,Z7508,Z3579,Z3579⟩⟩,⟨⟨(R u20 Z1008 20),(R Z4954 u22 22),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z2017 u47 47),Z5718,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u63 Z2802 63),(R Z6712 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩,⟨Z3831,Z7676,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4330 u22 22),Z7837,(R u65 Z116 65)⟩,⟨(R Z1385 u31 31),(R (R Z5220 u22 22) u79 79),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u43 Z2244 43),Z5984,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3093,(R Z6889 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z420 1),Z4724,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1647 u31 31) u64 64),(R (R (R Z5427 u22 22) u87 87) u120 120),(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6348 u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3339,(R Z7171 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R Z750 u31 31) u47 47),(R Z4853 u8 8),(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨Z1878,(R Z5566 u87 87),Z1878,Z1878⟩,⟨Z2649,Z6542,Z2649,Z2649⟩,⟨Z3637,(R Z7560 u64 64),Z3637,Z3637⟩⟩,⟨⟨Z1122,(R Z4974 u87 87),Z1122,Z1122⟩,⟨Z2052,Z5755,Z2052,Z2052⟩,⟨Z2850,Z6779,Z2850,Z2850⟩,⟨Z3874,(R Z7726 u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z182,Z4496,Z182,Z182⟩,⟨Z1412,(R Z5253 u79 79),Z1412,Z1412⟩,⟨(R u107 Z2277 107),Z6022,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R Z6993 u31 31) u70 70),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u78 Z498 78),(R (R (R Z4770 u8 8) u79 79) u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5469 u22 22) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),Z6394,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3433,(R Z7410 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4872 u8 8) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),Z5657,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),(R Z6584 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3708,Z7613,Z3708,Z3708⟩⟩,⟨⟨Z1161,Z5006,Z1161,Z1161⟩,⟨Z2090,(R Z5779 u120 120),Z2090,Z2090⟩,⟨Z2946,Z6812,Z2946,Z2946⟩,⟨(R (R Z3994 u8 8) u87 87),(R Z7753 u64 64),(R (R Z3994 u8 8) u87 87),(R (R Z3994 u8 8) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4084,(R Z7787 u94 94),(R u65 Z28 65)⟩,⟨(R u90 Z1281 90),Z5031,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2203,Z5826,Z2203,Z2203⟩,⟨(R u90 Z2987 90),Z6845,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4576 u120 120),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1464 u84 84),(R Z5278 u79 79),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u109 Z2323 109),(R (R Z6100 u64 64) u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3206 u94 94),(R (R Z7035 u64 64) u70 70),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z565,(R (R (R Z4809 u8 8) u22 22) u120 120),Z565,Z565⟩,⟨Z1780,(R Z5526 u87 87),Z1780,Z1780⟩,⟨(R u49 Z2532 49),Z6454,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3522,Z7479,Z3522,Z3522⟩⟩,⟨⟨(R u20 Z996 20),(R Z4925 u79 79),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1981,(R Z5698 u120 120),Z1981,Z1981⟩,⟨Z2779,(R Z6672 u64 64),Z2779,Z2779⟩,⟨Z3774,(R Z7662 u31 31),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4214 u79 79),(R (R Z7816 u31 31) u64 64),(R u65 Z63 65)⟩,⟨(R u90 Z1353 90),(R Z5052 u120 120),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2230 107),(R Z5863 u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3045 107),Z6869,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z385,(R Z4660 u120 120),Z385,Z385⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5304 u79 79),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2360 109),Z6298,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3316 u120 120),Z7125,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4840 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1853,(R Z5549 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z6496,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3601,Z7526,Z3601,Z3601⟩⟩,⟨⟨(R Z1064 u22 22),(R Z4958 u22 22),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R Z2022 u47 47),Z5723,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2810,(R Z6721 u70 70),Z2810,Z2810⟩,⟨Z3847,(R Z7681 u64 64),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4352 u22 22),Z7843,(R u65 Z126 65)⟩,⟨Z1394,(R (R Z5226 u79 79) u87 87),Z1394,Z1394⟩,⟨(R u43 Z2248 43),Z5992,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3098,(R Z6934 u70 70),Z3098,Z3098⟩⟩,⟨⟨Z455,(R Z4739 u8 8),Z455,Z455⟩,⟨Z1656,(R Z5445 u22 22),Z1656,Z1656⟩,⟨Z2482,Z6356,Z2482,Z2482⟩,⟨Z3375,(R Z7256 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4857 u8 8),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1882,(R Z5572 u87 87),Z1882,Z1882⟩,⟨(R (R Z2676 u84 84) u120 120),Z6552,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3656,Z7571,Z3656,Z3656⟩⟩,⟨⟨(R (R Z1142 u70 70) u94 94),Z4991,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2060,Z5762,Z2060,Z2060⟩,⟨Z2859,Z6788,Z2859,Z2859⟩,⟨Z3879,(R Z7737 u94 94),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4520,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1420,(R Z5258 u79 79),Z1420,Z1420⟩,⟨(R u45 Z2300 45),(R Z6052 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3141 109),(R Z6998 u70 70),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4775 u8 8) u79 79),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1742,(R (R Z5477 u22 22) u120 120),Z1742,Z1742⟩,⟨(R u113 Z2515 113),Z6406,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3460,Z7429,Z3460,Z3460⟩⟩,⟨⟨(R u90 Z927 90),(R Z4878 u8 8),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u109 Z1931 109),Z5661,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R (R Z6597 u64 64) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3719,(R Z7626 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z1201,Z5010,Z1201,Z1201⟩,⟨(R Z2101 u120 120),(R Z5784 u120 120),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2958,(R Z6820 u94 94),Z2958,Z2958⟩,⟨(R Z4012 u8 8),(R Z7762 u64 64),(R Z4012 u8 8),(R Z4012 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4100,(R (R Z7793 u64 64) u94 94),(R u65 Z34 65)⟩,⟨(R u90 Z1287 90),Z5036,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2212 43),(R Z5839 u120 120),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2993,(R Z6849 u94 94),Z2993,Z2993⟩⟩,⟨⟨Z317,Z4592,Z317,Z317⟩,⟨(R Z1489 u31 31),(R Z5282 u79 79),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u109 Z2327 109),Z6120,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3210 u94 94),Z7083,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4815 u8 8) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5532 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R Z6464 u31 31),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3546,(R Z7485 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4929 u79 79),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1991 u70 70),Z5708,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2783 u120 120),Z6682,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3814,Z7667,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4228 u79 79),Z7825,(R u65 Z70 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5212 u22 22) u79 79),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2235 107),(R Z5954 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3075 u64 64),(R Z6873 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z389,(R Z4680 u120 120),Z389,Z389⟩,⟨Z1599,(R Z5310 u79 79),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6308,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3321,(R Z7149 u31 31),Z3321,Z3321⟩⟩,⟨⟨(R u109 Z664 109),(R Z4844 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1862,(R (R Z5555 u87 87) u120 120),Z1862,Z1862⟩,⟨(R u113 Z2616 113),Z6516,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3614,(R (R Z7538 u64 64) u94 94),Z3614,Z3614⟩⟩,⟨⟨Z1077,(R Z4964 u22 22),Z1077,Z1077⟩,⟨Z2043,Z5741,Z2043,Z2043⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z6727 u70 70),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩,⟨Z3859,(R Z7686 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z139,(R Z4392 u87 87),(R Z7850 u64 64),Z139⟩,⟨Z1399,(R (R Z5230 u79 79) u87 87),Z1399,Z1399⟩,⟨(R u43 Z2252 43),Z6002,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3102,(R Z6959 u70 70),Z3102,Z3102⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4743 u8 8),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1660,(R Z5454 u22 22),Z1660,Z1660⟩,⟨(R u49 Z2499 49),(R Z6366 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3382,(R Z7286 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R Z828 u79 79) 80),(R Z4862 u8 8),(R u80 (R Z828 u79 79) 80),(R u80 (R Z828 u79 79) 80)⟩,⟨Z1886,(R (R Z5577 u87 87) u120 120),Z1886,Z1886⟩,⟨(R (R Z2680 u84 84) u120 120),Z6560,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3672,(R Z7589 u31 31),Z3672,Z3672⟩⟩,⟨⟨(R (R Z1147 u70 70) u94 94),Z4997,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z2072 u8 8),Z5768,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2865 u64 64),Z6794,(R Z2865 u64 64),(R Z2865 u64 64)⟩,⟨Z3883,(R Z7744 u31 31),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4539 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1430 20),(R Z5263 u79 79),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2310 45),(R Z6062 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3158,(R (R Z7005 u70 70) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4780 u8 8) u79 79) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1754,(R Z5483 u22 22),Z1754,Z1754⟩,⟨(R u113 Z2519 113),(R Z6418 u31 31),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3465,(R Z7445 u31 31),Z3465,Z3465⟩⟩,⟨⟨Z982,(R Z4889 u8 8),Z982,Z982⟩,⟨Z1955,Z5666,Z1955,Z1955⟩,⟨Z2731,(R Z6612 u31 31),Z2731,Z2731⟩,⟨Z3756,(R Z7642 u64 64),Z3756,Z3756⟩⟩,⟨⟨(R u20 Z1219 20),Z5015,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5797,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2970 u26 26),Z6826,(R Z2970 u26 26),(R Z2970 u26 26)⟩,⟨(R Z4026 u8 8),(R (R Z7769 u31 31) u94 94),(R Z4026 u8 8),(R Z4026 u8 8)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30327 ok30327)
