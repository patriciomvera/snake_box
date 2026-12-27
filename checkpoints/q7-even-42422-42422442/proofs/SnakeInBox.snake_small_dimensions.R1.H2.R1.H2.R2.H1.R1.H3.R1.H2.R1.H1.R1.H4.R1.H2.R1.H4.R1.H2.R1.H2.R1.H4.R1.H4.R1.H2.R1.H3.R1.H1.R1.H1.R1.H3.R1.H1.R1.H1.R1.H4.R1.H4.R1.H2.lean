import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s12082 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 5436465225) (lf 3424585) (lf 77978150488493595035746308)) (node (lf 1220629) (lf 2056413) (lf 17047249022) (lf 1220629)) (node (lf 99517413531813) (lf 136904835915977) (lf 113261777895476) (lf 99517413531813)) (node (lf 12953575607) (lf 1135043461781291188) (lf 9127264264) (lf 12953575607))) (node (node (lf 11074084997) (lf 1744981) (lf 3162467) (lf 11074084997)) (node (lf 1237015) (lf 1810645) (lf 116558433779736) (lf 1237015)) (node (lf 103915460059277) (lf 9224444023324234301610) (lf 138550679928886) (lf 103915460059277)) (node (lf 11953940565910645915652) (lf 1693419988264484952) (lf 91270202982438) (lf 11953940565910645915652))) (node (node (lf 4899151881) (lf 2023623) (lf 3359103) (lf 4899151881)) (node (lf 88520954912905) (lf 123709555343520) (lf 14227767324) (lf 88520954912905)) (node (lf 31339638579221) (lf 140203907735783) (lf 116562057658446) (lf 31339638579221)) (node (lf 57729796874309) (lf 1711436586065559612) (lf 57729796874309) (lf 57729796874309))) (node (node (lf 1155085) (lf 14564368537) (lf 13087719478) (lf 1155085)) (node (lf 12819112079) (lf 6778560549) (lf 1966248) (lf 12819112079)) (node (lf 31339772813337) (lf 16980582643) (lf 17047617662) (lf 31339772813337)) (node (lf 1062963874826322060) (lf 3227907) (lf 1062963874826322060) (lf 1062963874826322060)))) (node (node (node (lf 1335429) (lf 16174948559) (lf 3391829) (lf 1335429)) (node (lf 46732801155093) (lf 1663131) (lf 105563317043224) (lf 46732801155093)) (node (lf 8412526040113556504708) (lf 132506789388457) (lf 136351522422836) (lf 8412526040113556504708)) (node (lf 139650863194294) (lf 8523817079) (lf 765690005736996878) (lf 139650863194294))) (node (node (lf 13221601413) (lf 14295802005) (lf 3482023) (lf 13221601413)) (node (lf 10268893319) (lf 778319) (lf 138548666662936) (lf 10268893319)) (node (lf 1062952877763625100) (lf 132507057873069) (lf 13423345736) (lf 1062952877763625100)) (node (lf 15369674949) (lf 2056315) (lf 11946688562) (lf 15369674949))) (node (node (lf 92919001325701) (lf 6510288981) (lf 3473791) (lf 92919001325701)) (node (lf 972861642219094152) (lf 1990885) (lf 16912449564) (lf 972861642219094152)) (node (lf 12685058227) (lf 140203773452495) (lf 139651802185806) (lf 12685058227)) (node (lf 114912455614601) (lf 1139548160517701820) (lf 114912455614601) (lf 114912455614601))) (node (node (lf 94567463469188) (lf 16711885001) (lf 1597632) (lf 94567463469188)) (node (lf 104463940632718) (lf 1876165) (lf 12215222326) (lf 104463940632718)) (node (lf 1548349) (lf 16980533429) (lf 1135017070146060360) (lf 1548349)) (node (lf 100949364644900102929465414) (lf 3408153) (lf 100949364644900102929465414) (lf 100949364644900102929465414)))) (node (node (node (lf 1597575) (lf 16174948553) (lf 3359063) (lf 1597575)) (node (lf 99516071190661) (lf 8389402717) (lf 954857689203769368) (lf 99516071190661)) (node (lf 1035927981061849222) (lf 136905372803273) (lf 8265069185507607035956) (lf 1035927981061849222)) (node (lf 106115624304800) (lf 17114800375) (lf 10738630676) (lf 106115624304800))) (node (node (lf 9597689991) (lf 974919) (lf 3449251) (lf 9597689991)) (node (lf 1499287) (lf 1585320401457348696) (lf 1409052) (lf 1499287)) (node (lf 516111) (lf 16980517101) (lf 1966272) (lf 516111)) (node (lf 5302198343) (lf 17114833147) (lf 15973220462) (lf 5302198343))) (node (node (lf 900812293645844612) (lf 8120967257) (lf 1335324) (lf 900812293645844612)) (node (lf 1269907) (lf 1990887) (lf 131955220398108) (lf 1269907)) (node (lf 31339772796967) (lf 132507124990184) (lf 138552693194836) (lf 31339772796967)) (node (lf 1663051) (lf 14093884496544365527102) (lf 1663051) (lf 1663051))) (node (node (lf 13892706439) (lf 761883) (lf 14228676692) (lf 13892706439)) (node (lf 123708011454617) (lf 15638257831) (lf 1966252) (lf 123708011454617)) (node (lf 139101174472877) (lf 16711983317) (lf 1144052856703139964) (lf 139101174472877)) (node (lf 131405666967751) (lf 3440925) (lf 131405666967751) (lf 131405666967751)))) (node (node (node (lf 7158066364012550996100) (lf 696403) (lf 3408225) (lf 7158066364012550996100)) (node (lf 954846693886673028) (lf 8389369885) (lf 100065759117336) (lf 954846693886673028)) (node (lf 127554691580040) (lf 16846282987) (lf 116560447045686) (lf 127554691580040)) (node (lf 1614019) (lf 17114783975) (lf 8560136008302017871892) (lf 1614019))) (node (node (lf 13355835527) (lf 1777863) (lf 3391869) (lf 13355835527)) (node (lf 10330573011789929414664) (lf 123709823844560) (lf 12214255644) (lf 10330573011789929414664)) (node (lf 1089971177462849698) (lf 1957999) (lf 116561655005256) (lf 1089971177462849698)) (node (lf 13490512007) (lf 17114816747) (lf 103366038880306) (lf 13490512007))) (node (node (lf 10403045515) (lf 8120901657) (lf 1409187) (lf 10403045515)) (node (lf 10478164998020038606868) (lf 1925315) (lf 1409192) (lf 10478164998020038606868)) (node (lf 1107989974220161190) (lf 2056435) (lf 138553498501216) (lf 1107989974220161190)) (node (lf 15772278987) (lf 140204511772862) (lf 15772278987) (lf 15772278987))) (node (node (lf 1225023080049508360) (lf 1007691) (lf 1966275) (lf 1225023080049508360)) (node (lf 1368227) (lf 15503777959) (lf 1008922876307046484) (lf 1368227)) (node (lf 138551351550124) (lf 16980287669) (lf 14161182740) (lf 138551351550124)) (node (lf 936862535504150670) (lf 3350935) (lf 936862535504150670) (lf 936862535504150670))))) (node (node (node (node (lf 1106053) (lf 6510223439) (lf 3359055) (lf 1106053)) (node (lf 46731190509587) (lf 1810587) (lf 139650862964862) (lf 46731190509587)) (node (lf 125905692598437) (lf 136904835915945) (lf 116560312827956) (lf 125905692598437)) (node (lf 140200686117047) (lf 1135040162306883764) (lf 114358336749576) (lf 140200686117047))) (node (node (lf 13221568645) (lf 102762089264516544363790356) (lf 3228003) (lf 13221568645)) (node (lf 3691192343) (lf 16980353237) (lf 123155503644696) (lf 3691192343)) (node (lf 103915460010125) (lf 1941613) (lf 139650191573046) (lf 103915460010125)) (node (lf 14295834821) (lf 1693419988264353848) (lf 11141382182) (lf 14295834821))) (node (node (lf 92919001325703) (lf 1630359) (lf 3383707) (lf 92919001325703)) (node (lf 720660063086346376) (lf 106994141370981130044981282) (lf 15033171996) (lf 720660063086346376)) (node (lf 33538661834773) (lf 132507192058063) (lf 123159127523406) (lf 33538661834773)) (node (lf 99135164195684672269221896) (lf 14020088513050138345532) (lf 99135164195684672269221896) (lf 99135164195684672269221896))) (node (node (lf 1946263563) (lf 15101272265) (lf 1572899) (lf 1946263563)) (node (lf 87971266216078) (lf 1908965) (lf 16912810108) (lf 87971266216078)) (node (lf 66524279136309) (lf 16712098005) (lf 138555109113976) (lf 66524279136309)) (node (lf 1062970472298791052) (lf 3252619) (lf 1062970472298791052) (lf 1062970472298791052)))) (node (node (node (lf 1597573) (lf 132505178595529) (lf 3424597) (lf 1597573)) (node (lf 46731190509573) (lf 2056347) (lf 1143997876691763224) (lf 46731190509573)) (node (lf 1368103) (lf 136904835899593) (lf 138550545711156) (lf 1368103)) (node (lf 106115691421857) (lf 8121147447) (lf 9529917454) (lf 106115691421857))) (node (node (lf 11074183301) (lf 8117540287063797563540) (lf 3252619) (lf 11074183301)) (node (lf 12282175639) (lf 1040479) (lf 139648178307096) (lf 12282175639)) (node (lf 352295) (lf 139104396091621) (lf 13825998926) (lf 352295)) (node (lf 14295801989) (lf 8523849851) (lf 107762877497400) (lf 14295801989))) (node (node (lf 110511187370117) (lf 8120901717) (lf 3506559) (lf 110511187370117)) (node (lf 972865490711134344) (lf 1876163) (lf 17046683676) (lf 972865490711134344)) (node (lf 12148170917) (lf 1144046262788374758) (lf 123159530176596) (lf 12148170917)) (node (lf 128107668971721) (lf 2089087) (lf 128107668971721) (lf 128107668971721))) (node (node (lf 1171471) (lf 14564270233) (lf 13423370312) (lf 1171471)) (node (lf 12953329817) (lf 1876133) (lf 1573036) (lf 12953329817)) (node (lf 68723570810909) (lf 16980582629) (lf 1135020368680943694) (lf 68723570810909)) (node (lf 100948774286038799349235726) (lf 3424537) (lf 100948774286038799349235726) (lf 100948774286038799349235726)))) (node (node (node (lf 1204363) (lf 16175079633) (lf 3408215) (lf 1204363)) (node (lf 117108257235077) (lf 6510321693) (lf 1008900884732313624) (lf 117108257235077)) (node (lf 92919941079177) (lf 136905372803241) (lf 1080987067951611956) (lf 92919941079177)) (node (lf 12953567392) (lf 16712130791) (lf 97866467393556) (lf 12953567392))) (node (node (lf 11208302727) (lf 581655) (lf 3506553) (lf 11208302727)) (node (lf 1253401) (lf 1585320401457348688) (lf 116559775957020) (lf 1253401)) (node (lf 909375) (lf 139104396091565) (lf 16644571256) (lf 909375)) (node (lf 6912794631) (lf 16980599027) (lf 765703199876530214) (lf 6912794631))) (node (node (lf 10403029131) (lf 6510288921) (lf 1597468) (lf 10403029131)) (node (lf 1269899) (lf 1892547) (lf 138554572242972) (lf 1269899)) (node (lf 34638307680295) (lf 132507124990160) (lf 139652204838996) (lf 34638307680295)) (node (lf 1695947) (lf 140204578889967) (lf 1695947) (lf 1695947))) (node (node (lf 113259295359110) (lf 778267) (lf 15033720928) (lf 113259295359110)) (node (lf 123158188531864) (lf 16040911047) (lf 16644407416) (lf 123158188531864)) (node (lf 139100905971885) (lf 16711852213) (lf 9298086864632337252424) (lf 139100905971885)) (node (lf 114912858267791) (lf 3522845) (lf 114912858267791) (lf 114912858267791)))) (node (node (node (lf 4630814725) (lf 1745107) (lf 3440993) (lf 4630814725)) (node (lf 954862087250813074) (lf 15101305045) (lf 12886147096) (lf 954862087250813074)) (node (lf 127554691563656) (lf 16040943819) (lf 123157516910646) (lf 127554691563656)) (node (lf 1630403) (lf 17114783927) (lf 103364025614356) (lf 1630403))) (node (node (lf 13356032135) (lf 2023641) (lf 3416479) (lf 13356032135)) (node (lf 10330573028832560988180) (lf 1013430876934635680) (lf 1144014369366392860) (lf 10330573028832560988180)) (node (lf 1089970077883973778) (lf 8523735119) (lf 123158724870216) (lf 1089970077883973778)) (node (lf 15503843527) (lf 2072701) (lf 12616958008) (lf 15503843527))) (node (node (lf 11476787339) (lf 15101272277) (lf 12080930868) (lf 11476787339)) (node (lf 10478164998020038606860) (lf 1990851) (lf 1573032) (lf 10478164998020038606860)) (node (lf 1107989974220161174) (lf 1990835) (lf 139653010145376) (lf 1107989974220161174)) (node (lf 13893197963) (lf 140204511707326) (lf 13893197963) (lf 13893197963))) (node (node (lf 10403094675) (lf 614427) (lf 16644595832) (lf 10403094675)) (node (lf 1400995) (lf 1908841) (lf 100067638165556) (lf 1400995)) (node (lf 138551150149804) (lf 15369674933) (lf 87970057486344) (lf 138551150149804)) (node (lf 1071970524325265550) (lf 3547567) (lf 1071970524325265550) (lf 1071970524325265550))))) (node (node (node (node (lf 1138821) (lf 6510223433) (lf 3440975) (lf 1138821)) (node (lf 29139004497941) (lf 1728667) (lf 1135020366734786638) (lf 29139004497941)) (node (lf 125906229502117) (lf 128108608430249) (lf 123157382692916) (lf 125906229502117)) (node (lf 17114341567) (lf 1135043460841767092) (lf 87970325921804) (lf 17114341567))) (node (node (lf 10000375941) (lf 12544200349672429731860) (lf 3178861) (lf 10000375941)) (node (lf 3691175943) (lf 2072797) (lf 16107372568) (lf 3691175943)) (node (lf 846771849111306380) (lf 200118431989860) (lf 1135012671428460598) (lf 846771849111306380)) (node (lf 15369576645) (lf 13872496543862660726840) (lf 11409817642) (lf 15369576645))) (node (node (lf 110511187370119) (lf 2023575) (lf 3408255) (lf 110511187370119)) (node (lf 7969714099905612644488) (lf 1892581) (lf 1966108) (lf 7969714099905612644488)) (node (lf 29140480991253) (lf 140203907735759) (lf 16107814990) (lf 29140480991253)) (node (lf 99135754527527676485877768) (lf 14020088513050138345532) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 11610988683) (lf 16711950553) (lf 1573027) (lf 11610988683)) (node (lf 104464343318678) (lf 15638241477) (lf 12081004596) (lf 104464343318678)) (node (lf 66524279136281) (lf 16712097973) (lf 139654620758136) (lf 66524279136281)) (node (lf 1062970471896088716) (lf 3457297) (lf 1062970471896088716) (lf 1062970471896088716)))) (node (node (node (lf 1204359) (lf 132506252353743) (lf 3490133) (lf 1204359)) (node (lf 46732801187861) (lf 1126020867216195738) (lf 11275534360) (lf 46732801187861)) (node (lf 127005875314855) (lf 136904835899561) (lf 139650057355316) (lf 127005875314855)) (node (lf 106115624304800) (lf 8523800631) (lf 114358739402766) (lf 106115624304800))) (node (node (lf 13221666949) (lf 974937) (lf 3408249) (lf 13221666949)) (node (lf 1237139) (lf 1843297) (lf 1376284) (lf 1237139)) (node (lf 516139) (lf 16175177957) (lf 14228652116) (lf 516139)) (node (lf 8412670170696942895236) (lf 8389615731) (lf 1310776) (lf 8412670170696942895236))) (node (node (lf 110512261243017) (lf 5973385241) (lf 10939990040) (lf 110512261243017)) (node (lf 972865490711117960) (lf 1876131) (lf 109964048269340) (lf 972865490711117960)) (node (lf 12685058197) (lf 1080995317913796814) (lf 16107864148) (lf 12685058197)) (node (lf 8560262142083443769540) (lf 14093884496544902529118) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 647183) (lf 16711884953) (lf 13826023502) (lf 647183)) (node (lf 15100813465) (lf 15369543845) (lf 14228488276) (lf 15100813465)) (node (lf 106115557138605) (lf 16980582613) (lf 1144030866470584404) (lf 106115557138605)) (node (lf 100949364644900102929465358) (lf 3490073) (lf 100949364644900102929465358) (lf 100949364644900102929465358)))) (node (node (node (lf 1597579) (lf 132506252353737) (lf 3424599) (lf 1597579)) (node (lf 117110136316053) (lf 8389369941) (lf 131952939302936) (lf 117110136316053)) (node (lf 92919873962120) (lf 136904835670185) (lf 9371954894725486215220) (lf 92919873962120)) (node (lf 12953551008) (lf 16712130743) (lf 9932570644) (lf 12953551008))) (node (node (lf 13355786375) (lf 974871) (lf 3187075) (lf 13355786375)) (node (lf 31337759301653) (lf 1585320401457315920) (lf 12080021532) (lf 31337759301653)) (node (lf 133602945179827) (lf 16175177901) (lf 16913006716) (lf 133602945179827)) (node (lf 13893181639) (lf 16980599019) (lf 801734195918815274) (lf 13893181639))) (node (node (lf 11476770955) (lf 8120901705) (lf 1376419) (lf 11476770955)) (node (lf 10478020865789331144716) (lf 1892515) (lf 139654083887132) (lf 10478020865789331144716)) (node (lf 93696104730989123407757334) (lf 132506990739664) (lf 16107962464) (lf 93696104730989123407757334)) (node (lf 1925323) (lf 140204578824383) (lf 1925323) (lf 1925323))) (node (node (lf 122889) (lf 680011) (lf 15033983072) (lf 122889)) (node (lf 303139) (lf 16040911015) (lf 16912842876) (lf 303139)) (node (lf 105565801316524) (lf 16980418773) (lf 1117024662405972040) (lf 105565801316524)) (node (lf 131405532684431) (lf 3326245) (lf 131405532684431) (lf 131405532684431)))) (node (node (node (lf 9463472261) (lf 1728707) (lf 3490145) (lf 9463472261)) (node (lf 954862087049461892) (lf 1843421) (lf 109961363914776) (lf 954862087049461892)) (node (lf 128654404575394) (lf 16040943787) (lf 16107618358) (lf 128654404575394)) (node (lf 1663171) (lf 9372063017957968363702) (lf 90170691354660) (lf 1663171))) (node (node (lf 7305658333200028598407) (lf 1777815) (lf 3441021) (lf 7305658333200028598407)) (node (lf 10330573028832560988168) (lf 123709823844512) (lf 1572892) (lf 10330573028832560988168)) (node (lf 33538930286643) (lf 140203907735787) (lf 16107765832) (lf 33538930286643)) (node (lf 13893165191) (lf 1711436586065690716) (lf 12751192120) (lf 13893165191))) (node (node (lf 11476885643) (lf 14564368585) (lf 13087703092) (lf 11476885643)) (node (lf 10478164998020038557708) (lf 8929278100447367282850) (lf 14228455508) (lf 10478164998020038557708)) (node (lf 1107986125593821334) (lf 16577880243) (lf 16644964472) (lf 1107986125593821334)) (node (lf 1062970472298791108) (lf 140204243271870) (lf 1062970472298791108) (lf 1062970472298791108))) (node (node (lf 12013707411) (lf 1007643) (lf 16912769148) (lf 12013707411)) (node (lf 1466531) (lf 66527500755017) (lf 12886376500) (lf 1466531)) (node (lf 1564735) (lf 1135043461781422292) (lf 936836692550746120) (lf 1564735)) (node (lf 1712209) (lf 3342661) (lf 1712209) (lf 1712209))))) (node (node (node (node (lf 1204357) (lf 15101206735) (lf 3375445) (lf 1204357)) (node (lf 46731190542357) (lf 2056395) (lf 10200776728) (lf 46731190542357)) (node (lf 8412526037914533249156) (lf 136905372803301) (lf 16107601972) (lf 8412526037914533249156)) (node (lf 17114325175) (lf 2023543) (lf 936836692819181580) (lf 17114325175))) (node (node (lf 11074117765) (lf 14832803989) (lf 3244397) (lf 11074117765)) (node (lf 1253527) (lf 794719) (lf 136349643374616) (lf 1253527)) (node (lf 1062952877763674276) (lf 139104396091627) (lf 9150593966940080570422) (lf 1062952877763674276)) (node (lf 125908377215173) (lf 136905708339416) (lf 97867272749106) (lf 125908377215173))) (node (node (lf 110512261111943) (lf 1108004269683425430) (lf 3441023) (lf 110512261111943)) (node (lf 972865490711134356) (lf 1925349) (lf 16643981340) (lf 972865490711134356)) (node (lf 33538930286613) (lf 140203773485263) (lf 138552290541646) (lf 33538930286613)) (node (lf 128107132035271) (lf 1711436585126035516) (lf 128107132035271) (lf 128107132035271))) (node (node (lf 11610988677) (lf 15101272217) (lf 1572931) (lf 11610988677)) (node (lf 104464343285902) (lf 1941733) (lf 954862088592457780) (lf 104464343285902)) (node (lf 66524279119897) (lf 16980533461) (lf 139654889193596) (lf 66524279119897)) (node (lf 1062970472298741900) (lf 3375385) (lf 1062970472298741900) (lf 1062970472298741900)))) (node (node (node (lf 1335431) (lf 15101206729) (lf 3539285) (lf 1335431)) (node (lf 117108257235091) (lf 6510321749) (lf 11543969816) (lf 117108257235091)) (node (lf 1035920284480454790) (lf 128108474212521) (lf 1144019870549000244) (lf 1035920284480454790)) (node (lf 12953567420) (lf 16712130803) (lf 87970862792724) (lf 12953567420))) (node (node (lf 13221798021) (lf 729111) (lf 3424633) (lf 13221798021)) (node (lf 1237127) (lf 12986944728738600517712) (lf 98967589650460) (lf 1237127)) (node (lf 909351) (lf 132507057823917) (lf 15033958496) (lf 909351)) (node (lf 1630279) (lf 8389615723) (lf 12617777212) (lf 1630279))) (node (node (lf 900803497552822404) (lf 6510288969) (lf 13087473688) (lf 900803497552822404)) (node (lf 1269787) (lf 1925351) (lf 113262583201820) (lf 1269787)) (node (lf 846776247694688404) (lf 1144045712696983758) (lf 136353669906516) (lf 846776247694688404)) (node (lf 7969930299079227113608) (lf 14093884496544902398014) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 13892706443) (lf 1007709) (lf 14228414548) (lf 13892706443)) (node (lf 15101075617) (lf 16040927463) (lf 15033794656) (lf 15101075617)) (node (lf 139101174472885) (lf 16980582581) (lf 1144050657679884408) (lf 139101174472885)) (node (lf 100949364644900102929432590) (lf 3391773) (lf 100949364644900102929432590) (lf 100949364644900102929432590)))) (node (node (node (lf 1597587) (lf 1080987069898670280) (lf 3375457) (lf 1597587)) (node (lf 810731505810817156) (lf 6241820701) (lf 98966247473176) (lf 810731505810817156)) (node (lf 127554691580068) (lf 9150666052579048063176) (lf 12886392886) (lf 127554691580068)) (node (lf 565315) (lf 17114783987) (lf 7231970434992514236436) (lf 565315))) (node (node (lf 11208351879) (lf 103367511432038938879508502) (lf 3375485) (lf 11208351879)) (node (lf 10330428896601853558792) (lf 123709622460577) (lf 1144013269854748700) (lf 10330428896601853558792)) (node (lf 819754100241744018) (lf 16980484269) (lf 17047224446) (lf 819754100241744018)) (node (lf 15503794375) (lf 17114816755) (lf 11945836594) (lf 15503794375))) (node (node (lf 13624254603) (lf 5973286937) (lf 1597608) (lf 13624254603)) (node (lf 10478164980977407000588) (lf 1990891) (lf 1144050653250650140) (lf 10478164980977407000588)) (node (lf 855784546461073558) (lf 2023667) (lf 136354475212896) (lf 855784546461073558)) (node (lf 1663115) (lf 140204511772910) (lf 1663115) (lf 1663115))) (node (node (lf 106505) (lf 679963) (lf 1966243) (lf 106505)) (node (lf 1351843) (lf 16577781927) (lf 17047060606) (lf 1351843)) (node (lf 138551351550132) (lf 16980418741) (lf 1135039061318139982) (lf 138551351550132)) (node (lf 1071971074416656582) (lf 3424567) (lf 1071971074416656582) (lf 1071971074416656582)))) (node (node (node (lf 10000343173) (lf 1728659) (lf 3514795) (lf 10000343173)) (node (lf 954862087250813060) (lf 16980386013) (lf 113259898847256) (lf 954862087250813060)) (node (lf 128654337392778) (lf 15772246187) (lf 136351656640566) (lf 128654337392778)) (node (lf 1613893) (lf 2039929) (lf 11007164452) (lf 1613893))) (node (node (lf 1122313) (lf 2023635) (lf 3506557) (lf 1122313)) (node (lf 10330573028832560971784) (lf 123709823778976) (lf 13422362652) (lf 10330573028832560971784)) (node (lf 31339638579237) (lf 132507192090831) (lf 138551887888456) (lf 31339638579237)) (node (lf 8486430125394151096454) (lf 1711436586065690684) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 13624500363) (lf 16711885013) (lf 12215148598) (lf 13624500363)) (node (lf 12819112091) (lf 7315726437) (lf 15033761888) (lf 12819112091)) (node (lf 1107989974220062870) (lf 16846315699) (lf 16913399932) (lf 1107989974220062870)) (node (lf 990906280788394124) (lf 1148555360443678910) (lf 990906280788394124) (lf 990906280788394124))) (node (node (lf 7748434236364146507923) (lf 1810635) (lf 16913031292) (lf 7748434236364146507923)) (node (lf 1315106069256880132) (lf 136905372803303) (lf 109963242962996) (lf 1315106069256880132)) (node (lf 8523341879) (lf 1135043461781422260) (lf 10738532360) (lf 8523341879)) (node (lf 53331750412361) (lf 3408201) (lf 53331750412361) (lf 53331750412361))))))
set_option maxRecDepth 524288 in
private def p12082 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x98433786b907ad0d661ac837e8d7f058c1d146bd8156032a35dc1b503ed0e1620c832b87de18341c2432786560c9a35cc245018d1ade01482e903591ad613686b386260e9a358c0370221172603681ea858708242e441f5858607d2357c38d0cf51ab618682dc8d57029c06546a985f60e82307c25b0c1d1a9e01981168d4b0a742ed46a3830e0392350c1670745193e32786548d3f008c08d469d848a039205cc0b90ca9070e20081c28d370a5404486548d330a1c0f2469780c2079234ac39b030e0f7a349c04f001a025a348c65f051919e612980890cf108d60b380bb046a0e8a347c28703c6077401481ac8c03180405b468b817e1104345468d8c9e0892345c1e9079b09e41e6466184b2059c330468987560e241e64687803e013a1f6c68307da16fa342c38905551a0e051816501791a061c4843a8cff06c40f5467d84ca0ae233dc3ab05550e1606c83c0870310f41e042c9870a0b241c04679851e19de15786758ba6195203fc0ad00fd19ce1ff81c28c8b0bd4088463d87620f6a05cc601017118ee14d825b057118e61d883d68c6f19bc1eb4629852619ca304c1b5039917ce20d86728047007c011822a8b9b00d4123443586c617ca1b2c26d06c910c6058863a885f02c431e442b854e18da214c2970c51035e15380d688430a3c30444038416100a20ac2a70c7103fe17080fe88270a9c32243cf84c2173215ac2a7056907ae15481ea85670a9c15942ab85560f3a1e8c2ab07a10f3615583cc83df0aa40f741e9855207a20f6c2a903d90006215800087cb10a41f24237886208da1fec431085d0fe61fc83fc858710d421082c2846f105411b43e1882608da000c3e1000119ce12982af854e0aba338c0a701c916fe1c585be826f03f409b42ed81f20bb2211c0fd0845171e07e85c68b8b03ec2e2410981ee0422083c0f7020d06b60cc81ac80ff087c03f411181f20442087c0f9021d08ae10d822a837f066c0df411f81f6047a08ec0fb023904ee07e813a827303f409c426381560332107c263041d17a61d885e88c93060c32445cb84c6172a0dbc1b7048d055605181548cdf0dd41b386248cdb0ec42214327864e1932335c1b5048d19a60bf843a8ccf02c40ad420f853a083c15d460b84320a640b5860a8ccb08bc21f460b87820234305436587220e9c1b283068c270a9c30941a7834e0b72331c25905321962206c29902d61032158c2a7056118ae31580b68cc30e241d5829902d605641e0465f876a0ecc16e4401886210021fdc635016d0fce1fd83f28bfb0a7c3254443830e178a111c2190445107e0d881c4881b02342fe4403836a18c2117c41f081902fe2218402816f02fc11780b68cbb0a7c323c0ed0ca1036613e826f01b1089610c824b011a0a5c11242f984360be2320c24d0c8d10e604380d882b30e8c0ac84388bef0a6404286410bee02ea327c64f0745196e1d586188cb3086404382248c3305ac2fc443b854e0a441d5861882b310ec216415782ae09140ac46498736192232bc261018d195610c82248ca70a6412c86288ca3099c15e461f8506187a327c5d1085918161c486048bf30a9c12882910bf110462218411046d19361cb839905b9192e10a8263057119261d883d88c8f021c05d464584a20a4c1584619879e18641584643853a084c15c4641810a05ac06c463f808202e231ec1810c7600c4073463b830218842f280d1003118e61278205055d184e149861287ef10c41fb46378526094c30980bb0c6b106c1f5c43107d518ce1c9838f05b918c61a281f68c5f0614072828b07b118b61dc83b705b9107620f841c826f01f409b462b81b217de1f783e8860f0c1c2fb4629810e17f610c85fc8c4f0f5c312c33d06820b72311c26d018d18860c0861f8162039230ec26d0be9180e12682190c05186e1348311074d186620b844188861102303c2190c0d185e18883548c2b0a9419883c88c27094c158461184be183e14d82bc8b9f173c1e0460d887610e2305c43d08160892204c40d083e10fc1e043ff881210ec1ff45fb84da17ea205c4310815182610c82490c0f08942e980568c0b0aac1d585e7079e10e421d84448c07089405d8601881210ec1f445ff84ca17c22fec225081610c41f880d88bf703ac05380c68bf30f0415885cf8b9e10e22fbc39105fe0b741dc833d07ad17d605580c68be7086c1b8831905b90d861b0836b05b90fbe21d83ee8be30a7c15e45ef883a107c21945ed815617ae1cd815a8bd30e441ec45e787560f022f2c0d301c903fe00d80fe85f30a840d1822a85ef0be417b82468bc70e6c1ec43ed8866107c1f642b785d208a41c2423985d20dfa0d0c23904760ada0cbc197034106e60dc80188bc3097412344258076091a176c037021d07d621283248073066c01c81f505e606fa0f3c199005e0bb40d641e183ce09fc0f0442386b604ea1f1c3e308460b0a2efc29b04b60aea15bc2b707ae0a1c0fb45dd8436096c12345db84ca0af22ecc5c301d2034c00c431986360c6414645d784d603222eac26b0195174e20c85d18876102206bc29301ae0abc1f785cf887610622e6c0950191172e107829d057117260e981dc8b8f0d7c09d45c5863a047a066c26d0195030e066823d0185170e05680d101d1170617183168b7f09640b283a280af0a9c124828f0561014e02980570519) (ReplayFast.packedGroup 6 0xa2c074404584d606e400c8045039d01a60c280688ca30b4409d460181e219420a2c0890c0203fa009c1450b510036006801300e5045607b80f902291b9607580a7072218ba02cc26d0063032c0638031003e0162371c21f04360272370c2db001604ec04e868b02b5008e130809300451b7e018804f0d97001403946c381e20fd20f6c0bf088207b233ec181032118b613082a104710b8e0c1839b04be0b8a1efc2f70d8501ee03d809684630e6c1ef41ed83de07b411883cc8bef0e4435a404b81d602ac2ea804b085d0c2e05583950cf90c0618583010c590ace14882b2861b0c341d3431f84921b2a02fc31f00bd014e10d8052846b096411a435b814617da05cc24d01710c860ea83208297052c1ad83828d93020421046bf882e0aca327c3c7023518c618083a683f7074c0fd45d785d207722e9c1e503c2074c10b45c183a608240f141ab835608aa219c39b03060f72214c1d3041218c2201c1d30805070e0ff81c3055d0ffe2e9805687b70ec430a43a387b60f62016c02d08510e761fe811886b305942d6427f8866107417341cb852a072a0fbc0490122030a0d0c1a1068a083413f828103ee09041eb42e784a20dda0e2c3ff03890aee10382ba8387070c20d41a985920a1c140835903520b9c0ee437785220ac21b4c251074508e611c822a869701342eb42b986ee0da416e41b9833606e20d0c345041a1b240d082b8839702240e54317875614da083c3b10da9009e013810685a70b4c16d839d0d210b56169819b05b206741a542cd859a0b5407c80f7062e045a2dbc24b0c9d0c1603e813a808f1a6c023811a80bf017c08f42f182360c141784143828616da178c11b022a0bc42e046b9847608f40ad42d7858e0b5c1bf45e38306178a358c117018a046a356c3ab0ac11a9e1cd83dc820f0bac08341fb837a07ea351c3b10791015609383b500a917860da85e08d371a6c08d469d8306063a194c32905b91a6e353804e874b0944158841b07fa0fac11a411987161afa088c2eb06fd03160198110817b096405e83a5007e0bec08c402380460312348c19b043a091a345c23b0d7119f607e80f902b90c761cd831c89f3028c27c43ed84b20fb2147c16d031d04c6147813088530ba4214412d814e04b21a6c0b10d4503fe126869a81eb03d407f40dd84ce0372179c0ef0d39085614f867c83e7177431d81f300720bcc10a834c8d0702ac1a1467784961032305c0f10c1d0f6e1cc83970c5a18941ed45e1843617821bec1ff036207a20acc38902b2179a0a7c14f06b60df2206c40d04fa182a324c21d033609b41c88246881309242044445888a18342f3463782da065231ac3910b1118260cc82db05960984115809506fd0d2e1a581fa8be30c4c08c45c38736170a04fc2090332067404f41cd8332066c0e645e984be08aa2ecc26d043a066c1ca85c38156091a2dac0b102bd16ce080811a8b3f082c3044429845206b21e3c3030d590efe126842884df0efc13783c68b1309b41d34527807600dc0fc434384ce03c406341bb868606ec0fb432d8542074c104832d0352077215ac2a50d210abe12781ff055d016603d80590031047612781b103fe0cec15a868b082d015602a811c88bf0584293435f81de17c204cc003001a026218ec45f08c2193209cc0eb07e904c6124867680d301a40c7412d81d6039206ec0f10be101a62f4817109e601a4075835f02de167c1af864902de04e40b883b107b616f4096831d0b6a054c2d980dd026216222cfc16302ca125a1afc1710c9213a209fc13f0b3d0c7618e811c84e30124021801880d301a40b8816f0c92139427481630b5901a60b885e909e5014e029863700d10096012809c81bb0bd435840d581aa09c406e435d84a20ac2037c07100de0062017c253040a010415a86350d0500ae015802f04550c9e19383c884eb09d40f5413982720d7c1ae83d883b70bdc08840af8b8602bc07485d9051206f40fc40af848602bc0fc81db00310be612e82f88c6f0094014822a864f0ec419386368dbb19341ee46db850e077202dc05b0b8917be2df85ef0c2502b606880ad01c9181e147860680ff034403f46d986b604e236bc2a5066e0f22146c0d1051904a609380558252015408f468d84961a3236ac33307911a7634e82bd0da708ec11e862e8d3b0a0c14081850d3a1b460c283d88d1f0a7434746cf810e1642366c25900821a0a301c0890c05102614a81cb88121952084c2eb0211071e0e581c7048d1b2e14786548ccb19942f343a3874617bc157449184b21242301c2950c051b2610682be8d1f084c15f40d784a2035a248c29109220ac22fbc1610bed13e604284f88bfb17f414f821306621a3c30a42c386620b0a363c2650c851b161ca861a8ba7174c112409f854a0cc40ee409b813e001c04d41cd84d20c440e646038146180a0d2c1a5065a07721fac4eb01de0fd2215c08502c210aa32cc2970cb119a624785d10cd10fd6276848f07ea12c42778675852e021c33a86128cd3198c279460382c2180a27cc1610175124e1fe85be861f0e3433442e387b20f741d383b9076e0bbc17182dc860b0c1418782dc892317bc2df43f9862a0e9a1fac3f50922094c27c43f5849a0924249434987f20fd21a3c349068e0b72069c0d300de038a361c1bf048d1b06046859a87c318341f0466f8762)) (q (ReplayFast.packedGroup 6 0x11c4237821d094101ae145806b0dda125a035c2d10a0e07bc145829f0a0612cc2828613082e106c05f8185030608ec11e825d07ba03a427f8339068a01ac1e68500853f0b441d8829e85a30bcc28285070722116c1db845d060e162424b81ef05a2140c0438185039e0d14280820302610b461c8845b076e117418384ae830714241db83b1050208e42498305030613ea165c2f30945090e179855684670ea430c41ef83de12f40ff8486843b0c1c31a41ff85161bb20fcc25104fe04620f7c4bd03f202840f784b503fe12e430184c104be114c2288391076e0ee41d383c7095907fe229845103de12d41a482e3097e1304102867883df07bc25e81f985e6130a0e5c24d039507be0f784bc8307060c10e41ef8142131c1d485f9092205a434e84b8825b10cc1a280bb83060e6c14580b10cce03a400685c681430ec4264828b01421bb405d40a1876214d409682f3059602840ff83b10a6a184c20d83eb09ce10cc290412d876212a2050c3b1014204b425441a585160a0412f83a705de10d2096c3d501760a2c09640bb876214d2050c3b101421564179853481430b2c0f780a10762151c03681a481430f5414580bb014203a205dc3d307aa0edc1d8828b050e11fc23e834701d2094c042823d048607e40fe862908360fac05d81670ac60c3427141ef80d60ec40d283450abd069619c83b707620a1c140800b03de07f410282030aee15cc24281a50c4907be0058253010a0ec43148417083611f429a8547017e0fac1e681ef09ce14fc1198521069202ec0b3856285970ec428542af852610520a0c1410b350a7e11082c8848b096c11c41f38d4e02c414580e907360ee40f9809a81cb029c07680e4824b049427a421d816217aa0ffc3b10ab107b604d86c083b3051c21041cd849219d20dcc259053d006e170801a8357093432c419983b20cfa0cbc2d50015027e04f800a808f193c17840038006011a09dc2590d41006e00d819681af0b141688393060612bc1c140cf8422185a04bc2a1035500be16d813a802b09b407586aa80230a4c1c2400b801611d423480ef0d1e11e2005c00b073e11b40cc819d08d200bc05380eb002a0044235826b043a0a0c0678453018e020410180d700c2077c1088478802b03ac053800b070e0e2434886d30901004601780eb014e11b400a801100e6114c0738293030a0abc240402f8016025c227846b037200bc23041b988da025c23581ff089e002c2298629082e02fc0e6838903710736227846d012e11ac0ff84530c52105c05f8293055e06e60dc848081b30e2c0518410812f002c128846d089e025c0e680d908e1073623f82d90596097422986130bde105c23084410d2e0c740e68480812f113c0f6809708e107b612880d981b2181a0dcc46d002a0044039806d078606e20e6c33b0d11002e005847508f61b1c23c41b583da1afa005c00b08f503660438452801711e423680d908d6002c22940d984220732005c4690526105420c860d07de080c0cc819d0016113c1228081026211c41b68373054211fc22e816b01b206d406a42458526105420d8401049e080c122841f05f61624075868a848b09b401f80c908ae091435a400b840602cc0058471010e04c2005c1990016005c36a82a10bd10f0e19c83cc836b06d41e1409784ba0a8c0cc800b002e025c115421d843a1bb60c2812c8dd70ce4219421d8c42087204bc379012d087605382d2833708740cd82610b851ba610883350b6d06e60c381b887f309a41fc46e78016005c36a83910332097c11582810da1192605386488dab0dcc04b46b3872a1aca365c2510c0d1aee14d86088d670994348469781621a42194c32f06510e160b58613010a0e120a5c2eb0295195e04a82f88c7f027400186ca8bff10741594377812a195a116c377045a19ea215c0a30855037627780898112037427a4359888e0fac31f40dd837e17fc27580dd09e60d6424745ff8bfe06fe07784ea811313a427a80890cda13da044c4f5011206fa349c2670c8506fe24780dd09d5022627a84eb06be03bc30782650d26022425884ed09e6139414b8389037d1a4e0b7867c8ce70e54359434983060e6c18083d8858303bc30741b586461a5a066c1b50b85013602680cc841b08341604223852e095c339822281130d24044463f84ae18fa21cc29d0c0103e607c80f7022d109614b843887bf10941ef42c3854a0b0a340c39305fe0e9a33fc01f0d2512be12f83a686030e441348301074d022604484ae89cf094c27c4349810a0d22259c2130c750d2604384e6864f0a8c1d883268113022404284b281eb0d2407a45d582e21b521e6c1b1040207ba1bec389055d0aae06c82aa855f0abc19d8417017e11041e6837c8447021c11143a5853202141d24381881609f41c045cd840219fa0abc049019103f607e80f902ad16de15081a303b90fee02685d485630fec15841bf82ce16da054c0a90b9900d60e48035037d0cfe19f86ba82b70e540ad443b84a610ea317c0ab02b50aee14e82ba8bfb1874131801f0139175e0c280eb014e04b4073862f047600c202cc05901cd173e0b8818e8793094434042e58522094c087c5cf056100ee01d810e853f028c0b280ba8463084c198829f079217f414385d68387093c0d881c280cf01940338018839f0e441ee41ad85ca06b20dcc0b10462) (ReplayFast.packedGroup 6 0x40a006c00d002e128c0a3852e8063060407e8058804709843048030802f038c01180f10156060402686b30d76005a011c535004614dc0728532804703b40558267072a008c30e85fd043e01f40e4815c81cb03b412e817d0c3e191a071c497093603bc3108283095612a407785db094e0a6407785e7087e08bc112860f01410036006851b0ab6156414c817f04c500360728189001a1474071820d01e205fc13886a50ac509c614c8263888a1aba071c20d001a147407181e904ba142a071c38901c50836291850d041a03c43528564841b0e2c071c2550c160282006c0a704ce03c4300820d0c160a0c071800d0685062607284ab031203bc35284a683131264254817f04b9039624d818901c907b60f680a084bb0a64302425582c61a32081c0ef0b5d03ce08180f2848b1adc2e040538542014a107c101022d06d61dc819b0369082e03685cc83af092c11f403584c200d20ccc20b033104561a0833d068a002c16e4017802e1b82023c115008d072610782bb07bd06d61bd82dc81770cc410880450b6d025e101833b036901160eb82f903460844047804481270dc41b98363072201ac31340718622068c2cf40358126025a011c0ed014e0a6c01185df0176086c13283950d660c2c30e82630bba023c03881c907be00d4328815c8177025405d424383a600a20e8c1d103b908de10185c88367082c0cc81bb057102a61c9838f065101c605380d300e202a400c40a5810e166a000c00107c602940d9823684670e5431740a9846602a201dc24705ee00ea120c297077e0e040d5423f8cca19520abc1730dad03ce16283090d6102460488156809703cc025405d8736061c2da405b8b8a016c02e423d866a0d42119c28501c508b6046842081cb191c14180e480e3034c038801881b30aa412c86cd040206c41f380bf04ea03620ffc0a10a5907de18981010d6107560b88194828f03ac0c0819280b3176402c4141839e05b434e40f584120b0c174821c806f08b41a9802903a600da050c0a10a9a02de077868e8143007c2a5409d8302063a014c35503ba00a40f1407381420e8a026c18101fa03d2025c23f069900de0ea834e804b0a940b883370d45007e26081470a5a153407580a708e211bc00f804d0302012c31085e501ce14e4018823b02be00dc03980eb014e06040738621006208ec0af803708620a242f280ad041206ec1768205009207dc0988025016d01362a7847108de146402685d70aa50136128817f009a0c3c2a8404d85260a941ae841708821a141d485d509d9007e07580a708e211bc02c86e50302154c28c801f0aa20c3c1278539009a137200fc5fb002a007c1cf847108de0a940a081ff013a1b8c1da81d50519051e260852d028e08f4119423f8516110a099c68902660f2211ec181047908ce1198551094200442814233828e06042e784ec828f08cc0a3852d0942154428c8253061e154c0c2823d851e13b205ec38b02ca02f2119c1470a32130425085ef0281051e28c84c1094210ac281414186de153a07ac0ed04ce1af4217801f0d0500ae015869e803703d400d413d828e04f40a041478b72051c2c9422d86a60bbc1aa421d850e06ec32f41ff84da1a041b0405d80ba038a0f9c139032507be24984fa8213026c36740218042042209cc17102de04e427241e982fe13ea09cc171096204e40b8816907760224277829301d6123c1b680850c26094c279841902ce0fbc158807701a904e60b88138835b0bfc1b04029805206b20e7c06b0bc507061c8806b07b1069619b82a50ba505de213832480b303ac05380590ce105160bf83c8801b003431f413184e2030a096c441083a08b207fc23f063218ca074c299065502ee07680a70c4502de2be80770b0d02861db83b90c4a1b72035c0a103de0ea4035853109fa02ec29986190a5e1a4c0358531075207bc27e80bb0a66028430c852f034214ac15482810c9614a40d8825502d60a641db83b1093602140b38041028a18ac05b852d04ee0f9c12280d90a2e061c0f940bb80d611a41db84650a620c1c1c880a103de13f40b583b102ee0c042c483a70a52126c12f826507060214296809b0a5e0ba42cc8597038219e2035c1ef01420a2c03580bb08f211dc1798555030a1bb42528085074a15741c881cf0602069429e854d040a04c205dc0bb0d8e02ec1c880e900d602841db847308ea0c1c2c484a3025a146c0c281cf0c4a180c1b8854a817703a405081ef00d603fc121825905e602ec1ad812d0a3502ee0c280bb03070d141ee8241085102ee07f80850486059c17982870a86060c29d80bb0a36180c2a586e909dd060e13d827704e609640208201036202dc1f380bf01b207a4375851a81ff07fc16540e9814207bc03580e9030608cc07f418380d602840f783a501d2060c096851e830701ac21581ee81d303a41db839104be060c05986e7043a097c1d3831308a9060e1b88182843b0c1c1d34183876e0614372844f039e113431240ff85161bb425340e980d607bc05083a90c3203a40c180ff0a9d060e0f7806b014203a407f806b014207bc14c8185025a073c28c834509ce15041f582030be503fe042816b05320a1c1d4828101fe060c33c40e9875218640b58299050e0a04074808d049219540988183881e102c0fe83f3087a03541e280610646078a074c3b70a9e))) (q (q (ReplayFast.packedGroup 6 0x17bc2794105810613d2074c00f058e04141978128816b03a405a848c81d3020c27140db8952020e007810301b6094c30984170882014404180e90bde04cc29140e981d21592081c185031d036e081810d01b612aa086c4ab09320c3c12483730941040e08184a705ce105c22081330955040e0c0800f051e0dcc1fa8190815713c40558185051d02f605180bc808b067402240bb813e02ea064c0c90c2903fe0b280fe81eb010411840f1801e05ea076c00f02e9011601a8044817700d405d40c9813e03d2000c001029d02ae05580b509490156007833700aa055a05ac1cd06f20282055c55f094a014428e8253061e1582043c0870155020e1b98063839a0282028c00f0139007e33e800f800205bc0b984ea80170dcc00f40098ac617bc2904001800214d405a8001801200040414009808200040b684ee80030024000805109ed0026007800b00120324075806281d30c3c28f40db894e051424c40c9875605a4172800f075605a42fc84a6801f0dcc004c00f075605a406d8008801f003c07680c9075605a4074852c819303ac06440ed81b6126c29681cd097903a612480ae81b7028412483ab02d202ba064c16d01920c4c26c40c98b12053434540b7886e04b421f400f8082003c2aa40b582da13d2007c55f0a62036c05a83ab001e05a405b85f90ab902de06480b681b702d41d5816905ca1292064c18b029208ca05bc14d0c3902d6000856080a305b429b400f816a000400785370a2e0dcc2968249061d003e00081690aba1ab42fc400b875605a4004c5f90a65000605b8531001600040a683910c3617dc13680a70c9203241b2800f00120142057c291021d024610d825f0075007e0e6801e80030004299400b80160104297800b02f205b425e800102da14cc24d8373011707342964001816e0004041c0410a5d000605b80010a6900e608681870bda04d41cd80a7043609840da85c307be024434a803903e202ba000c0b7097a02dc000808301d2145a041c0b70002126c0b482410a5a184c20d83eb0372020436682f90a51000605b80010a2e061c0a485ec8003029c05b81690001018e053837680030e2c173841b07fa106430683ef08c6119c1488251054e03b429685f9084209bc1d0821904fa0eb41d7808b01060b7c06d8063000205da076c38b05ce106c1fe84190c1a118c2338251012a136c1a585290bf209bc1d083ad075e0b7c17e81f481d3010402540d5880614a205bc00b00e7061407581928017002c0b684b0801705b4247816d09ea02d40b48241014206140b68183001611641bd8072816b05b4278409987160952020c29d0c8e0a740208265057a03bc04c40ab86e6028204cc0ab0083010406a829d040e03bc15f404181aa0bcc05a82ad02d2003406a804102da03bc34784948083035417980d5058202d406a80e90b9602dc050808701de164404c86870afe01042ba40e9816a0354156816901d205bc00640e9816a03a406a82c1014205a42a38087052e075c2a440e981aa03a407682c1014103b610081b102d203b41f88405084a09ec2e440e981d2172c29e40e9855a1a3c321825b01d103b620581aa81d305a4076800c816b121c26380d5016a0eec0b88088816b035417980d50272040c269816901de183c05084d1055206c414a821904b213541c480f101d202d42f3413981aa1a3c321825b02720b24076c18b051e0fd206ac53101da0a742e586430662084c12d824301da084c321825b0b9605a40ff84bd09360cc404381ab081e0fcc06a80610a5214ac0f0819f023706c40208201044503b6076811b034214c208dc5310b96084c31d853303fe14d408d81690936198c329840704f614a429580bf0415046e26684890223133c020820100da160c36f858c8213110c29241038b9612fa076c531042614d429981690c7603b425e40b5816a0f82076c31703fe03b421f822f0cc6126a03bc57b00ee161207fc38b02a903c61258295047d03b614a83c081d30a541258158803b1ad430d801c809f16241fc804e81cb0d5c08840e387ae0c8432640a584be09a40f3407b85021a62015c1fb042d007608d801d0d35005e0778610801b0034015801700f61414006802b002e01ec27780a5016706042e740a582e202cc052836d03d9029605281710b7502960b3845e80f70eec044817100f602cc052407b84b60d7a00bc4fd001a00ac2978017010a02cc03d80e3013603941328395042a0e9c05882650af20e5412381af038e0bec0fe85290a5a095c02081c5035503960b3853281c701ec0b3836d0a6501ee04285950166172c33f8581008214a200bc5370a2e05fc0428517014605841c6801707d606e4320853300b30db4296402b801a01640718505001a0164071855901ca003402c80e309de156c1d581cb014200ac12f84df0ce61552015c55b0756072c050808509be00ac0b0851a805711cc05985950aaa097c18983a706e2089c015847500f602a407f835081cb003402c80e30ab2156c3308556809b01342ab40a58142026c05240e381de02cc16081090141016602c852f01571b1c298407d849a103202cc00d09fa14cc02c86610a69016628785710ade013604280e9085a0fa411a401787e2111c155400d801a005c026805909de05c4075819480b3003400b852e809b003425180178776022432e849b02e2) (ReplayFast.packedGroup 6 0xe600084de806f03dc07d8335024d00d6251804d0a09000e26384870996000c25a402f898e132425c81f9096900b60bf855a804305fc2654019801a00562ac801182d61412005c5cb04260cd414e803680070e2413f813a8003004401680190016001414985330a6e13f403580010a560d1434a8517006a0e2c0b183688003001400c8465000600040168021002a14a2010c019000a14cc001802d0002002c29b801100d6104c20b80bf08d211940d8802f0a6a0c9c01080ec805f001427e80190a66186413c823680230014000800306f200e423282610436006405385330a6a0944173841b07fa00bc29580110a2e0e2c26d83cf0086076c27586a9041d0046130821b019a0042017c0050002000c149809504c2029c26d83cf069600fc29481c3033e0a84115400180320014000802f007619b4299852d0a2e026427e403b805e006400580050ade15b41ff850e805f00b4007800107b600ba01cc00b000a120c0224035840a0352000c005003214cc29686cb010208b427e802d09d6136c08080e9000100be005803a8033002c002846508d214dc00c852d012600b200cc005001614dc2348465000600b41b2822d09f9002e002800308ca012400c800b0a5a0054016400b80320014024853305260d7420c85d108ca0f2c0058469044a13f4017852b005a074c0d9402f852600ba00cc00508ca0f2c00584690006012c26d853100720984151821b014e00d40e9832d066208240dd81e3043a0ad4029806501a200640378043037a149c01e404b800a11941e5800b0a6200e415282c30662091201cc00500920a4c01c4049800a11941e5800b00b2001402b84190ba2012427e808d063d0126002846507960dbc0054045800a14dc005c005001614d429982e7082e110409940158cae005201cc5330a520df4295400b800a14dc01c802d000609b400280a7052611a429a84fd075608b40b5802f0a5a14ac10d80450a2e0c3c1278529062217842cf819900160e3c0d340458436001429a800304da029c1ca866b0a52093c0574039805a00e401dc0050a6d00e61b980050a6a14b4124800304da001418785170ce6136a017c06d012d00b6002853080430dd41998367022a18e41cc863d0546041c10d809f01c6017c09082b503ca037c114866e802b09ac05d82110542068c02281df03521ba4029401184c2086c053839b0336017401c803a800b00140398002800b00bc002800301d600442d681d5002a13940b184e8802b03ac0ea802d09e603ac2d680150db2008409f85a8805b03ac0ea84e4802300bc00280110096104c20d83fd04a200140248119005900460018005002200bc02a82930a3e1594284856302fe05ac05b85e680ab03ac053826d002a1a0406285a3025e04ac2d8805b0b49012e286852303f2159a024c50b03d20f22016c5210cb613ea00ec31301f2029c07583fb0bf6065406b83130d6a03c4358838f005a0bac054812305ba0e0c1a8831b044e0792008c00309c200440248043014e03ac1fd800500960b34017801d0a0e0154050826105a6031c04780190aba158429e80d3071204742a2405581321572025c00309c200440248043014e03ac002826d0bf600bc09b86e303b614742d685a902a2168a008c00301d6029c065826100220282017c00301d6003c0ca401d800a1472008c6c90185002e1c981b6801304c401786b8800b051c001c003000a002c00480850c26106c29983fd07d608d2005c003000a002402580110a690026001849a800b0074001c003001206140e0806900d6001402a85e3001501560028003001201540c281c10c26018c040807080c701a40c281c1039a028403582a100c61b42038c41b07d614240dc84fa80c708ec1cb823880ab000c0e7800980c6002400282530006184c20d83fd07d6015404284f909d205c403882350a3d01c61b680a1013607b40ec859480ab0014309841b00c60024001805500e101f605e810b01fd01c60f7850880c700240c081f3031d01561b680628013002402a8003000a184c20d83eb07fa142c0428071046a158a038c0050c26106c1f5825309f21484027806280ab0014001805500e214341d2856480e300443098417088204cc284405580120014309841b07d6094c00180710a1a13e403e80550a4501c60028011000a184c20b84410006018c02781e90d5e13ea02ac04f0141002600280090022157a004c0030a0d00160018005030a0704034800900aa12a425381f9093101560028003039d013e058818104be0e54339809102bd0016255804f00aa12640048005094e0944209839d08350016252804f09560154002836d095100162558499071a01c420b8441000a19ea038c25f05660abc101849d00e2127a02ac00900aa129c32d84a90302173c24740558162060412f839502be12943398090809f002411680a080970db4045401d800613f2005c61308360fac12984f90a3e0e9429040098006125a002c17f0955000e0018009000a126c28b85ef0a650016001800509360de40454005800a0074001800a803b002400185330a6a184c20b8441026614da005c2ad0095002600580058936000e05a8105020201540868105015602d404180030012036a001c101001e0c4c0fb85b300060b3c1c9804f003a001408f8124821b06041478105820a0144247836f09d2)) (q (ReplayFast.packedGroup 5 0x1c004c2c109d5001e05084ea800b000c00284b080070044009800302e200340078009003600dc075836f06da028404d86d9000e00640b8833306d60dbc0c7817d0c2a0a94067809f01920ea414383b50cbe00a40d681290d0207f41a880a506720bd403d8061004e17c401f83d10892112c1f2841d00f2015c03685108033006425b401b801e0024001800d02e2063c070819701d605f4152833706de1b5c1b6809b07520a1c1da83b306d61b640508007025201fc07b82dd0086079c0d281dd00ce00ac19c801b07a2112c20e80570a25006e26a80198002145200ac4b301e9003600680138166000a006c00d002303bc007400d801a146c00284b8801b003c0778011001a155a008c01102ca003c00185cf01c2162c03a83ec802300442518005090d0046075800f83aa000a006c005098d002601280038012000c01a84c88007000c004c04101de0652003c13d0b76050c2ca40038006001c004801100a20062004c0390006001c000800d0012004414c851b0026128c18a8087014616cc01f800e8027000428d802d0ab6128c29d86af010e028c1ac4011830a00f2006c003000200440038013007a0032009c00100220614006400f86e602e40504007800e003c04e80030002155c00a80030002001c01c851b0ab6002400984a2802b0124003c0030032073c00180070031004e0bf86af088e0ff41f583f700f9001e01c806b000e03cc368839706fd001e0018001002a000c0008021000e062c00e85ac800f0084001800100d600e400983d9072e11d400382d701ca011c060862c8027001c28282210a36155c0b185bd0db2169c0a985a100261674091811300ed004e00d80130b560adc2c740218006000400885bb003b144c28e81630aad001e05085050cee155a001c039098a000c0808007062616cc08b8033003a0144322401d862608f2003c00700a2000a003c4c3003a00ec00384b9090e0e34010843a803b000c004c0eb0c6d001e25d84d70922122a001c4c50072000c1898009016206043628031009e056c211814b000e1a6a004c4c3052200e42628003062600ec004801d02fa132c1d580b7077a12e419186af06aa112c0fe85fe803b063c0b484cb075602bc12984868013114c00e4003898600ec022802f030202c401d80390c42039c2f2861f015a06340b4800301fa008c05084cb075600240408408801303f400485f4807700ec024c00f020500ee0a08185007a00ec25a404581d6000a01ec28f038100e601e80ef0071010e1c982690c6100f601e8039807212b201ec041032900ee26184c7097207e426440198002006201ac0010ab1005600a80350ab1) (q (ReplayFast.packedGroup 3 0x1c12d8004800f001c36380030a65001e00682130c76002c0ff829d0c96068400a80030012003c2b4856b023601b40cf80d9000e0422007c6630a5614a4203806d0402046c0d880bf033e07440f5400d8c86099c179849a8017190c133848705e6190c1338213053a192c0d0811109990016005800480130cd4002400785021b6a001c003000b12c4007800509d6005c00686a5000b0044003800500120b22008c01107760372008c0010961001e2588007001f00042774007896213cc0078007087213aa003c4e9000e02240088669085900462df848e801f00140df801f09d50016275800509dd003636184ea800f) (ReplayFast.packedGroup 0 0x180010a5e001429840018006000425e40058c86)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12082 : (runProg 5 (evenMask 217) (s12082,get4 s12082 0) p12082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h24 h29 h64 h72 h78 h79 h87 h92 h93 h102 h122 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u22 := (R u24 (R u23 (R u8 Z1204 8) 23) 24)
  have u20 := (R u24 (R u23 (R u8 Z1207 8) 23) 24)
  have u32 := (R u24 (R u23 (R u8 Z1209 8) 23) 24)
  have u56 := (R u24 (R u23 (R u8 Z1211 8) 23) 24)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s12082 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u8 Z2056 8),Z3654,(R u1 Z18 1)⟩,⟨Z459,(R u109 Z2316 109),(R (R Z4552 u29 29) u93 93),Z459⟩,⟨Z920,Z2662,(R (R Z5601 u29 29) u93 93),Z920⟩,⟨(R u79 Z1604 79),(R u122 Z2995 122),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u79 Z1604 79)⟩⟩,⟨⟨(R u65 Z64 65),Z2155,Z3765,(R u65 Z64 65)⟩,⟨Z512,(R u109 (R u102 Z2360 102) 109),(R (R Z5006 u29 29) u93 93),Z512⟩,⟨Z1129,Z2731,(R (R Z5661 u29 29) u93 93),Z1129⟩,⟨(R Z1756 u38 38),(R (R Z3073 u58 58) u64 64),(R (R Z7310 u16 16) u92 92),(R Z1756 u38 38)⟩⟩,⟨⟨(R u8 Z159 8),(R u107 Z2238 107),Z3880,(R u8 Z159 8)⟩,⟨Z602,(R (R Z2486 u111 111) u128 128),(R (R (R Z5142 u29 29) u78 78) u93 93),Z602⟩,⟨Z1310,Z2818,(R (R Z5732 u29 29) u93 93),Z1310⟩,⟨Z1849,(R (R Z3181 u58 58) u64 64),Z1849,Z1849⟩⟩,⟨⟨Z247,(R u107 Z2272 107),(R (R Z4472 u29 29) u93 93),Z247⟩,⟨(R u79 Z758 79),(R u49 Z2532 49),(R (R (R (R Z5369 u20 20) u29 29) u56 56) u93 93),(R u79 Z758 79)⟩,⟨Z1416,(R u122 Z2973 122),(R (R (R Z5749 u29 29) u56 56) u93 93),Z1416⟩,⟨(R u102 Z1992 102),Z3321,(R u102 Z1992 102),(R u102 Z1992 102)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u102 Z2078 102),Z3708,(R u65 Z22 65)⟩,⟨Z475,(R u109 Z2326 109),(R (R Z4911 u32 32) u78 78),Z475⟩,⟨Z934,Z2667,(R (R Z5605 u29 29) u93 93),Z934⟩,⟨(R (R Z1620 u87 87) u93 93),(R u43 Z3005 43),(R Z7097 u92 92),(R (R Z1620 u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z68 65),(R u122 Z2201 122),Z3830,(R u65 Z68 65)⟩,⟨(R u107 Z547 107),(R u45 (R u43 Z2393 43) 45),(R (R Z5010 u29 29) u93 93),(R u107 Z547 107)⟩,⟨(R Z1147 u88 88),Z2764,(R (R (R Z5708 u29 29) u32 32) u93 93),(R Z1147 u88 88)⟩,⟨(R u102 Z1774 102),Z3105,(R (R (R Z7352 u16 16) u64 64) u128 128),(R u102 Z1774 102)⟩⟩,⟨⟨Z181,(R u43 Z2243 43),Z3884,Z181⟩,⟨(R Z615 u92 92),(R u113 Z2508 113),(R (R (R Z5146 u29 29) u78 78) u93 93),(R Z615 u92 92)⟩,⟨(R u122 Z1340 122),Z2830,(R (R Z5737 u29 29) u93 93),(R u122 Z1340 122)⟩,⟨Z1870,(R Z3208 u128 128),Z1870,Z1870⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R u107 Z2276 107),(R (R (R Z4516 u29 29) u32 32) u93 93),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R u79 Z776 79) u111 111),(R u122 (R u113 Z2556 113) 122),(R (R (R Z5443 u22 22) u29 29) u93 93),(R (R u79 Z776 79) u111 111)⟩,⟨Z1519,(R u122 Z2979 122),(R Z5759 u32 32),Z1519⟩,⟨Z2017,Z3433,Z2017,Z2017⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u102 Z2087 102),Z3716,(R u65 Z27 65)⟩,⟨Z499,(R u45 Z2332 45),(R Z4960 u22 22),Z499⟩,⟨(R Z988 u87 87),Z2671,Z5633,(R Z988 u87 87)⟩,⟨(R (R Z1674 u92 92) u128 128),(R u107 Z3031 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R (R Z1674 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z115 65),(R u43 Z2222 43),Z3861,(R u65 Z115 65)⟩,⟨(R u107 (R u79 Z557 79) 107),(R (R Z2458 u16 16) u64 64),(R (R (R (R Z5091 u22 22) u29 29) u78 78) u93 93),(R u107 (R u79 Z557 79) 107)⟩,⟨(R u24 (R u23 Z1156 23) 24),(R u102 Z2774 102),(R (R (R (R Z5713 u29 29) u32 32) u56 56) u93 93),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R u43 Z1789 43),(R u109 Z3134 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z1789 43)⟩⟩,⟨⟨(R Z190 u72 72),(R u43 Z2248 43),(R (R (R Z4146 u29 29) u78 78) u93 93),(R Z190 u72 72)⟩,⟨(R u109 (R u79 Z657 79) 109),(R u113 Z2512 113),(R (R Z5174 u56 56) u78 78),(R u109 (R u79 Z657 79) 109)⟩,⟨Z1362,(R (R Z2888 u88 88) u128 128),(R (R Z5741 u29 29) u93 93),Z1362⟩,⟨Z1890,(R Z3235 u64 64),Z1890,Z1890⟩⟩,⟨⟨(R u79 Z344 79),(R u45 Z2301 45),(R (R Z4532 u29 29) u93 93),(R u79 Z344 79)⟩,⟨Z822,(R u113 Z2605 113),(R (R (R (R Z5460 u22 22) u29 29) u56 56) u93 93),Z822⟩,⟨Z1560,(R u122 Z2986 122),(R Z5788 u32 32),Z1560⟩,⟨Z2028,Z3454,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 (R u43 Z2103 43) 45),Z3759,(R u65 Z34 65)⟩,⟨(R Z507 u78 78),(R u45 Z2339 45),(R (R Z4991 u29 29) u93 93),(R Z507 u78 78)⟩,⟨(R (R Z1040 u88 88) u92 92),(R u113 Z2718 113),(R (R Z5657 u29 29) u93 93),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R u107 Z3042 107),Z7260,(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R u65 Z127 65),(R u107 Z2228 107),Z3874,(R u65 Z127 65)⟩,⟨(R Z587 u16 16),(R (R Z2482 u111 111) u128 128),(R (R (R Z5127 u29 29) u78 78) u93 93),(R Z587 u16 16)⟩,⟨(R Z1302 u93 93),Z2787,(R (R Z5719 u29 29) u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z1819 107),(R u109 Z3145 109),(R (R Z7704 u64 64) u128 128),(R u107 Z1819 107)⟩⟩,⟨⟨(R u65 Z231 65),(R u43 Z2252 43),(R (R (R Z4326 u22 22) u29 29) u93 93),(R u65 Z231 65)⟩,⟨(R Z694 u16 16),(R u113 Z2516 113),(R (R (R (R Z5316 u20 20) u22 22) u29 29) u93 93),(R Z694 u16 16)⟩,⟨(R Z1408 u92 92),(R u122 (R u113 Z2924 113) 122),(R (R Z5745 u29 29) u93 93),(R Z1408 u92 92)⟩,⟨(R u109 Z1930 109),(R (R Z3260 u111 111) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R u45 Z2309 45),(R (R (R Z4540 u29 29) u56 56) u93 93),(R (R u8 Z375 8) u16 16)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2617 113),(R Z5494 u22 22),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1569 u78 78) u93 93),(R u122 Z2991 122),(R (R Z6230 u64 64) u128 128),(R (R Z1569 u78 78) u93 93)⟩,⟨(R Z2044 u111 111),Z3613,(R Z2044 u111 111),(R Z2044 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u8 Z2058 8),Z3680,(R u65 Z19 65)⟩,⟨Z466,(R u109 Z2317 109),(R Z4586 u32 32),Z466⟩,⟨Z922,Z2663,(R (R Z5602 u29 29) u93 93),Z922⟩,⟨Z1605,(R u122 Z2997 122),(R (R Z6873 u64 64) u128 128),Z1605⟩⟩,⟨⟨(R u65 Z65 65),Z2177,Z3769,(R u65 Z65 65)⟩,⟨(R u43 Z522 43),(R u109 Z2361 109),(R (R Z5007 u29 29) u93 93),(R u43 Z522 43)⟩,⟨Z1138,Z2734,(R (R Z5662 u29 29) u93 93),Z1138⟩,⟨(R u102 Z1768 102),(R (R Z3075 u58 58) u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u102 Z1768 102)⟩⟩,⟨⟨Z175,(R u107 Z2239 107),Z3881,Z175⟩,⟨(R Z612 u92 92),(R u49 Z2505 49),(R (R (R Z5143 u29 29) u78 78) u93 93),(R Z612 u92 92)⟩,⟨Z1313,Z2819,(R (R Z5733 u29 29) u93 93),Z1313⟩,⟨Z1859,(R Z3182 u64 64),Z1859,Z1859⟩⟩,⟨⟨(R u8 Z249 8),(R u107 Z2273 107),(R (R (R Z4513 u29 29) u32 32) u93 93),(R u8 Z249 8)⟩,⟨(R (R u79 Z772 79) u111 111),(R u122 (R u113 Z2550 113) 122),(R (R (R Z5371 u20 20) u29 29) u93 93),(R (R u79 Z772 79) u111 111)⟩,⟨Z1417,(R u122 Z2975 122),(R (R Z5750 u29 29) u93 93),Z1417⟩,⟨(R u102 Z1993 102),Z3322,(R u102 Z1993 102),(R u102 Z1993 102)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2081,Z3710,(R u65 Z23 65)⟩,⟨Z477,(R u109 Z2327 109),(R Z4920 u78 78),Z477⟩,⟨Z936,Z2668,(R (R Z5606 u29 29) u93 93),Z936⟩,⟨Z1654,(R u43 Z3009 43),(R (R (R Z7136 u64 64) u92 92) u128 128),Z1654⟩⟩,⟨⟨(R u65 Z69 65),Z2203,Z3854,(R u65 Z69 65)⟩,⟨(R u107 Z548 107),(R u45 (R u43 Z2394 43) 45),(R (R Z5011 u29 29) u93 93),(R u107 Z548 107)⟩,⟨(R u24 (R u23 Z1149 23) 24),Z2771,(R (R (R Z5710 u29 29) u32 32) u93 93),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R u102 Z1775 102),(R u45 Z3108 45),(R (R Z7355 u16 16) u92 92),(R u102 Z1775 102)⟩⟩,⟨⟨Z182,(R u43 Z2245 43),Z3885,Z182⟩,⟨(R Z616 u92 92),(R u113 Z2509 113),(R (R (R Z5147 u29 29) u78 78) u93 93),(R Z616 u92 92)⟩,⟨(R u122 Z1342 122),(R Z2835 u87 87),(R (R Z5738 u29 29) u93 93),(R u122 Z1342 122)⟩,⟨Z1880,Z3211,Z1880,Z1880⟩⟩,⟨⟨Z300,(R u107 Z2277 107),(R (R Z4520 u29 29) u93 93),Z300⟩,⟨(R u79 Z809 79),(R u122 (R u113 Z2557 113) 122),(R (R (R (R Z5454 u22 22) u29 29) u32 32) u93 93),(R u79 Z809 79)⟩,⟨Z1538,(R u122 Z2983 122),(R Z5772 u32 32),Z1538⟩,⟨Z2018,Z3434,Z2018,Z2018⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u102 Z2089 102),Z3718,(R u65 Z28 65)⟩,⟨Z500,(R u45 Z2333 45),(R Z4961 u22 22),Z500⟩,⟨Z1018,Z2672,(R Z5643 u56 56),Z1018⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R u107 Z3033 107),(R (R Z7247 u64 64) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z117 65),(R u43 Z2223 43),Z3863,(R u65 Z117 65)⟩,⟨Z565,(R (R Z2459 u16 16) u64 64),(R (R Z5096 u22 22) u78 78),Z565⟩,⟨(R u24 (R u23 Z1157 23) 24),Z2775,(R (R (R Z5714 u29 29) u32 32) u93 93),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R u43 Z1804 43),(R u109 Z3137 109),(R Z7491 u92 92),(R u43 Z1804 43)⟩⟩,⟨⟨(R u65 Z225 65),(R u43 Z2249 43),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u65 Z225 65)⟩,⟨(R u109 (R u79 Z659 79) 109),(R u113 Z2513 113),(R (R Z5188 u56 56) u78 78),(R u109 (R u79 Z659 79) 109)⟩,⟨Z1371,(R (R Z2890 u88 88) u128 128),(R (R Z5742 u29 29) u93 93),Z1371⟩,⟨(R u109 (R u102 Z1918 102) 109),Z3248,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R u45 Z2305 45),(R (R Z4534 u29 29) u93 93),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z829 u72 72) u78 78),(R u113 Z2613 113),(R (R (R Z5461 u22 22) u29 29) u93 93),(R (R Z829 u72 72) u78 78)⟩,⟨Z1563,(R u122 Z2988 122),Z5800,Z1563⟩,⟨Z2029,Z3458,Z2029,Z2029⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 (R u107 Z2129 107) 109),Z3760,(R u1 Z45 1)⟩,⟨(R Z508 u78 78),(R u109 Z2356 109),(R (R (R Z5002 u29 29) u32 32) u93 93),(R Z508 u78 78)⟩,⟨(R (R Z1041 u88 88) u92 92),(R u113 Z2719 113),(R (R Z5658 u29 29) u93 93),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R u107 Z3044 107),(R (R Z7264 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨(R u65 Z130 65),(R u107 Z2229 107),Z3875,(R u65 Z130 65)⟩,⟨(R Z588 u16 16),(R Z2483 u111 111),(R Z5137 u78 78),(R Z588 u16 16)⟩,⟨(R Z1305 u93 93),(R u23 Z2807 23),(R (R Z5720 u29 29) u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z1827 107),Z3158,(R (R (R Z7740 u64 64) u92 92) u128 128),(R u107 Z1827 107)⟩⟩,⟨⟨(R u65 Z232 65),(R u107 Z2269 107),(R (R Z4426 u29 29) u93 93),(R u65 Z232 65)⟩,⟨(R Z695 u16 16),(R u113 Z2518 113),(R (R (R (R Z5363 u20 20) u29 29) u32 32) u93 93),(R Z695 u16 16)⟩,⟨(R Z1409 u92 92),(R u122 (R u113 Z2928 113) 122),(R (R Z5746 u29 29) u93 93),(R Z1409 u92 92)⟩,⟨(R u109 Z1931 109),(R (R Z3261 u111 111) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩⟩,⟨⟨(R u65 Z437 65),(R u45 Z2310 45),(R (R Z4544 u29 29) u93 93),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2628,(R (R Z5587 u29 29) u93 93),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1570 u78 78) u93 93),(R u122 Z2992 122),(R (R Z6769 u16 16) u92 92),(R (R Z1570 u78 78) u93 93)⟩,⟨(R Z2048 u111 111),Z3620,(R Z2048 u111 111),(R Z2048 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u8 Z2067 8),Z3683,(R u65 Z20 65)⟩,⟨Z471,(R u109 Z2324 109),Z4666,Z471⟩,⟨Z927,Z2664,(R (R Z5603 u29 29) u93 93),Z927⟩,⟨(R u79 Z1608 79),(R u122 Z2998 122),(R (R Z6922 u16 16) u92 92),(R u79 Z1608 79)⟩⟩,⟨⟨(R u65 Z66 65),(R Z2178 u58 58),Z3810,(R u65 Z66 65)⟩,⟨(R u43 Z532 43),(R u109 (R u102 Z2363 102) 109),(R (R (R Z5008 u29 29) u56 56) u93 93),(R u43 Z532 43)⟩,⟨(R Z1142 u88 88),(R (R (R Z2757 u22 22) u38 38) u56 56),(R Z5670 u32 32),(R Z1142 u88 88)⟩,⟨(R u102 Z1769 102),(R Z3077 u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u102 Z1769 102)⟩⟩,⟨⟨Z176,(R u107 Z2240 107),Z3882,Z176⟩,⟨Z613,(R u113 Z2506 113),(R (R (R (R Z5144 u29 29) u56 56) u78 78) u93 93),Z613⟩,⟨Z1315,Z2821,(R (R (R Z5734 u29 29) u56 56) u93 93),Z1315⟩,⟨Z1862,(R Z3183 u58 58),Z1862,Z1862⟩⟩,⟨⟨(R u102 Z283 102),(R u107 Z2274 107),(R (R (R Z4514 u29 29) u32 32) u93 93),(R u102 Z283 102)⟩,⟨(R (R u79 Z773 79) u111 111),(R u113 Z2551 113),(R (R (R Z5432 u22 22) u29 29) u93 93),(R (R u79 Z773 79) u111 111)⟩,⟨Z1423,(R u122 Z2976 122),(R (R Z5751 u29 29) u93 93),Z1423⟩,⟨(R u102 Z1994 102),Z3395,(R u102 Z1994 102),(R u102 Z1994 102)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2083,Z3713,(R u65 Z25 65)⟩,⟨Z478,(R (R u109 Z2328 109) u111 111),(R (R (R Z4941 u20 20) u29 29) u93 93),Z478⟩,⟨Z971,Z2669,(R (R Z5607 u29 29) u93 93),Z971⟩,⟨(R (R Z1672 u88 88) u92 92),(R u43 Z3018 43),(R (R Z7162 u64 64) u128 128),(R (R Z1672 u88 88) u92 92)⟩⟩,⟨⟨(R u65 Z70 65),(R u43 Z2213 43),Z3859,(R u65 Z70 65)⟩,⟨(R u107 (R u79 Z551 79) 107),Z2435,(R (R (R (R Z5077 u20 20) u29 29) u78 78) u93 93),(R u107 (R u79 Z551 79) 107)⟩,⟨(R u24 (R u23 Z1150 23) 24),(R u102 Z2772 102),(R (R (R Z5711 u29 29) u32 32) u93 93),(R u24 (R u23 Z1150 23) 24)⟩,⟨Z1781,(R u45 Z3111 45),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z1781⟩⟩,⟨⟨Z187,(R u43 Z2246 43),(R (R Z4078 u29 29) u93 93),Z187⟩,⟨(R Z617 u92 92),(R u113 Z2510 113),(R (R Z5148 u32 32) u78 78),(R Z617 u92 92)⟩,⟨(R u122 Z1352 122),(R Z2836 u87 87),(R (R (R Z5739 u29 29) u56 56) u93 93),(R u122 Z1352 122)⟩,⟨Z1884,(R Z3232 u64 64),Z1884,Z1884⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R u107 Z2278 107),(R (R Z4528 u29 29) u93 93),(R u23 (R u8 Z310 8) 23)⟩,⟨(R u79 Z810 79),(R u113 Z2558 113),(R (R (R Z5458 u22 22) u29 29) u93 93),(R u79 Z810 79)⟩,⟨Z1556,(R u122 Z2984 122),(R Z5778 u32 32),Z1556⟩,⟨Z2020,Z3437,Z2020,Z2020⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2092,Z3719,(R u65 Z30 65)⟩,⟨Z501,(R u45 Z2335 45),(R (R Z4962 u22 22) u56 56),Z501⟩,⟨(R (R Z1036 u88 88) u92 92),Z2674,Z5646,(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R u107 Z3035 107),(R (R (R Z7256 u64 64) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z118 65),(R u43 Z2224 43),Z3866,(R u65 Z118 65)⟩,⟨Z568,(R (R Z2460 u16 16) u64 64),(R (R (R Z5116 u29 29) u78 78) u93 93),Z568⟩,⟨Z1284,(R u102 Z2776 102),(R (R (R Z5715 u29 29) u32 32) u93 93),Z1284⟩,⟨(R u107 Z1815 107),(R u109 Z3139 109),(R Z7578 u92 92),(R u107 Z1815 107)⟩⟩,⟨⟨(R u65 Z226 65),(R u43 Z2250 43),(R (R (R Z4270 u20 20) u29 29) u93 93),(R u65 Z226 65)⟩,⟨(R Z692 u16 16),(R u113 Z2514 113),(R (R Z5189 u56 56) u78 78),(R Z692 u16 16)⟩,⟨Z1385,(R (R Z2892 u88 88) u128 128),(R (R (R Z5743 u29 29) u56 56) u93 93),Z1385⟩,⟨(R u109 (R u102 Z1924 102) 109),Z3252,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R u45 Z2306 45),(R (R Z4536 u29 29) u93 93),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u113 Z2614 113),(R (R (R Z5462 u22 22) u29 29) u93 93),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1566 u78 78) u93 93),(R u122 Z2989 122),(R Z5811 u56 56),(R (R Z1566 u78 78) u93 93)⟩,⟨Z2041,Z3496,Z2041,Z2041⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 (R u107 Z2139 107) 109),Z3762,(R u65 Z62 65)⟩,⟨(R Z510 u78 78),(R u109 (R u102 Z2357 102) 109),(R (R Z5003 u29 29) u93 93),(R Z510 u78 78)⟩,⟨(R (R Z1090 u87 87) u93 93),(R u113 Z2720 113),(R (R (R Z5659 u29 29) u56 56) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z3047,(R (R Z7297 u16 16) u92 92),(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨Z139,(R u107 Z2230 107),Z3876,Z139⟩,⟨(R Z590 u16 16),(R (R Z2484 u111 111) u128 128),(R (R (R (R Z5138 u29 29) u32 32) u78 78) u93 93),(R Z590 u16 16)⟩,⟨Z1308,Z2815,(R (R (R Z5721 u29 29) u56 56) u93 93),Z1308⟩,⟨(R u107 Z1828 107),(R (R Z3179 u58 58) u64 64),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u107 Z1828 107)⟩⟩,⟨⟨(R u65 Z237 65),(R u107 Z2270 107),(R (R Z4428 u29 29) u93 93),(R u65 Z237 65)⟩,⟨(R Z697 u16 16),(R u113 Z2521 113),(R (R (R Z5367 u20 20) u29 29) u93 93),(R Z697 u16 16)⟩,⟨(R Z1410 u92 92),(R u113 Z2934 113),(R (R (R Z5747 u29 29) u56 56) u93 93),(R Z1410 u92 92)⟩,⟨(R u102 Z1990 102),(R (R Z3262 u111 111) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩⟩,⟨⟨(R u65 Z440 65),(R u45 Z2311 45),(R (R Z4546 u29 29) u93 93),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2636,(R (R (R Z5598 u29 29) u32 32) u93 93),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1572,(R u122 Z2993 122),(R Z6773 u16 16),Z1572⟩,⟨Z2049,Z3641,Z2049,Z2049⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u102 Z2077 102),Z3707,(R u65 Z21 65)⟩,⟨Z472,(R u109 Z2325 109),(R (R (R Z4910 u29 29) u78 78) u93 93),Z472⟩,⟨Z933,Z2665,(R (R (R Z5604 u29 29) u56 56) u93 93),Z933⟩,⟨(R u79 Z1617 79),Z2999,(R Z6926 u16 16),(R u79 Z1617 79)⟩⟩,⟨⟨(R u65 Z67 65),(R u122 Z2200 122),Z3813,(R u65 Z67 65)⟩,⟨(R u107 (R u79 Z545 79) 107),(R u45 (R u43 Z2383 43) 45),(R (R Z5009 u29 29) u93 93),(R u107 (R u79 Z545 79) 107)⟩,⟨(R Z1143 u88 88),Z2762,Z5699,(R Z1143 u88 88)⟩,⟨Z1771,(R (R Z3103 u92 92) u128 128),(R (R Z7343 u16 16) u92 92),Z1771⟩⟩,⟨⟨Z177,(R (R u107 Z2241 107) u111 111),Z3883,Z177⟩,⟨(R Z614 u92 92),(R u113 Z2507 113),(R (R (R Z5145 u29 29) u78 78) u93 93),(R Z614 u92 92)⟩,⟨Z1319,Z2827,(R (R Z5736 u29 29) u93 93),Z1319⟩,⟨Z1869,(R (R Z3184 u58 58) u64 64),Z1869,Z1869⟩⟩,⟨⟨(R u102 Z292 102),(R u107 Z2275 107),(R (R (R Z4515 u29 29) u32 32) u93 93),(R u102 Z292 102)⟩,⟨(R (R u79 Z775 79) u111 111),(R u122 (R u113 Z2553 113) 122),(R Z5437 u22 22),(R (R u79 Z775 79) u111 111)⟩,⟨Z1429,(R u122 Z2978 122),(R (R Z5752 u29 29) u93 93),Z1429⟩,⟨(R u102 Z1995 102),Z3432,(R u102 Z1995 102),(R u102 Z1995 102)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u102 Z2086 102),Z3715,(R u65 Z26 65)⟩,⟨Z489,(R u45 Z2330 45),(R (R (R Z4955 u22 22) u29 29) u93 93),Z489⟩,⟨(R Z985 u87 87),Z2670,(R Z5616 u32 32),(R Z985 u87 87)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R u107 Z3028 107),(R (R Z7178 u16 16) u92 92),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z71 65),(R u43 Z2214 43),Z3860,(R u65 Z71 65)⟩,⟨(R u107 (R u79 Z556 79) 107),(R Z2457 u16 16),(R (R Z5089 u22 22) u78 78),(R u107 (R u79 Z556 79) 107)⟩,⟨(R u24 (R u23 Z1155 23) 24),Z2773,(R (R (R Z5712 u29 29) u32 32) u93 93),(R u24 (R u23 Z1155 23) 24)⟩,⟨Z1784,(R u45 Z3113 45),(R (R (R Z7369 u16 16) u64 64) u128 128),Z1784⟩⟩,⟨⟨(R Z189 u72 72),(R u43 Z2247 43),(R (R Z4080 u29 29) u93 93),(R Z189 u72 72)⟩,⟨Z618,(R u113 Z2511 113),(R (R Z5150 u32 32) u78 78),Z618⟩,⟨(R Z1354 u92 92),(R Z2839 u87 87),(R (R Z5740 u29 29) u93 93),(R Z1354 u92 92)⟩,⟨Z1885,(R Z3234 u64 64),Z1885,Z1885⟩⟩,⟨⟨(R u79 Z341 79),(R u45 Z2300 45),(R (R Z4530 u29 29) u93 93),(R u79 Z341 79)⟩,⟨(R u79 Z813 79),(R u113 Z2602 113),(R (R (R Z5459 u22 22) u29 29) u93 93),(R u79 Z813 79)⟩,⟨Z1558,(R u122 Z2985 122),(R Z5787 u32 32),Z1558⟩,⟨Z2021,Z3452,Z2021,Z2021⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2100 u72 72),Z3758,(R u65 Z32 65)⟩,⟨(R Z506 u78 78),(R u45 Z2336 45),(R (R Z4980 u29 29) u93 93),(R Z506 u78 78)⟩,⟨(R (R Z1037 u88 88) u92 92),Z2675,(R (R (R Z5653 u29 29) u32 32) u93 93),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R u107 Z3037 107),Z7258,(R u49 (R u1 Z1688 1) 49)⟩⟩,⟨⟨(R u65 Z126 65),(R u43 Z2225 43),Z3873,(R u65 Z126 65)⟩,⟨(R Z586 u16 16),Z2479,(R Z5126 u78 78),(R Z586 u16 16)⟩,⟨(R Z1301 u93 93),(R u102 Z2780 102),(R (R (R Z5716 u29 29) u32 32) u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z1818 107),(R u109 Z3143 109),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u107 Z1818 107)⟩⟩,⟨⟨(R u65 Z227 65),(R u43 Z2251 43),(R (R (R Z4272 u20 20) u29 29) u93 93),(R u65 Z227 65)⟩,⟨(R Z693 u16 16),(R u113 Z2515 113),(R Z5191 u78 78),(R Z693 u16 16)⟩,⟨(R Z1407 u92 92),(R u122 (R u113 Z2921 113) 122),(R (R Z5744 u29 29) u93 93),(R Z1407 u92 92)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z3258 u111 111) u128 128),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R u45 Z2308 45),(R (R (R Z4538 u29 29) u56 56) u93 93),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2616 113),(R (R (R Z5463 u22 22) u29 29) u93 93),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1568 u78 78) u93 93),(R u122 Z2990 122),(R Z5848 u56 56),(R (R Z1568 u78 78) u93 93)⟩,⟨(R Z2043 u111 111),Z3575,(R Z2043 u111 111),(R Z2043 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 (R u107 Z2141 107) 109),Z3763,(R u65 Z63 65)⟩,⟨(R Z511 u78 78),(R u109 Z2358 109),(R (R Z5005 u29 29) u93 93),(R Z511 u78 78)⟩,⟨(R (R Z1094 u87 87) u93 93),(R u113 Z2726 113),(R (R Z5660 u29 29) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1731,Z3052,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1731⟩⟩,⟨⟨Z141,(R u107 Z2233 107),Z3878,Z141⟩,⟨(R Z591 u16 16),(R (R Z2485 u111 111) u128 128),(R (R (R Z5139 u29 29) u78 78) u93 93),(R Z591 u16 16)⟩,⟨Z1309,Z2816,(R (R Z5723 u29 29) u93 93),Z1309⟩,⟨Z1833,(R (R Z3180 u58 58) u64 64),Z1833,Z1833⟩⟩,⟨⟨(R u65 Z239 65),(R u107 Z2271 107),(R (R Z4470 u29 29) u93 93),(R u65 Z239 65)⟩,⟨(R u79 Z753 79),(R u49 Z2523 49),(R (R (R Z5368 u20 20) u29 29) u93 93),(R u79 Z753 79)⟩,⟨(R Z1411 u92 92),(R u113 Z2937 113),(R (R (R Z5748 u29 29) u56 56) u93 93),(R Z1411 u92 92)⟩,⟨(R u102 Z1991 102),(R Z3263 u111 111),(R u102 Z1991 102),(R u102 Z1991 102)⟩⟩,⟨⟨Z455,(R u109 Z2315 109),(R (R Z4548 u29 29) u93 93),Z455⟩,⟨(R (R Z906 u20 20) u22 22),Z2659,(R (R Z5599 u29 29) u93 93),(R (R Z906 u20 20) u22 22)⟩,⟨(R u23 Z1590 23),(R u122 Z2994 122),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u23 Z1590 23)⟩,⟨Z2054,Z3653,Z2054,Z2054⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12082 ok12082)
