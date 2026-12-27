import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s35121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 57349) (lf 57349)) (node (lf 8191210140627843104918) (lf 1135020364117164060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912455614661) (lf 7010555458514021908492) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 134152230699056) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605869320014209030) (lf 3539285) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11342766217) (lf 139654083887216) (lf 11342766217) (lf 11342766217)) (node (lf 53331750412361) (lf 10738630676) (lf 53331750412361) (lf 53331750412361)) (lf 139104127639725)) (node (node (lf 13892706443) (lf 107212987154460) (lf 13892706443) (lf 13892706443)) (node (lf 12819194023) (lf 15839518828) (lf 12819194023) (lf 12819194023)) (node (lf 1827033) (lf 855781796473192498) (lf 1827033) (lf 1827033)) (lf 1085497268139327664)) (node (node (lf 99516071190661) (lf 98965710602256) (lf 99516071190661) (lf 99516071190661)) (node (lf 16443154581) (lf 882808890184990728) (lf 16443154581) (lf 16443154581)) (node (lf 15101305045) (lf 129753378816036) (lf 15101305045) (lf 15101305045)) (lf 1711436586065690716))) (node (node (node (lf 1335443) (lf 3326247) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 138549069316126) (lf 352291) (lf 352291)) (node (lf 8560262142083443769540) (lf 1098981672567603212) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 12752224318) (lf 1908841) (lf 1908841))) (node (node (lf 7379454313395251101828) (lf 3539297) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234443) (lf 116011094343692) (lf 11611234443) (lf 11611234443)) (node (lf 132505178595529) (lf 1098981673104474132) (lf 132505178595529) (lf 132505178595529)) (lf 13503584177088541573222)) (node (node (lf 10035389073414974177288) (lf 13087522846) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 26941055115281) (lf 846754804398145544) (lf 26941055115281) (lf 26941055115281)) (node (lf 6510288921) (lf 1062963872007028816) (lf 6510288921) (lf 6510288921)) (lf 13724936101521842143284)) (node (node (lf 10268893319) (lf 10200776728) (lf 10268893319) (lf 10268893319)) (node (lf 1414197357364789274) (lf 129751499767816) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1585320401457348688) (lf 8560145025396877279270) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14093884496544365527102))) (node (node (node (lf 11074084997) (lf 3522871) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 113261241024556) (lf 99517413499013) (lf 99517413499013)) (node (lf 7315480589) (lf 792721504877281294) (lf 7315480589) (lf 7315480589)) (node (lf 15638241449) (lf 15973449838) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624500363) (lf 3482023) (lf 13624500363) (lf 13624500363)) (node (lf 97318390292621) (lf 122608164306980) (lf 97318390292621) (lf 97318390292621)) (node (lf 680003) (lf 855774099891798052) (lf 680003) (lf 680003)) (lf 16040911055)) (node (node (lf 97317584773261) (lf 14228414548) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318390276241) (lf 855771899257929736) (lf 97318390276241) (lf 97318390276241)) (node (lf 1007699) (lf 846770199440212004) (lf 1007699) (lf 1007699)) (lf 134705544077493)) (node (node (lf 10268876937) (lf 756691601501437980) (lf 10268876937) (lf 10268876937)) (node (lf 565315) (lf 7674512144379207122956) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 107763548586026) (lf 1990885) (lf 1990885)) (lf 3178761))) (node (node (node (lf 11208351879) (lf 3490121) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 131954818023496) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929432590) (lf 882808890587643918) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 8707908152260916215888) (lf 15906726059) (lf 15906726059))) (node (node (lf 94567664820356) (lf 3506557) (lf 94567664820356) (lf 94567664820356)) (node (lf 6936768500368374268044) (lf 950373882530496562) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117540287063797563540) (lf 882798996190953514) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13577312605488510795824)) (node (node (lf 12013707411) (lf 83572547584016) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 8560036922513145774088) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728667) (lf 1062952877159186468) (lf 1728667) (lf 1728667)) (lf 2056315)) (node (node (lf 1279072873654468628) (lf 1080958476085461020) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 5302198343) (lf 7010501415318493364236) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 8781505959779352690736) (lf 7852597349) (lf 7852597349)) (lf 3440913)))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 88521357598865) (lf 1144037459110920220) (lf 88521357598865) (lf 88521357598865)) (node (lf 114912455614601) (lf 8781442889593360089100) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 1098981675117740082) (lf 7047274535) (lf 7047274535))) (node (node (lf 110510650499207) (lf 3359067) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121808009) (lf 8855446071655795523656) (lf 97318121808009) (lf 97318121808009)) (node (lf 62127843434513) (lf 8560036929110215540756) (lf 62127843434513) (lf 62127843434513)) (lf 139104127590573)) (node (node (lf 7600770206283894702214) (lf 286748) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16040583339) (lf 720652915320127496) (lf 16040583339) (lf 16040583339)) (node (lf 2023635) (lf 107764757299268) (lf 2023635) (lf 2023635)) (lf 16846332147)) (node (node (lf 810731505810817156) (lf 123154966773776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 12617580552) (lf 134702322458773) (lf 134702322458773)) (node (lf 794719) (lf 7010555472807673069606) (lf 794719) (lf 794719)) (lf 139104664527069))) (node (node (node (lf 872488965) (lf 3309867) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 109962437656616) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769480) (lf 9002866868873060663308) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 13154877508) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1138699) (lf 3211625) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 116009483894820) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595473) (lf 9002866873271107174420) (lf 132505178595473) (lf 132505178595473)) (lf 132507192090831)) (node (node (lf 88520417992845) (lf 13087604776) (lf 88520417992845) (lf 88520417992845)) (node (lf 1369121227708629008) (lf 6124985639985762959368) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1777877) (lf 15570567272) (lf 1777877) (lf 1777877)) (lf 139104664576213)) (node (node (lf 1253401) (lf 92369177608216) (lf 1253401) (lf 1253401)) (node (lf 12685050028) (lf 6124958620587021942796) (lf 12685050028) (lf 12685050028)) (node (lf 1013431976714764496) (lf 114360350015526) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 140204578824383))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 138550008840236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7315431437) (lf 6125057700878335901710) (lf 7315431437) (lf 7315431437)) (node (lf 132506789159081) (lf 9002893917958615629886) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 24740957921293) (lf 3195253) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125925) (lf 14161313828) (lf 130303739125925) (lf 130303739125925)) (node (lf 1990867) (lf 1062939682751217700) (lf 1990867) (lf 1990867)) (lf 62129856946281)) (node (node (lf 114909770817673) (lf 15033983072) (lf 114909770817673) (lf 114909770817673)) (node (lf 1080961228892078224) (lf 10738532360) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1007643) (lf 7674638258362913259556) (lf 1007643) (lf 1007643)) (lf 1040503)) (node (node (lf 14563942553) (lf 954849988058529820) (lf 14563942553) (lf 14563942553)) (node (lf 1663171) (lf 765699906978791436) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 7010564485504485965872) (lf 1990887) (lf 1990887)) (lf 3326217))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 123159127523406) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967695) (lf 12617629710) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 129756331606096) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961593089371192508422) (lf 3408255) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8707709974640019669132) (lf 1540179) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 729171) (lf 11409817642) (lf 729171) (lf 729171)) (lf 132507192107185)) (node (node (lf 1220629) (lf 774698303697944592) (lf 1220629) (lf 1220629)) (node (lf 12685058227) (lf 7010555456314998652936) (lf 12685058227) (lf 12685058227)) (node (lf 9224371956932425629850) (lf 7231979450987862016036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1040507)) (node (node (lf 1302559) (lf 13825064988) (lf 1302559) (lf 1302559)) (node (lf 15503843527) (lf 8707601870102859120652) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 8560172052492199690288) (lf 7315693637) (lf 7315693637)) (lf 3293461)))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (node (lf 88521290481808) (lf 92369580261406) (lf 88521290481808) (lf 88521290481808)) (node (lf 114912455598217) (lf 7010564465713276665868) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 104465550524466) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499205) (lf 3539291) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447385737) (lf 1004392885984198664) (lf 128104447385737) (lf 128104447385737)) (node (lf 7584096337) (lf 7010555462912068419604) (lf 7584096337) (lf 7584096337)) (lf 1135039063399415980)) (node (node (lf 44531361898509) (lf 109964249595932) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040386703) (lf 7010393326728413020168) (lf 16040386703) (lf 16040386703)) (node (lf 2023623) (lf 134153036365940) (lf 2023623) (lf 2023623)) (lf 9224480056519836713138)) (node (node (lf 954862087049461892) (lf 7600959357463881646096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1396180759831953430) (lf 9002866866674037407752) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 1843423) (lf 96768163708966) (lf 1843423) (lf 1843423)) (lf 1139548161054703804))) (node (node (node (lf 1409392645) (lf 3211569) (lf 1409392645) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 131952670539816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 614411) (lf 8707800028486463782924) (lf 614411) (lf 614411)) (node (lf 16175145191) (lf 13960183888) (lf 16175145191) (lf 16175145191))) (node (node (lf 2885902347) (lf 3195245) (lf 2885902347) (lf 2885902347)) (node (lf 59926403964965) (lf 122609506451536) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353681) (lf 127553281785876) (lf 132506252353681) (lf 132506252353681)) (lf 140203907735759)) (node (node (lf 97316511015049) (lf 13087703092) (lf 97316511015049) (lf 97316511015049)) (node (lf 1369155862660448272) (lf 8559955857719852957704) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 15101272217) (lf 15973220462) (lf 15101272217) (lf 15101272217)) (lf 16980549845)) (node (node (lf 10330573011789929414664) (lf 109961363914776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138551150149804) (lf 7674485122781442850828) (lf 138551150149804) (lf 138551150149804)) (node (lf 1013431976446263456) (lf 855787294702420010) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1148553160883421374))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 116560312827956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124504285802479628) (lf 8781388847497343172622) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7449976939) (lf 114361960628286) (lf 7449976939) (lf 7449976939))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 792726998475997226) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632900) (lf 792724804620124198) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129856913457)) (node (node (lf 7674566190327676371080) (lf 16912769148) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 133602810945683) (lf 7010501413119470108680) (lf 133602810945683) (lf 133602810945683)) (node (lf 1810635) (lf 96768029491236) (lf 1810635) (lf 1810635)) (lf 17114783987)) (node (node (lf 2080612379) (lf 1144001175226662940) (lf 2080612379) (lf 2080612379)) (node (lf 125908377215173) (lf 882793497290637324) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 1044938479454978096) (lf 1925315) (lf 1925315)) (lf 3293453))) (node (node (node (lf 22541666230281) (lf 3440975) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128457) (lf 123159530176596) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297806) (lf 8781695092272004923406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389501035) (lf 129757942218856) (lf 8389501035) (lf 8389501035))) (node (node (lf 9731956875) (lf 3539327) (lf 9731956875) (lf 9731956875)) (node (lf 11879669903) (lf 1044951124778221630) (lf 11879669903) (lf 11879669903)) (node (lf 680007) (lf 882802294725836848) (lf 680007) (lf 680007)) (lf 132507057856689)) (node (node (lf 46731190542357) (lf 1080943082922541072) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996995749) (lf 8781442887394336833544) (lf 103915996995749) (lf 103915996995749)) (node (lf 8389402717) (lf 9002866882067200196644) (lf 8389402717) (lf 8389402717)) (lf 17114816755)) (node (node (lf 10551960982613777367054) (lf 16912449564) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729796874309) (lf 7010510422517748121612) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 8781587024572645507120) (lf 6778560549) (lf 6778560549)) (lf 3490073)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 1008894837821472912) (lf 113260301500446) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107668971721) (lf 936852085981970444) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 882809993186279486) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261177481) (lf 3440993) (lf 110512261177481) (lf 110512261177481)) (node (lf 15637749897) (lf 1044957718224109576) (lf 15637749897) (lf 15637749897)) (node (lf 53331750363153) (lf 97866467393556) (lf 53331750363153) (lf 53331750363153)) (lf 69826572574823)) (node (node (lf 26939175837705) (lf 131954482479132) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071953479747289230) (lf 720654014831771656) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 6510288981) (lf 1044942876427747396) (lf 6510288981) (lf 6510288981)) (lf 68727329300565)) (node (node (lf 204823) (lf 8265069165716397735952) (lf 204823) (lf 204823)) (node (lf 1384601) (lf 8560226073697495678984) (lf 1384601) (lf 1384601)) (node (lf 1843297) (lf 1044938478783889446) (lf 1843297) (lf 1843297)) (lf 1139544861982818492))) (node (node (node (lf 4630683653) (lf 3424565) (lf 4630683653) (lf 4630683653)) (node (lf 99517413531813) (lf 8855337967672552390696) (lf 99517413531813) (lf 99517413531813)) (node (lf 7315529803) (lf 129751768203276) (lf 7315529803) (lf 7315529803)) (node (lf 128108608430249) (lf 15570796648) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476770955) (lf 3342703) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416781) (lf 792723699941113892) (lf 59926672416781) (lf 59926672416781)) (node (lf 1080987069898670224) (lf 747687708834709540) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 17114718443)) (node (node (lf 114910844559503) (lf 13423108168) (lf 114910844559503) (lf 114910844559503)) (node (lf 16174686381) (lf 747685508200841224) (lf 16174686381) (lf 16174686381)) (node (lf 761931) (lf 7010510435711887654948) (lf 761931) (lf 761931)) (lf 16443416757)) (node (node (lf 88520954929289) (lf 131951596797976) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523341855) (lf 6493920523659648335884) (lf 8523341855) (lf 8523341855)) (node (lf 942183) (lf 1062952877561839658) (lf 942183) (lf 942183)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 3375433) (lf 10134560903) (lf 10134560903)) (node (lf 15503532199) (lf 139650057355316) (lf 15503532199) (lf 15503532199)) (node (lf 61028331806735) (lf 846773496498749454) (lf 61028331806735) (lf 61028331806735)) (node (lf 7181262891) (lf 8707800059272789360708) (lf 7181262891) (lf 7181262891))) (node (node (lf 79174300680324) (lf 3391869) (lf 79174300680324) (lf 79174300680324)) (node (lf 103915460010125) (lf 1044957720908464176) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330671253) (lf 1062940782262845478) (lf 121510330671253) (lf 121510330671253)) (lf 62129722499121)) (node (node (lf 7674638256168252833928) (lf 927851487487967304) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1089970077883973778) (lf 90169080578056) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2056415) (lf 855787294299766820) (lf 2056415) (lf 2056415)) (lf 2007273)) (node (node (lf 10671579275) (lf 1134999473395925020) (lf 10671579275) (lf 10671579275)) (node (lf 1026930679425286276) (lf 1098966279404814348) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1597603) (lf 12617908272) (lf 1597603) (lf 1597603)) (lf 3293455))) (node (node (node (lf 79790579942186610048679940) (lf 3391829) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 131956428636256) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465225) (lf 103364831641620) (lf 5436465225) (lf 5436465225)) (node (lf 8389500973) (lf 134156257230956) (lf 8389500973) (lf 8389500973))) (node (node (lf 10671497359) (lf 10939924496) (lf 10671497359) (lf 10671497359)) (node (lf 16040468647) (lf 1098994321514725456) (lf 16040468647) (lf 16040468647)) (node (lf 581655) (lf 1071953479075741744) (lf 581655) (lf 581655)) (lf 1085498367919587504)) (node (node (lf 83418980840616371454885892) (lf 92368640737296) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12685058197) (lf 8560090965708674318344) (lf 12685058197) (lf 12685058197)) (node (lf 6241820701) (lf 8560226089090658467876) (lf 6241820701) (lf 6241820701)) (lf 68727732084845)) (node (node (lf 105014166282391) (lf 1080973869248479260) (lf 105014166282391) (lf 105014166282391)) (node (lf 99135754527527676485877828) (lf 7010528436916257636364) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 127555160834096) (lf 15638241445) (lf 15638241445)) (lf 3440925))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 90117) (lf 90117)) (node (lf 8191210140627843104910) (lf 1135023662652096540) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147973) (lf 7231916387398939181068) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 855787295239290930) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760605869320014209028) (lf 3359063) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15637749927) (lf 139654889193596) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434569) (lf 846766899831537684) (lf 62127843434569) (lf 62127843434569)) (lf 139104396091621)) (node (node (lf 10671480967) (lf 107213658325020) (lf 10671480967) (lf 10671480967)) (node (lf 11476983951) (lf 15973736558) (lf 11476983951) (lf 11476983951)) (node (lf 1777863) (lf 936846589766008882) (lf 1777863) (lf 1777863)) (lf 7852679219)) (node (node (lf 117108257235077) (lf 109960827043856) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996881045) (lf 936852085713534984) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980386013) (lf 134151425392676) (lf 16980386013) (lf 16980386013)) (lf 1711436585663037532))) (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 139648580960286) (lf 417827) (lf 417827)) (node (lf 7969930299079227113608) (lf 12617613324) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 936856487249707076) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379454317793297612932) (lf 3195235) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772000427) (lf 950363984375562252) (lf 15772000427) (lf 15772000427)) (node (lf 114912858284177) (lf 12617678868) (lf 114912858284177) (lf 114912858284177)) (lf 13503521126143666995278)) (node (node (lf 10035389090457605750796) (lf 954870333990141982) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 62125695672361) (lf 7010402333927667777544) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973286937) (lf 13959954512) (lf 5973286937) (lf 5973286937)) (lf 16980549875)) (node (node (lf 10671546515) (lf 900803493189877784) (lf 10671546515) (lf 10671546515)) (node (lf 1414197357364723738) (lf 134149546344456) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1585320401457315920) (lf 8707718977986822127654) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14093884494345342271550))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 116559775957036) (lf 125906229502117) (lf 125906229502117)) (node (lf 7315529797) (lf 936836692953399310) (lf 7315529797) (lf 7315529797)) (node (lf 128108474212521) (lf 16376103028) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577771) (lf 950373881590972452) (lf 130304007577771) (lf 130304007577771)) (node (lf 942163) (lf 882795697656070180) (lf 942163) (lf 942163)) (lf 17114718415)) (node (node (lf 114909770817677) (lf 14227767363) (lf 114909770817677) (lf 114909770817677)) (node (lf 132503030833321) (lf 936836692550746120) (lf 132503030833321) (lf 132503030833321)) (node (lf 679963) (lf 7010528450110397169700) (lf 679963) (lf 679963)) (lf 9298262528114529304756)) (node (node (lf 14563877013) (lf 10603446300) (lf 14563877013) (lf 14563877013)) (node (lf 614467) (lf 81373255860236) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 129753781469226) (lf 1876163) (lf 1876163)) (lf 3211529))) (node (node (node (lf 13355835527) (lf 3539273) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 138551887888456) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300615) (lf 936852086116188174) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846282987) (lf 8781695128555888640080) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 14161428530) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834406036) (lf 1044928582776586282) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13577312604388730732592)) (node (node (lf 12013723795) (lf 7822104113566684741648) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412501) (lf 91268592222216) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056395) (lf 1071960076413943844) (lf 2056395) (lf 2056395)) (lf 8523849851)) (node (node (lf 1279072873654468620) (lf 12080021532) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13893181639) (lf 7231862344203410636812) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 9002866888664269963312) (lf 7047258181) (lf 7047258181)) (lf 3457297)))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 1138821) (lf 1138821)) (node (lf 123705863954585) (lf 1135039055815114780) (lf 123705863954585) (lf 123705863954585)) (node (lf 128106595147913) (lf 9002803818478277361676) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 12617924658) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370119) (lf 3391835) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289445) (lf 8265096221399022469198) (lf 128104984289445) (lf 128104984289445)) (node (lf 6510223433) (lf 846770198366470164) (lf 6510223433) (lf 6510223433)) (lf 1135039063399416036)) (node (node (lf 1187857) (lf 1335324) (lf 1187857) (lf 1187857)) (node (lf 16040419471) (lf 6051162634893771505672) (lf 16040419471) (lf 16040419471)) (node (lf 1728663) (lf 114361827065936) (lf 1728663) (lf 1728663)) (lf 16443662515)) (node (node (lf 954846693886673028) (lf 131951059927056) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857884217955877012) (lf 7231979435594699227144) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778319) (lf 7674638259462424887334) (lf 778319) (lf 778319)) (lf 139104664527037))) (node (node (node (lf 1409359877) (lf 3326251) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 113260972589096) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443753096) (lf 104463000387596) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282128667113555558440) (lf 1044949475376562256) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1006739467) (lf 3228009) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131661) (lf 12617777235) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353737) (lf 104463537258516) (lf 132506252353737) (lf 132506252353737)) (lf 16175194347)) (node (node (lf 97316511015053) (lf 11544059948) (lf 97316511015053) (lf 97316511015053)) (node (lf 1369155862660481064) (lf 846758102933078024) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 14564368537) (lf 1071986464424575084) (lf 14564368537) (lf 14564368537)) (lf 139104664576181)) (node (node (lf 1261021641035644936) (lf 7822176175558769311768) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16912982196) (lf 6493893502061884063756) (lf 16912982196) (lf 16912982196)) (node (lf 8302034753247350751392) (lf 129753513033766) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1148555360443678942))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113757855906) (lf 139649520484396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12249124504285802479684) (lf 846766899428884494) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 15638012073) (lf 107764890763326) (lf 15638012073) (lf 15638012073))) (node (node (lf 1946296333) (lf 3277173) (lf 1946296333) (lf 1946296333)) (node (lf 130303739125901) (lf 122608164323366) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728659) (lf 1071946882005975076) (lf 1728659) (lf 1728659)) (lf 62129856946257)) (node (node (lf 114910844559497) (lf 16107044899) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466419) (lf 6125057697579801018376) (lf 1466419) (lf 1466419)) (node (lf 104576584825608356753915930) (lf 8560081973902582349860) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2023667)) (node (node (lf 14563877001) (lf 1008893184392282140) (lf 14563877001) (lf 14563877001)) (node (lf 1613893) (lf 792721504743063564) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 97868346441776) (lf 1892547) (lf 1892547)) (lf 3178765))) (node (node (node (lf 1122313) (lf 3490125) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 131955220676686) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405532684431) (lf 104463134605326) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 130855843250256) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593097067841052678) (lf 3441023) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 8707709976289488437388) (lf 1728700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 729159) (lf 801737501433020464) (lf 729159) (lf 729159)) (lf 132507192074449)) (node (node (lf 15944596496403) (lf 9663905808) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170917) (lf 7231916385199915925512) (lf 12148170917) (lf 12148170917)) (node (lf 1810525) (lf 7674701308757696561188) (lf 1810525) (lf 1810525)) (lf 17114833147)) (node (node (lf 10551960965571011592206) (lf 14227767324) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893165191) (lf 8781388846397831544844) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 107763951239216) (lf 7315693605) (lf 7315693605)) (lf 3375385)))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1138823) (lf 1138823)) (node (lf 1008894837821472912) (lf 94568603549726) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107668906181) (lf 97865930522636) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 114361155321906) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370117) (lf 3318163) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879653513) (lf 1004399483054063624) (lf 11879653513) (lf 11879653513)) (node (lf 6510223377) (lf 96766955749396) (lf 6510223377) (lf 6510223377)) (lf 1135037413930598572)) (node (node (lf 26939175854089) (lf 116559171977244) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040583311) (lf 7231754255613330292744) (lf 16040583311) (lf 16040583311)) (node (lf 1630359) (lf 1540256) (lf 1630359) (lf 1630359)) (lf 2007157)) (node (node (lf 954862087250813060) (lf 7822320286348798918672) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148088985) (lf 104462731952136) (lf 12148088985) (lf 12148088985)) (node (lf 1827023) (lf 8560090982201348735014) (lf 1827023) (lf 1827023)) (lf 1139548161054572732))) (node (node (node (lf 2483134469) (lf 3244337) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 138549740404776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772278987) (lf 114358605185036) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404873) (lf 1062977068025610344) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5033517067) (lf 3162479) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964941) (lf 127557510103144) (lf 59926403964941) (lf 59926403964941)) (node (lf 1080987069898670280) (lf 129752305074196) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 17114734831)) (node (node (lf 114908697059465) (lf 900827139937992756) (lf 114908697059465) (lf 114908697059465)) (node (lf 11216124826914660876304) (lf 8707529810309797806088) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777865) (lf 16375873652) (lf 1777865) (lf 1777865)) (lf 16980549813)) (node (node (lf 1261056275853262856) (lf 113259898847256) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1564735) (lf 8781289767206029213708) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 882808892466692138) (lf 843877) (lf 843877)) (lf 9408965512754617893054))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802430476) (lf 846767998940528654) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7315742763) (lf 9003056047545201262654) (lf 7315742763) (lf 7315742763))) (node (node (lf 95117487743115) (lf 3187075) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511117) (lf 122608164356138) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762089264516544363790356) (lf 103365234393126) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129856716849)) (node (node (lf 7674638247921714299016) (lf 16913031292) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 98968060313746) (lf 7231862342004387381256) (lf 98968060313746) (lf 98968060313746)) (node (lf 2056413) (lf 846774597486788644) (lf 2056413) (lf 2056413)) (lf 17114783975)) (node (node (lf 237595) (lf 11274616860) (lf 237595) (lf 237595)) (node (lf 117111478853765) (lf 936836692819181580) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 1062952877964492848) (lf 1925283) (lf 1925283)) (lf 3162383))) (node (node (node (lf 40133852274697) (lf 3457359) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824421) (lf 131955623329876) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125265038) (lf 129751902421006) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389533805) (lf 130857453863016) (lf 8389533805) (lf 8389533805))) (node (node (lf 113809185431691) (lf 79169333723152) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040468651) (lf 1044957721847988286) (lf 16040468651) (lf 16040468651)) (node (lf 974931) (lf 936845490254381104) (lf 974931) (lf 974931)) (lf 132507057660081)) (node (node (lf 46732801155093) (lf 1134986279256293392) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 96766150443016) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321693) (lf 104464611000356) (lf 6510321693) (lf 6510321693)) (lf 17114816747)) (node (node (lf 88521357615255) (lf 17046683676) (lf 88521357615255) (lf 88521357615255)) (node (lf 44535120437257) (lf 8707610877302113878028) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 114361021104176) (lf 15906709733) (lf 15906709733)) (lf 3522841)))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 123156108083344) (lf 116558836432926) (lf 123156108083344) (lf 123156108083344)) (node (lf 119311039013001) (lf 1044938477039058956) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 936853188714823742) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261243017) (lf 3473761) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 9127485448) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62127843385361) (lf 936852086518841364) (lf 62127843385361) (lf 62127843385361)) (lf 69826572574799)) (node (node (lf 44531361882121) (lf 138551552344092) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071961176731369614) (lf 6051171642093026263048) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 5973385289) (lf 1062957274937262148) (lf 5973385289) (lf 5973385289)) (lf 68727329169461)) (node (node (lf 253975) (lf 8855364976076177129488) (lf 253975) (lf 253975)) (node (lf 12080971928) (lf 114358336749576) (lf 12080971928) (lf 12080971928)) (node (lf 12986944728738600517712) (lf 1098981674312433702) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2089087))) (node (node (node (lf 4630814725) (lf 3359031) (lf 4630814725) (lf 4630814725)) (node (lf 95119098552453) (lf 8855446054063609479208) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436432397) (lf 134149814779916) (lf 5436432397) (lf 5436432397)) (node (lf 16175145189) (lf 1071986466303623276) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 1004399484933111844) (lf 59926403915789) (lf 59926403915789)) (node (lf 8855446076609906933904) (lf 765702107344224292) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16040943823)) (node (node (lf 88520417976457) (lf 13423370312) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879653521) (lf 765699906710355976) (lf 11879653521) (lf 11879653521)) (node (lf 1007709) (lf 7674593222366639472676) (lf 1007709) (lf 1007709)) (lf 139104664461525)) (node (node (lf 10805780631) (lf 138548666662936) (lf 10805780631) (lf 10805780631)) (node (lf 8523341855) (lf 6567707499954620760076) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 1098981674580869162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3285391))) (node (node (node (lf 11208302727) (lf 3408201) (lf 11208302727) (lf 11208302727)) (node (lf 1035920284480454790) (lf 113263120072776) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929465414) (lf 7010555459613533536270) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 114362363281476) (lf 16040960235) (lf 16040960235))) (node (node (lf 774698310208405636) (lf 3416479) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884133) (lf 14161412144) (lf 130304812884133) (lf 130304812884133)) (node (lf 134705007206549) (lf 11141382182) (lf 134705007206549) (lf 134705007206549)) (lf 62129454063665)) (node (node (lf 3422724115) (lf 1008922877850550356) (lf 3422724115) (lf 3422724115)) (node (lf 133052920774802) (lf 6494001586253917896712) (lf 133052920774802) (lf 133052920774802)) (node (lf 1826971) (lf 882808892064038948) (lf 1826971) (lf 1826971)) (lf 2007257)) (node (node (lf 86871821664394) (lf 1144006672784883740) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412670170696942895236) (lf 10738565132) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 7231979457584931782704) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326223))) (node (node (node (lf 79791760533807327459983364) (lf 3424597) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879653543) (lf 138553498501216) (lf 11879653543) (lf 11879653543)) (node (lf 6510223439) (lf 855771900063236116) (lf 6510223439) (lf 6510223439)) (node (lf 110016824881924623630630956) (lf 134156391448686) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 113810124972175) (lf 13087408144) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819243151) (lf 14966980688) (lf 12819243151) (lf 12819243151)) (node (lf 974871) (lf 1098975076840013872) (lf 974871) (lf 974871)) (lf 8892402629997261095088)) (node (node (lf 99516071190675) (lf 7822176171160722800656) (lf 99516071190675) (lf 99516071190675)) (node (lf 16443220149) (lf 8707664918298619166728) (lf 16443220149) (lf 16443220149)) (node (lf 1024093) (lf 8781587017975575740452) (lf 1024093) (lf 1024093)) (lf 14020088513050675347548)) (node (node (lf 105014166282383) (lf 1135017065582231580) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135164195684672269221896) (lf 93467883945996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 8781713125362212110384) (lf 16443613413) (lf 16443613413)) (lf 3473693))))) (node (node (node (node (node (lf 90119) (lf 3440927) (lf 90119) (lf 90119)) (node (lf 8191210140627843072142) (lf 1080987063388209180) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 7674638245168773726220) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 936852088532107314) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432583) (lf 3424599) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402121) (lf 8265069196502723313736) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192783) (lf 7010501419716539875348) (lf 62128917192783) (lf 62128917192783)) (lf 132507057823917)) (node (node (lf 13892706439) (lf 98966985670684) (lf 13892706439) (lf 13892706439)) (node (lf 16040419495) (lf 16376291444) (lf 16040419495) (lf 16040419495)) (node (lf 2023641) (lf 11946688562) (lf 2023641) (lf 2023641)) (lf 111830139851395719213236274)) (node (node (lf 117110136316053) (lf 113259361976336) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460773) (lf 1044938476770623496) (lf 134702859460773) (lf 134702859460773)) (node (lf 16980353237) (lf 6567806593440074252326) (lf 16980353237) (lf 16980353237)) (lf 139105067245805))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 94569274638376) (lf 1351843) (lf 1351843)) (node (lf 8560226109437932765320) (lf 7231979437793722482700) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040712) (lf 1044942878306795588) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7379454317793767399558) (lf 3228003) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1053936882281627786) (lf 1004407179904008204) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132506252353743) (lf 7674701299961603538964) (lf 132506252353743) (lf 132506252353743)) (lf 13503584176538450182222)) (node (node (lf 10035389090457605734408) (lf 878300894658461736) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 62125695672337) (lf 8781289765007005958152) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101272277) (lf 1062977066146562152) (lf 15101272277) (lf 15101272277)) (lf 16443662549)) (node (node (lf 10671546503) (lf 1008889885857382424) (lf 10671546503) (lf 10671546503)) (node (lf 1414197356559417370) (lf 720654015100207116) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 123709890896033) (lf 104464745218086) (lf 123709890896033) (lf 123709890896033)) (lf 115457101795695841518534718))) (node (node (node (lf 10000375941) (lf 3391803) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 123156845821996) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436383245) (lf 1071944681774759950) (lf 5436383245) (lf 5436383245)) (node (lf 16175145161) (lf 7674728344649111994430) (lf 16175145161) (lf 16175145161))) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 1004417077119418404) (lf 103915460059301) (lf 103915460059301)) (node (lf 1745107) (lf 936838893184614436) (lf 1745107) (lf 1745107)) (lf 9372026984762366017742)) (node (node (lf 114910844559501) (lf 14228676692) (lf 114910844559501) (lf 114910844559501)) (node (lf 132503030833297) (lf 1044923083607834632) (lf 132503030833297) (lf 132503030833297)) (node (lf 1007691) (lf 846773497975144484) (lf 1007691) (lf 1007691)) (lf 2023543)) (node (node (lf 10805780617) (lf 900806791724777500) (lf 10805780617) (lf 10805780617)) (node (lf 1614019) (lf 738678309214519308) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 134151828045866) (lf 1876131) (lf 1876131)) (lf 3227913))) (node (node (node (lf 11208417415) (lf 3375437) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663433) (lf 139651399532616) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405666967755) (lf 1044938477173276686) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 127557308317776) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789811215) (lf 3359103) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707655931444491223180) (lf 114361826435152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9002984002601856041108) (lf 1062942981286101034) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507192107241)) (node (node (lf 12013756563) (lf 711647907975233552) (lf 12013756563) (lf 12013756563)) (node (lf 64324987297813) (lf 846770197561163784) (lf 64324987297813) (lf 64324987297813)) (node (lf 1663131) (lf 1098981674178215972) (lf 1663131) (lf 1663131)) (lf 1024123)) (node (node (lf 10478164980977407000588) (lf 1008905279020367900) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503794375) (lf 7674584201973245181964) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 104465416306736) (lf 7047258149) (lf 7047258149)) (lf 3522833)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 123705863954577) (lf 1144046255204073500) (lf 123705863954577) (lf 123705863954577)) (node (lf 119311039013061) (lf 96766418878476) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 8560145031993947045938) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122371432581) (lf 3473755) (lf 84122371432581) (lf 84122371432581)) (node (lf 11342749833) (lf 8855446074954330406990) (lf 11342749833) (lf 11342749833)) (node (lf 7583965257) (lf 93468420816916) (lf 7583965257) (lf 7583965257)) (lf 9298240007368016167084)) (node (node (lf 9346855575561) (lf 548892) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819161231) (lf 6493884492663606050824) (lf 12819161231) (lf 12819161231)) (node (lf 1827015) (lf 127555966599272) (lf 1827015) (lf 1827015)) (lf 16577880243)) (node (node (lf 954862087250813074) (lf 138548129792016) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228276263) (lf 7674701293364533772296) (lf 4228276263) (lf 4228276263)) (node (lf 1040479) (lf 8560081975002093977638) (lf 1040479) (lf 1040479)) (lf 139104127525053))) (node (node (node (lf 2483101701) (lf 3457325) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 116559507521576) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 8707745985290935238668) (lf 1663051) (lf 1663051)) (node (lf 13282160193960348811304) (lf 1062963873886077008) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2885787659) (lf 3309929) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416811) (lf 14966816928) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085524113) (lf 8707800032884510294036) (lf 123709085524113) (lf 123709085524113)) (lf 140203907735783)) (node (node (lf 114908697059469) (lf 13087637548) (lf 114908697059469) (lf 114908697059469)) (node (lf 11216124826914660876304) (lf 7010429355525432049672) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101272265) (lf 1099008062188847212) (lf 15101272265) (lf 15101272265)) (lf 134706483601589)) (node (node (lf 10330573011789929414664) (lf 94568200896536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16912982188) (lf 846754804666581004) (lf 16912982188) (lf 16912982188)) (node (lf 1013431976714764448) (lf 846773498377797674) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1148555360443547838))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 109963242962996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249052440094292082700) (lf 7231862345302922264590) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8855486620552901755048) (lf 8560226103384309628990) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3020038157) (lf 3309941) (lf 3020038157) (lf 3020038157)) (node (lf 103915728511141) (lf 1004407181648838694) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 11007164452) (lf 1744981) (lf 1744981)) (lf 62129856946225)) (node (node (lf 114910844690577) (lf 16107462768) (lf 114910844690577) (lf 114910844690577)) (node (lf 434227) (lf 6493992579054663139336) (lf 434227) (lf 434227)) (node (lf 1827037) (lf 8707655926492527198244) (lf 1827037) (lf 1827037)) (lf 2089207)) (node (node (lf 7969714099905612644488) (lf 1080950779503951900) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5704851525) (lf 103364831576076) (lf 5704851525) (lf 5704851525)) (node (lf 1892515) (lf 882808892869345328) (lf 1892515) (lf 1892515)) (lf 3195149))) (node (node (node (lf 22541666164743) (lf 3359055) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727649128485) (lf 138552290541646) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092566125297862) (lf 8781532962685419290638) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224444023324234301610) (lf 134154378182736) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961593097067773902854) (lf 3473791) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879669927) (lf 1540191) (lf 11879669927) (lf 11879669927)) (node (lf 974937) (lf 103365905481776) (lf 974937) (lf 974937)) (lf 132507191877809)) (node (node (lf 15944596496389) (lf 900799095143366672) (lf 15944596496389) (lf 15944596496389)) (node (lf 12148170901) (lf 7674638242969750470664) (lf 12148170901) (lf 12148170901)) (node (lf 6510321749) (lf 8560145024297365651492) (lf 6510321749) (lf 6510321749)) (lf 16980599027)) (node (node (lf 10551960982613777399830) (lf 15033171996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8486430125394151096454) (lf 90169349013516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 8560226095687728234544) (lf 7852564549) (lf 7852564549)) (lf 3408153)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 123156108132504) (lf 98966650126366) (lf 123156108132504) (lf 123156108132504)) (node (lf 119310502109321) (lf 855787292689154060) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 129754318340146) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261111941) (lf 3375457) (lf 110512261111941) (lf 110512261111941)) (node (lf 15637815465) (lf 103363220496392) (lf 15637815465) (lf 15637815465)) (node (lf 7583965201) (lf 846774596413046804) (lf 7583965201) (lf 7583965201)) (lf 1135039063399366828)) (node (node (lf 44531361898505) (lf 116561319460892) (lf 44531361898505) (lf 44531361898505)) (node (lf 855780697633505422) (lf 7674476113383164837896) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 2023575) (lf 1098982773421408318) (lf 2023575) (lf 2023575)) (lf 68727329415253)) (node (node (lf 1237015) (lf 8265042144118633463824) (lf 1237015) (lf 1237015)) (node (lf 1482921) (lf 7674728314962298044424) (lf 1482921) (lf 1482921)) (node (lf 2089183) (lf 855787294433984550) (lf 2089183) (lf 2089183)) (lf 1139548160517701820))) (node (node (node (lf 4630618117) (lf 3260721) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 139649252048936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893197963) (lf 127552744914956) (lf 13893197963) (lf 13893197963)) (node (lf 15638257865) (lf 1071984267280367720) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 3244399) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 1310803) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322158224) (lf 130851816718356) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16175194319)) (node (node (lf 97317584773263) (lf 954870335466537012) (lf 97317584773263) (lf 97317584773263)) (node (lf 11879686313) (lf 81372987424776) (lf 11879686313) (lf 11879686313)) (node (lf 14564270233) (lf 6494001601647080685604) (lf 14564270233) (lf 14564270233)) (lf 16443547861)) (node (node (lf 1261056275853246472) (lf 116558433779736) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 516127) (lf 78074720927756) (lf 516127) (lf 516127)) (node (lf 876645) (lf 936852087995236394) (lf 876645) (lf 876645)) (lf 3162371))) (node (node (node (lf 2617368583) (lf 3293509) (lf 2617368583) (lf 2617368583)) (node (lf 10847144904496058220550) (lf 131953475846196) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1695823) (lf 7231871352502177021966) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 127556100358206) (lf 7449960491) (lf 7449960491))) (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812916909) (lf 116011094638640) (lf 130304812916909) (lf 130304812916909)) (node (lf 102762974726248130400632852) (lf 936839992696242214) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129722695761)) (node (node (lf 7674638256168252850316) (lf 17046986878) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 133052988022946) (lf 8560027915313891016712) (lf 133052988022946) (lf 133052988022946)) (node (lf 1810587) (lf 7010564478907416199204) (lf 1810587) (lf 1810587)) (lf 2023669)) (node (node (lf 253979) (lf 900812289282998300) (lf 253979) (lf 253979)) (node (lf 1026937276696404162) (lf 1044923083876270092) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1990851) (lf 1071960077219250224) (lf 1990851) (lf 1990851)) (lf 3211535))) (node (node (node (lf 40134926016521) (lf 3539279) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766245) (lf 138552693194836) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092016033906830) (lf 765699907515662356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930605) (lf 134155988795496) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 87420906365063) (lf 107212047613968) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819243175) (lf 14161526846) (lf 12819243175) (lf 12819243175)) (node (lf 679959) (lf 1044931881311469616) (lf 679959) (lf 679959)) (lf 132506789224625)) (node (node (lf 46732801187861) (lf 1143993478645252112) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573477) (lf 846774595607740424) (lf 134702322573477) (lf 134702322573477)) (node (lf 761941) (lf 7674728330355460833316) (lf 761941) (lf 761941)) (lf 1144052860663513322)) (node (node (lf 88521357615247) (lf 927851479636181020) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729259970569) (lf 91268860657676) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 8707908134668730171440) (lf 16443580645) (lf 16443580645)) (lf 3375389)))) (node (node (node (node (lf 1335435) (lf 3227943) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 123155906297886) (lf 303139) (lf 303139)) (node (lf 128107132035209) (lf 1062952875548573708) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 1044939579771912254) (lf 15503777959) (lf 15503777959))) (node (node (lf 6198790635083801870468) (lf 3490145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 14161084424) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 1044938477575929876) (lf 62128917192721) (lf 62128917192721)) (lf 69826438324303)) (node (node (lf 44533509398541) (lf 139651063988252) (lf 44533509398541) (lf 44533509398541)) (node (lf 1071961176731336846) (lf 6124958618387998687240) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5973385241) (lf 13154648132) (lf 5973385241) (lf 5973385241)) (lf 13724904574675183108148)) (node (node (lf 10268893331) (lf 8855446040869469945872) (lf 10268893331) (lf 10268893331)) (node (lf 4228276267) (lf 127552476479496) (lf 4228276267) (lf 4228276267)) (node (lf 12986944728738600517712) (lf 12617826342) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544902529118))) (node (node (node (lf 9463472261) (lf 3408183) (lf 9463472261) (lf 9463472261)) (node (lf 125905692598437) (lf 98967589650476) (lf 125905692598437) (lf 125905692598437)) (node (lf 7315480645) (lf 738678309348737038) (lf 7315480645) (lf 7315480645)) (node (lf 132506789388489) (lf 1099008064067895404) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476787339) (lf 3408241) (lf 11476787339) (lf 11476787339)) (node (lf 11068532859376786243596) (lf 103365099544612) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1080987069898621072) (lf 792723705108496420) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 140203773452495)) (node (node (lf 97316510998665) (lf 13825761358) (lf 97316510998665) (lf 97316510998665)) (node (lf 16174686377) (lf 792721504474628104) (lf 16174686377) (lf 16174686377)) (node (lf 761883) (lf 8560036937906308562980) (lf 761883) (lf 761883)) (lf 139104664461493)) (node (node (lf 10268893321) (lf 139648178307096) (lf 10268893321) (lf 10268893321)) (node (lf 17114325151) (lf 846758103201513484) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 12617859114) (lf 1892581) (lf 1892581)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 3424585) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 116561655005256) (lf 1384489) (lf 1384489)) (node (lf 100948774286038799349235726) (lf 7674638246268285353998) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846266603) (lf 129755526299716) (lf 16846266603) (lf 16846266603))) (node (node (lf 94567664820362) (lf 3441021) (lf 94567664820362) (lf 94567664820362)) (node (lf 130303739076749) (lf 14966718512) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 792727003643379754) (lf 134704470204565) (lf 134704470204565)) (lf 13577312605488510992464)) (node (node (lf 10134659219) (lf 1135030264486920288) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 6567788562548890320904) (lf 1482805) (lf 1482805)) (node (lf 1728715) (lf 936852087592583204) (lf 1728715) (lf 1728715)) (lf 1908953)) (node (node (lf 1279038238836817932) (lf 11543085084) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026937276495052932) (lf 6125057699778824273932) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 8560145030894435418160) (lf 1876069) (lf 1876069)) (lf 3375377))) (node (node (node (lf 79791760605864921497911300) (lf 3473749) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824393) (lf 139653010145376) (lf 97318121824393) (lf 97318121824393)) (node (lf 7583965263) (lf 882793497827508244) (lf 7583965263) (lf 7583965263)) (lf 139104396091627)) (node (node (lf 13892722831) (lf 10939990040) (lf 13892722831) (lf 13892722831)) (node (lf 16040583345) (lf 15570985064) (lf 16040583345) (lf 16040583345)) (node (lf 103367511432038938879508502) (lf 11812470832) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1085498367919390896)) (node (node (lf 117108257235091) (lf 8855193839290336739344) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148056213) (lf 97865662087176) (lf 12148056213) (lf 12148056213)) (node (lf 761885) (lf 114360215797796) (lf 761885) (lf 761885)) (lf 1711436586065756268)) (node (node (lf 105014031999119) (lf 1008919572671741980) (lf 105014031999119) (lf 105014031999119)) (node (lf 99135754527527676485877768) (lf 6567833600744187363340) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 129754184122416) (lf 15906676933) (lf 15906676933)) (lf 3490077))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 1135030259721961500) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035271) (lf 8707655913298387664908) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 1044938479589195826) (lf 7449944167) (lf 7449944167))) (node (node (lf 92918464454791) (lf 3490135) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879653541) (lf 8855365006862502707272) (lf 11879653541) (lf 11879653541)) (node (lf 53331750412305) (lf 90169885884436) (lf 53331750412305) (lf 53331750412305)) (lf 139104396091565)) (node (node (lf 13892837519) (lf 107214463729692) (lf 13892837519) (lf 13892837519)) (node (lf 12819193999) (lf 5239505895649074839560) (lf 12819193999) (lf 12819193999)) (node (lf 1777815) (lf 104466222415934) (lf 1777815) (lf 1777815)) (lf 16577896691)) (node (node (lf 117110136283269) (lf 116557896908816) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460757) (lf 1098981672299167752) (lf 134702859460757) (lf 134702859460757)) (node (lf 138553499295956) (lf 846773498109362214) (lf 138553499295956) (lf 138553499295956)) (lf 139105067180221))) (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 98967321215016) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 8707718963693170966540) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040680) (lf 1062957276816310340) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7379454317793767399556) (lf 3178857) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1417261) (lf 103363623149582) (lf 1417261) (lf 1417261)) (node (lf 123709085573265) (lf 8560145015501272629268) (lf 123709085573265) (lf 123709085573265)) (lf 140203907735787)) (node (node (lf 79724190736521) (lf 11275624488) (lf 79724190736521) (lf 79724190736521)) (node (lf 62125695639569) (lf 78074452492296) (lf 62125695639569) (lf 62125695639569)) (node (lf 14564368585) (lf 1071984265401319528) (lf 14564368585) (lf 14564368585)) (lf 16443662517)) (node (node (lf 711652314142883974) (lf 86871619387416) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 139100905971885) (lf 6051171644292049518604) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709622460577) (lf 8560226090190170095654) (lf 123709622460577) (lf 123709622460577)) (lf 140204578889967))) (node (node (node (lf 11074117765) (lf 3506491) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 131952938975276) (lf 125906229436549) (lf 125906229436549)) (node (lf 7315529741) (lf 10738581518) (lf 7315529741) (lf 7315529741)) (node (lf 16175145129) (lf 8560172060188781084734) (lf 16175145129) (lf 16175145129))) (node (node (lf 1946263563) (lf 3178869) (lf 1946263563) (lf 1946263563)) (node (lf 95119232770189) (lf 1044957720103157796) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 1044925284241702948) (lf 1728707) (lf 1728707)) (lf 1974385)) (node (node (lf 97317584773257) (lf 15033720928) (lf 97317584773257) (lf 97317584773257)) (node (lf 132503030800529) (lf 1062937482117349384) (lf 132503030800529) (lf 132503030800529)) (node (lf 614427) (lf 7010555471708161441828) (lf 614427) (lf 614427)) (lf 8523800691)) (node (node (lf 119307817394313) (lf 927828389891653660) (lf 119307817394313) (lf 119307817394313)) (node (lf 1630403) (lf 747685508469276684) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 846774598292095024) (lf 1925351) (lf 1925351)) (lf 3293449))) (node (node (node (lf 13356032135) (lf 3391821) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128487) (lf 116562057658446) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912858267791) (lf 1062952875682791438) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943787) (lf 8781713142954398154832) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961376916589078724614) (lf 3383707) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8707709976289488486540) (lf 129754989428819) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002017000365523092) (lf 1098971778305130538) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507192107217)) (node (node (lf 7748434236364146507923) (lf 756683904920027152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461703188) (lf 846773496096096264) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2056347) (lf 12617809956) (lf 2056347) (lf 2056347)) (lf 8523833459)) (node (node (lf 1279072873654419468) (lf 13422362652) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 13490512007) (lf 8560027917512914272268) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 7674728336952530599984) (lf 7852630117) (lf 7852630117)) (lf 3227925)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 123705863905425) (lf 1144052852273938460) (lf 123705863905425) (lf 123705863905425)) (node (lf 128107132035269) (lf 846774595876175884) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 9002866889763781591090) (lf 16577798375) (lf 16577798375))) (node (node (lf 92918464454789) (lf 3490139) (lf 92918464454789) (lf 92918464454789)) (node (lf 15637749925) (lf 116009215262728) (lf 15637749925) (lf 15637749925)) (node (lf 5436416017) (lf 846773496901402644) (lf 5436416017) (lf 5436416017)) (lf 1080994218402152620)) (node (node (lf 26939175854093) (lf 1597468) (lf 26939175854093) (lf 26939175854093)) (node (lf 16040583335) (lf 846753704886501384) (lf 16040583335) (lf 16040583335)) (node (lf 1826967) (lf 129754989854828) (lf 1826967) (lf 1826967)) (lf 16846315699)) (node (node (lf 7822230218758660702340) (lf 139647641436176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1396180759832051734) (lf 8560145008904202862600) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 778271) (lf 8707655927592038826022) (lf 778271) (lf 778271)) (lf 1139548161054703836))) (node (node (node (lf 4630585349) (lf 3178801) (lf 4630585349) (lf 4630585349)) (node (lf 29140078370853) (lf 123156577386536) (lf 29140078370853) (lf 29140078370853)) (node (lf 647243) (lf 107761535320076) (lf 647243) (lf 647243)) (node (lf 13282160193960214593576) (lf 1071971073140834384) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2885804043) (lf 3342697) (lf 2885804043) (lf 2885804043)) (node (lf 24741897609229) (lf 116012436684880) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178546321) (lf 114359142055956) (lf 132505178546321) (lf 132505178546321)) (lf 16175194343)) (node (node (lf 88520417992841) (lf 12080930868) (lf 88520417992841) (lf 88520417992841)) (node (lf 1369155862660481040) (lf 7231790284410349322248) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1843417) (lf 15839002732) (lf 1843417) (lf 1843417)) (lf 16980549861)) (node (node (lf 1261056275853262868) (lf 98966247473176) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 138551150149804) (lf 7010402336126691033100) (lf 138551150149804) (lf 138551150149804)) (node (lf 1013431976714698912) (lf 97867943788586) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1148555359906676926))) (node (node (node (lf 13221798021) (lf 3195205) (lf 13221798021) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 113261777895476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124497688330010636) (lf 7674584203072756809742) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 1925227) (lf 9002947961154144174142) (lf 1925227) (lf 1925227))) (node (node (lf 3020136461) (lf 3252619) (lf 3020136461) (lf 3020136461)) (node (lf 97318390243469) (lf 14161330214) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327135043605) (lf 765703206855852070) (lf 64327135043605) (lf 64327135043605)) (lf 62129856913489)) (node (node (lf 6493974569610265067656) (lf 16107724912) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 942131) (lf 846766899026231304) (lf 942131) (lf 942131)) (node (lf 1810643) (lf 8781442902787499622436) (lf 1810643) (lf 1810643)) (lf 2023655)) (node (node (lf 1269787) (lf 1134993975837704220) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 855771899526365196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 936852088397889584) (lf 1990891) (lf 1990891)) (lf 3244301))) (node (node (node (lf 13745036271621) (lf 3408207) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112224777) (lf 139651802185806) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191291231262545068174) (lf 114358739402766) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941613) (lf 8781713156148537688168) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 3506559) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819243179) (lf 1827004) (lf 12819243179) (lf 12819243179)) (node (lf 729111) (lf 855780696961564720) (lf 729111) (lf 729111)) (lf 132507057856721)) (node (node (lf 29139004497941) (lf 927820693310242832) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443154611) (lf 8560081958509419560968) (lf 16443154611) (lf 16443154611)) (node (lf 794717) (lf 8707718976887310499876) (lf 794717) (lf 794717)) (lf 16980599019)) (node (node (lf 10551960982613777399822) (lf 16107044892) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1646665) (lf 846767998806310924) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 8707800048277673082928) (lf 7852564517) (lf 7852564517)) (lf 3424537)))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1335431) (lf 1335431)) (node (lf 123156108132496) (lf 109961766567966) (lf 123156108132496) (lf 123156108132496)) (node (lf 128106595131529) (lf 882808890453426188) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 134152364916786) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187435657) (lf 3408225) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289417) (lf 1004407179635572744) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192777) (lf 7010564470111323176980) (lf 62128917192777) (lf 62128917192777)) (lf 1957999)) (node (node (lf 44533509398543) (lf 123158389325852) (lf 44533509398543) (lf 44533509398543)) (node (lf 1071961176731369638) (lf 76974940848136) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9076798002143725928598) (lf 12751994942) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 64329148440629)) (node (node (lf 2080579607) (lf 8855337954478412857360) (lf 2080579607) (lf 2080579607)) (node (lf 1482905) (lf 107761266884616) (lf 1482905) (lf 1482905)) (node (lf 1826975) (lf 882808892198256678) (lf 1826975) (lf 1826975)) (lf 9335178535360133824700))) (node (node (node (lf 2483200005) (lf 3309873) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 7822320299542938452008) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1053955576127045770) (lf 8781713105571002810380) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15638257833) (lf 1099005865044639848) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416805) (lf 1826976) (lf 59926672416805) (lf 59926672416805)) (node (lf 1080978823360086160) (lf 134150351650836) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 140203773485263)) (node (node (lf 114909770817679) (lf 1080971125033140276) (lf 114909770817679) (lf 114909770817679)) (node (lf 11879686289) (lf 738678308946083848) (lf 11879686289) (lf 11879686289)) (node (lf 1777817) (lf 846768000416923684) (lf 1777817) (lf 1777817)) (lf 16443547829)) (node (node (lf 10268893333) (lf 123155503644696) (lf 10268893333) (lf 10268893333)) (node (lf 1040447) (lf 720657313635139596) (lf 1040447) (lf 1040447)) (node (lf 876647) (lf 1044938479052324906) (lf 876647) (lf 876647)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 11342766215) (lf 138550545711156) (lf 11342766215) (lf 11342766215)) (node (lf 61028331806795) (lf 846770197963816974) (lf 61028331806795) (lf 61028331806795)) (node (lf 8255266859) (lf 134153170223166) (lf 8255266859) (lf 8255266859))) (node (node (lf 774698310208405636) (lf 3375485) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577741) (lf 122608164405296) (lf 130304007577741) (lf 130304007577741)) (node (lf 134704738771141) (lf 1044926383753330726) (lf 134704738771141) (lf 134704738771141)) (lf 62129722695729)) (node (node (lf 7674638256168252850312) (lf 17047249022) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1089970077883973778) (lf 8781388844198808289288) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1827019) (lf 97867541135396) (lf 1827019) (lf 1827019)) (lf 2023657)) (node (node (lf 10671579283) (lf 927833887449874460) (lf 10671579283) (lf 10671579283)) (node (lf 954873085387358340) (lf 1062937482385784844) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990819) (lf 1098981674983522352) (lf 1990819) (lf 1990819)) (lf 3244303))) (node (node (node (lf 40134926082057) (lf 3375445) (lf 40134926082057) (lf 40134926082057)) (node (lf 92919941079177) (lf 139652204838996) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 792721505279934484) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 130857722298476) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956871) (lf 878300893047848976) (lf 9731956871) (lf 9731956871)) (node (lf 11879637135) (lf 14966833214) (lf 11879637135) (lf 11879637135)) (node (lf 974919) (lf 1062946279820984368) (lf 974919) (lf 974919)) (lf 1085498367919587536)) (node (node (lf 83418980840614172431630340) (lf 86871082516496) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685058213) (lf 7010564463514253410312) (lf 12685058213) (lf 12685058213)) (node (lf 8389369941) (lf 8781532974780047196196) (lf 8389369941) (lf 8389369941)) (lf 2072701)) (node (node (lf 105014166282395) (lf 954873077803057180) (lf 105014166282395) (lf 105014166282395)) (node (lf 57729796874249) (lf 846770197829599244) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 8781695110963702595632) (lf 15638241477) (lf 15638241477)) (lf 3391773)))) (node (node (node (node (lf 1597579) (lf 3309863) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 131951999451166) (lf 319523) (lf 319523)) (node (lf 128107668906121) (lf 1071960074803331084) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 1062953978281427006) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736873683535806474) (lf 87970326142988) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 123709085573321) (lf 1062952876085444628) (lf 123709085573321) (lf 123709085573321)) (lf 69826438291535)) (node (node (lf 44533509398537) (lf 10940039198) (lf 44533509398537) (lf 44533509398537)) (node (lf 1450033) (lf 6493893499862860808200) (lf 1450033) (lf 1450033)) (node (lf 6510288969) (lf 1044949473497514064) (lf 6510288969) (lf 6510288969)) (lf 112434676543674628493180980)) (node (node (lf 10671562903) (lf 756688302966538264) (lf 10671562903) (lf 10671562903)) (node (lf 4228210715) (lf 9003074032256896827400) (lf 4228210715) (lf 4228210715)) (node (lf 1585320401457348696) (lf 7231979452087373643814) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544902398014))) (node (node (node (lf 10000343173) (lf 3424567) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130181) (lf 109962706092076) (lf 125905424130181) (lf 125905424130181)) (node (lf 5033730061) (lf 747685508603494414) (lf 5033730061) (lf 5033730061)) (node (lf 15638241481) (lf 15839232108) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476885643) (lf 3457393) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292645) (lf 116011094540324) (lf 97318390292645) (lf 97318390292645)) (node (lf 696403) (lf 103365100175396) (lf 696403) (lf 696403)) (lf 17114718439)) (node (node (lf 114908697043081) (lf 13826023502) (lf 114908697043081) (lf 114908697043081)) (node (lf 16174686353) (lf 103364831543304) (lf 16174686353) (lf 16174686353)) (node (lf 680011) (lf 91270471270436) (lf 680011) (lf 680011)) (lf 139104664330421)) (node (node (lf 10805780629) (lf 7822320290746845429784) (lf 10805780629) (lf 10805780629)) (node (lf 17047216286) (lf 7010429357724455305228) (lf 17047216286) (lf 17047216286)) (node (lf 1925349) (lf 8707718980185845383210) (lf 1925349) (lf 1925349)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3457353) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663461) (lf 123158724870216) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929465358) (lf 96766553096206) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 130855037943876) (lf 15906726091) (lf 15906726091))) (node (node (lf 94567463469188) (lf 3473789) (lf 94567463469188) (lf 94567463469188)) (node (lf 130304812884109) (lf 103366039068722) (lf 130304812884109) (lf 130304812884109)) (node (lf 9003002018649834406084) (lf 103365502828586) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 111225344864161882050265136)) (node (node (lf 10403094675) (lf 684626310076760080) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 846767998537875464) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056403) (lf 1044938478649671716) (lf 2056403) (lf 2056403)) (lf 135256306680024)) (node (node (lf 10478164980977407000588) (lf 927836086473162780) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 846766899294666764) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 8707718983484380266544) (lf 7315726437) (lf 7315726437)) (lf 3408145))) (node (node (node (lf 79791760605869319544422404) (lf 3490133) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104984289447) (lf 138554572243056) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465169) (lf 1062937482922655764) (lf 5436465169) (lf 5436465169)) (lf 132507057873069)) (node (node (lf 10671480971) (lf 13087473688) (lf 10671480971) (lf 10671480971)) (node (lf 16040468623) (lf 15571083368) (lf 16040468623) (lf 16040468623)) (node (lf 1777875) (lf 103366039699506) (lf 1777875) (lf 1777875)) (lf 1085498367650955440)) (node (node (lf 117110136283283) (lf 94567664025616) (lf 117110136283283) (lf 117110136283283)) (node (lf 16443154597) (lf 855787292420718600) (lf 16443154597) (lf 16443154597)) (node (lf 8389369885) (lf 127554355527716) (lf 8389369885) (lf 8389369885)) (lf 1711436586065756252)) (node (node (lf 8191075032088930599054) (lf 1080977167783411740) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485861384) (lf 846773496364531724) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 130853695766576) (lf 15906676901) (lf 15906676901)) (lf 3522845))))))
set_option maxRecDepth 524288 in
private def p35121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23044394feb80e606ca7f4c73f0b0a1e4a7f3c171035d3f9606e80cb17b53ef62c783bb1f793f8e3cf8f790b3d3f860c284e28b37147c24b859a9fbf184c3264fdd895211ca7e9c63b1fa6176a7edc16f03c13f660cc81ac9faf13e40d64fd580e606b27e9c67d0ede1e3a7e8c5f904953cae0f08f2b11c93ef63b18fbd1d093f3e2c284e29f9b15cc7b74fcb81f2086a788c4c51e213f267b78197114207b4405c84b101520fe468883e9f8f15cc2908f6f1f8b06bc7e1c8991f8323443f74fbf8e9e1d2c2ed4fbd9d2e3dca46cc8db11b21e027ddc4fd0fd6239c4414f839f0620027dcc7730ee2176a7dbc4c90ee21c427dac5f30c991fa626287e89f6703ec2374fb1898a138a7d7c4c509bd227644f889c9f5b196c3728f1c9f5705841a94fa38a3a05c47d187f711b61fb47d4c199035d3e8e2bc8fa29f4f07847d2cf370fd93cbe0e881971e5e07b274dce9b035d3e8e0b88fa183a607827cfc595077a3e7635987b0814f06941f38516814b029400480a69f3716541de87ac9f33160c3c94f418c763d0277ac60d0be63bd27cbc34d1c153e5639287351f271ae435f85da9f231c9c39b85da9f1f1acc3d54f898e9a1654391872f0ed63e227c6c1711e8f12fc7a348099d0a0d344048e95113e211a7c5c7650efd3e263d58f878d4e1ab42ed4f858b123a1c44a88e710023a1227dc58d09f53e0e473889489f7167c44a88e71002239427d4f6d8b223db27c0c1d901de07fa7bfc34d1d293d3e28e84bf1e9d3df67a684d49083212c4204f7b897e14740cb8173035e1fac3f688e711b6200443c81ed0a7a13527bac56d1ee93de644a8f7791ce23927bac1731ea93dce2c6874907761e7a7b8c6450dfd3dbe290859e9edb14a42c085ac9ed707543b2858f03360d341da83a1108a236c40181ec9ed316447a44f6787c610a27b2c8db11b13d8e46e887b09a93d8644b8e869ebf21fc44f88e10efd3d76065807316113d6e1ff8f5990f23d5e46d885a90f7234443d4f55897e3d527a5cf4b07593d5628c84d51d6a3a1a7a9c8d91ea3236c4744f4f89aa06bc7a6c87911b61fb227dc1ed09f61e7a7a5c73307513d262978f349e8f135443d88d10ff207827a2c60d0f553d0e3bf859f1d533aa446c4f418e9a165431885db0ee61a9c3d54f3f8e261dfa79ec7230e5e176a79dc89f10113ce675581e09e6f236c3fb4f358b0616b2799c5951e631d343d64f2f83c23cb64008f2b91ce1fd234ac5910d293ca60ec8200846700ec1194f27886a3a7240cc07d1032234c3e0461d8c3a186c28b4ef3844e18747794f25808a037a791c2a30bb51fc644f87f09e4302e406b4f1f90221f5a78ec5f30d1d3c6e09580d69e33198405c82cb05493b9e773880e81c317ec3c940dd81ba002c0704f0384561c34781825a9e2f19547894f1580be145a760c5030a0a3b02789c0af053d3c462c084e29e1f3a0406f4f0d9046203242ac89310a93c2e772880c9e13058402281889e0f0f9c0124f058782133c1e74f03802a0d6a73fc22b1cfd3c06055810f01a13bfe363868a9dfb149c28b4efb8eba145a77cc04d09ba064277bcaa50c993bd6372864c9de7019c12d4665809a1992778c8331157233c45547cd91aa1f323dac8270f723b32003c7b5000d3bbe08783289ddb20644698eeb905e0ca2464c6070da2189a3dbc7b711921c72774cedb06612336112804b070609423f3c7e7119e1f3a3f9c52709c51efe0d987bd8f7e1fca3ccc7bd11991e463c885530f31232e031851687bb0f141ee48b78c1a1932429c853116322dc465467b8cf60cac77388b08f77214c3dd88cb0e390b66112804705b20922773c8d510613b964698818903b08940278605049d1ee63dc881c9dc70f1c031846b0c2e0fb2770c68b1dbf197432f85689dbb0cac76dc81911a620ba767c2251d9d206e40d882591aa209276cc0070e3a1ed446988c69daf0f14027860507b13b561e2804f0c0a0f6a3f4c52909c91ef63de87e89047234c4114ed38cc21a3a3e8c8930fa1214646788509da3089402786050499204646788108cd717ac01b8236818319ac06082a486b31c2c1ac4ecf8c061c2c1ac800d04a122963dc88a50b751a562c085250b551a4634885bf0d293b36110805504a93b2e3ee8ec991ce2002763c4fd100a234444249919322123c246847913352646763899708fa2642763c49508fe2a1a762cd5f06ca3272761c0530c120952760c5910b4e1eac2b1846c90bf230442f4ebf8b2214b425685aa96ab099c12f8b549d7b164429785ac9d77164c74f4eb981720b0406b4aa58826100c28b4aa395462a9428b46638cc61b1275bce8f040e10ae0ec8024884b10ac28184248ccb0f1426e860107b9198e33286630ad13ad644b862f91b621e2316c62f0b6618b2759c1d901853ac62bc84d303be3abe43d8ead91a21fe2755c7f71d53236c44b4ea7885e1132752ccc3050e33c2751cbc5050e2f2a750c591093e3a7e1f184729d3b0f8c2c8849f08dd3a6e40088e70fd53a663cf8e979012227c4774e9583a60e82749c0bf05493a4630386550d453a3e0d181d7040d3a3634086890bb53a2e1a6838e9d131b3c3658e329d0f162428c856d0b3d3a160cd81ec9d0714842cd4e81816e02ec2b44e7f82c20d5a5f1c21d04652c4e5f18033005a2c4a5f1cbe300522d4a73ec04501b1) (ReplayFast.packedGroup 6 0x289485189ad02e20f3403b851b097e134c855c87911b61fb40d550a39486428c51f851b0fde2924855820b142607441cb8a3d212b1c6c84a50ab948628943f790a3215e28fc5248a432156291c31190aca16707447de50b191c221ae44f886aa15f292484ec71b21393d8e25f857f1ec542b65238a3f1486292449686910ce60f346928d2d1a3617d41ea50ab8a3612fc2bf90ab0416083c509897f03a20f3406590a11d6142ae2c8851b0b6211dc25884a512fe29041e68075019642a61f08ea707f63d5e7ab8866a14728fc52290a3144a01dc0b885890fde29242bf8f6f9ede413c44c50a783a20782852c5f90c99428e4d68a450b1228fc28d87ef149215fc2cf889711b61fdc0e981e1214305d484e509f8ec615fc3bf4f438b123d0a7b1c77f02ea3d8a84ec3971479426e7ac83f89f9b16247e6509792fe0d241939096a13303bc07a8024a12f25fc5238a490d22037433980cb180d42562bf8f46a12716242cf50919f4e06aa847c8db0fee079a846c33f0435422e1bc839aa113163c0cb81ec9fa308947e8508782d206aa842c1691f61420e3b7876d0bb52176468885ca103176c79e874b0ebd40ee341903aa0eb236c0b487f71f41212e4508fa10fff212c3ff50638af205c40d58fa51f41417e2c18feea07719f42ed501f833e082404b81cc9f1f0744822492b8ed624aa7bec37907512396473858d11ca1e7a79ac5911e6924ae2ca86b320e921162ca8f8e8fdf28943f78a450b22160c29785a91256291c42284ad01ba25fc1a4903a908b24ac3f78a450b2214bc2c18845135a289451f8077203e1dac3a687ab1efa1e3c3af85f3116d407e5128a3f108a407c525504f9f8206aa80fc9ad0a46066480f901b9f121faa495c7ef148a14bc2c185910b5221144d68a251fde12c451f897f014a037403b80cb162d1fbe51288451256291c4d685210ae616240cc901f0fde234444c84911d053f3e2c48fcf1f9924ae4958a4b1e971dac7a4c5950e9a3e3a495c769135a14842b985990b120edc3a48199203e1fac3f788e711a2239444c87a51d061a5c23b904f067e086c8204845925621142ca876b0e9a1eac7a48a450b06406c7a5872f0f2a410e32d868ea0371e4c1cb83a89e9321143b58f33077a284c2c4876b1e660ecc29b81d31d0a20044739042908b24ac5238537144a292c4228a450b22160c7a485a920de083c509897f064e417c51f8075149641bc50985911e92083c4bf85370b0616a423b81d3208a20044739062908b16344958a470ae621144bf849d0b423f3e44a8f8991ce23947a8c7690b1a0edc7c4484589f6284c0cf8209072e28f43a4907f20363d4442244fb8ae61da40e983b909df13ec27784ed1d313e263a4879e925714dc495892d144a3e247e78a450b22160c7a485a920de083c509812112fd3e2629b85950ed61d347c487ab0ebe1b941cb83a90f213f3e52585730a6e074c1cb8a3d1f9e07843fa88e7108641fe3b483b71efd3f3e0b481751f9e290a820d04112fd2f4e0658bd2a0fb08240cf8597067e03e40ab81ff010a02340eb842aa0f708240cf859701f612a40ff85650d6a11c283cc5950d621eac28880fd1fb93ece2cb83e309463eca7f0c52b1fc141de0628450a0eb0ef43d75073836a216280dc7690b1a165c3cf879d07661a6c80d82049d3f165c0838e9ea0e312fc269506f8b2e160c298820b0b59137e26f83d10d1d41b62c885ad0b5241ae2588210a0d305c47a747e190ba23443f050678af24062832c3e107f9417e23b858f093e290434d80e5085e40bc82f845ea0c71f74830c0cb0249048623b858f1fde129451f8a4100ea03941f0842f0196048422e905f836a1f7282ec97f144a3fbc523834901ba40ee193903aa01b15f4806505b841e3afa82cc16920af14a47e75055879a0fe2829c17503c1410e2b987f5112a3a1c52184c50e62410a828c58f208a3a1452583b31e653d1e0ba8f46a09f11dc37f8645091628fa826c2171a2d412e2b981d11f93163c7e44fe18e7e3f82824c5f30bb5411e0cb81ae9fe313142c28ff0a087161482150458b1e0eec742504383c205a4271504181ba032c2498bd2a07f225c46d87f703c51f7e79b87dea07b03f474e487f913e21fa81dc0cb18191f9642587e490db3f043f041b591ce21b20d5c1b509de06aa7bec7130e661cc451e8a4302de12fc2bc851d1efa06d281ccf77117540de3a68f89206b1d7c7db8f40a067152429d81e0a0630d8c0f04fcf898a3f3a817c0cb08fe048a45fc8c1117d40b606581e6a0571d3c318875ea053378c6a383611b91409e31d86830df1409628b875f0c8a0fb2811c1991f8d40861e884dea03f06bc0d9816902de05c403b8a3d148628fc3f9c4c50b0a1cfc3f94fcf8e623f3a80ec51d1fcd3f8626285851fc1406e0838a40a03305c40f050178afe05bc7ed8fa5035d40561dc8e998b1a3a62756c7ef1d5a077a809c18702fe0092808c1d31fb5403e2c28796a01b032c0ef4fe38b1215c43b18fe2a0171fd40f150098ffa227c4704e999d3207b2803c16903c1401604680850049400e3b28f5ea0030e3c1d0883d907a3ffe46d88449ffb12fc1e684d09ff700f406d483b91ce20ea7fcc6b91fe93fde1f0888391ce220c27e4ff58ea21d4c2ed4ff38a923dca7f8c52b09c53fbe2c884ab0a5a16a27f6c8ed10e7)) (q (ReplayFast.packedGroup 6 0x3cbc52290c9113221747e090870c420ff41ff83df07c20f2c5208fdd0aa211ba843ca3f00ee14a438086ff0cb63f6c34985fb210e13927eec529210e13827edc0431fa717f41ec4fc780ee2e6a7a3c92d147e291c24689dd125a28944d68a3f00ee291c31185230fde29242bf8e850a523cbc52290c9113221747e083fd07fe38c427c83cb076206b439c8f469f1b00fc02184e09ef7017428b492d93ba1fbc524892d1ef612bc84e8a469ef724b44ee8e850a52289434a8a451ef619146948d2308f629041f184211da23334136833f19f93dee7428a470d2a29142488d22925b27743f78a490afe3a1429489ad125a11dc25784a3095a291c5208a45085e19cc86488971e6e219c7b2844b07961e043c190330e263d1e0b484e4925b277474285290fde26b479782150b2e3d1c322892d028e1bfc380865b0d263d562fd85fd0ebe1444210492d8c8a14a47978a45098a24b42148425215e144c28883e507ce2904812847b0cca1ce451e83b102de326a7a3c9dd1d0a14a47978a450fde292452384910d2242d2797c5810b513c4e3a4879c9d8711f43398eb78896116c758c1b510c92d563188fd289bf131426f48e78af23d1a46dc5891f8d23562c78f2e91a715e47c648d18b2e3ada467c4bf1d6123162b68f549183163c7bd48b98afe3f6a459c5931fb908ce2f88232814f165c05348af843e3c4a451c26516a9227e1348ec28cd7087433548938416270a0f7c58f03dd168e2c485a284ab087c12a429f84420a7a1e7c3c1079d08de10e823688bb162c22e44d5897e1352268c4bf09a116862c485a08f3f16343cf41eb8b1e07aa0f8c58f03e11e862c687a08f3b16343ce47a58b1a1e92230c58b08c1116e2c5845a88bf162c22f4235843a08d2118c21d0461222e44f888a910f227c44347fd913e1ff2430c89f10c11f1646787c48b7723542dd484f91aa213a407c8d5101d21a64608868905b230441647e391821f8a27ec8d109f920e64688838910b236c442486791b6219a382c8e70e09222647388889087239c4214849909222e2448c849115d215e42488568fb3224c3ec47c791261f1a003c8d3000d223e46988b28fa7234c3e94705918a1c122ddc8a30b75152e448854a911b22342a5488b911e152a444c8890a952216445854a89fb221427e4887910e13f280ac76903aa40522cdc5890b35432e0cd81ed8b1e07b2864c5210b3b16242ce50c780360d5a1b7c36f0e16058c1ab501f833e08023d1c58d0f453d162c28f44901316544044fab8a6a407a794c5971e513c0e1158faa8c37186c7814f1784423c5a1acc22b06b13b3e1ba8ece84a30894128424f844a093a1eac3c507a90f6e1e283da8e2313243884e9384523a4a0b3c4cb02cd092e112824a849b08941264249844a092212dc22704b516be2c885ae8b5b16442d645ab8b2216aa2d4c5910b51139e26284e689c3131427044e5898a139221bc3c9086d0f5e1e283d6a18b02dc73e43d9878a0f62237c59308dd16c62c885b087db0f1c1f642a584520a92238c59308e111b62c9846c88e7164c23944758b2611d23d9c5950f651eae2ca87aa8f5f16543d7435b84560d6a1abc22b06ad0d4e115835286ab08ac1aa42058b2e08120ffc59703fd08062cb82008407165c10147ad8b2a1eb23d8c5950f613ede3b58f328ea31d447db4f1984523c62060c22901813a3e2cb8e8ea18706740e650c18922291a85fc0430139081e2cb82069f3b16541d98f9ca17b0f9428b41b1899e06c285dc3cd07f542e65238a490d2219cc5d050b7892242d63398e68a15f0f8c2518428a13b1a4482ec6731a5d416e0cc8e838a4216240d98fc31d054086299900b8c8a1d7a7f3c03d01393d16262873b204120263a98f4482433a1440485810fde28941cb83b1024228fc82d84e39d0a160482e41218b02164429484c50b5a16a4105820f037e0714509897f09c601d40908759170a188c5234f6f8b260f8c28b48098fde0e5c51e83b11d0a14a426288090eaa344c72181bf09ca328c76883651acd20263f78397076220240dd8d1290131fbc5248397147a29142c488090fde0e5c1d88f6f1d0a14a42628a250b2e344c28b81c504123bcc4bf909701ba032c3228b0f17de09a460d4f6f948a3dbc51f4f8184d234da7b7cf6f0fde29241cb8a3d076216247c088099012284a7c0c1c5144a08244bf807517113dbe3f783970762344a404c1d10eca0ed44044f638b2e3e02742ca431ec626b40b8851d0fde3dbc84e84d30b2214cc8579097041a12b450985a90aa620060cb81d1035e1fac47388011d093d8e3f78f6f213a134c857820f212d21e638d8f6289a7290c52486450956402c4d68a490afe06640b8851d0a6612fc7a78fe70e261fb43af88db0a2221e421083cb09a5402e7f78553214616442bf820b041e284c4bf81d101963a14798c80111ce402a742c58f208a3a1452583b31e61425e52387ef212e2892857cf6f213a428c52385910a661fbc51285b1095a425a851c5910a6612ac2d8509d9486291484e89ad214305c4811c58920451fde2bf8f8a8b3f15fc2c4859f112e236c3fb90aca13b29143f78a491486428428c857f0b12167c44b88db10f212fc84e84d49edf290c3f78a490afe289451f90a30a6e14bc4d68a4502e201dc2c48f6ea15b15fc7d050a3948628fc3f78a490afe) (q (ReplayFast.packedGroup 6 0x11b2873c8971e6e3d9487351358a8a1142899c89d0b4144c62178888a25f1d2c388512d8a0a14540e6512b80920f5a894c3e120a1426e2b6851909160f3484d5127840e040e07f81030049449635a88b2a2473e0c2ce51218ed6447e3a687aaa23b1d24874511b8d363c4a88cc6410bb5445e30283dc99ab347c66a826319894456439889a9fcb13e422e497f88f6414235fc3b503aa432a35cc3e30971138e35f86b91e790e1e271897f13ba0e1c7f251138a2211d2888c0cb2205443e43988ed0f453d6e1e685751eb641c2885c6970f3944161dc9088a1fb01241ec4a498b1a06643a4888711de1e72521c6b508d9290622d8fed0f3928fe3de88e2935b02d406d47f9894243ea269c57702e61c6c26a438789c625fc4d684d308ee1fe487e8a3f00e6148c1c389dd043616942d384a51482032c2be90a907960f3452183b18e623eba1c3c4d309c6292410d85a513ba15fc4d6897f21fa28fc03984770a461fe42528a41019642a41e585a7079a290c7d780dd09c20ec41c38c22876326b4271897f147e01cc1d8910f161d43f63fc84d309c612ac10d4fc58a4e1cd41e88fae94971144523c8690ff528f63b58f9a8ff3442c26990fd0b4e1694523847709c625fc4d6910513ba032c3fc8a43147a1cc47d783cb22061fb44378fc509d6148c51f849f148210bc525845a9faf192c32083d88ff3138c4bf89dd019615f44d681711fae1fe40f34fd7935a14747eb510f9f1a443604f80150311442e5248a470ce61a44271897f13ba03740658c38a21321cc40351078ec61e72882c4e30421134e87e8a1309a5440e2be8f3710ce077c2a3844ca203011406b50ff9d923ddc7f9cff32089134e271897f13ba43f487f80cb01ba44042c08c33091e134c51f5101a18243f287fc4e3148e25fc24a89dd148e29244bf80dd0d22032c3398c309eb3006c0c444d19eb2134287ec4e3043542163899084a1f70f8c23750f9a056420c3c950f7833206ca87ac3e108b9200631385bb8b7622a23f7c04307ad138e3f784771002436427150f3816a037a509c5832181200627189dd135a083450990f30b02290c0b8851d0aa6164440050f38fde11dc27190c18a5e16a2522c0fd08e1138e3f7847709c629148608347091611ec51f8a41013243cc07e8156a1e71fbc522848b147e11dc271809921821924212847b14820d1c10a8fb301f610d40a9804901bd43c60cb81d103d543be35a8470a1db1e1c2b450db8ae6424c0e888951d9207aa860ca4521821fba7bccf79212521f61e69071089621a443e4a4b8d36438c525509ba0e218bc847c8970b3941762ba83cd213641c27abc3f91eae112a3f7d0db211e12c43f78f690d22291c7b4905d149143ae0d18024a1d31d8c3cf508fa11e2912873d0330efd439633986e0a1c70ef47db4c7d879a31f2870c8dd0efd437e4488626a1bb18041ec4fd98a423f6286dc7ef1a45436629785b09dcf2f8c7738332a1af10bc22e50d58a8e1172869c5e517c53ad62ce8eb509a943460d18166a19f220c43b4d03869a340a51ec16902de3ec439f8a3ca12f15f40b89096a19b17dc1ec50b98d92116a85ac0b901bd42be027860504a142763b587aaa0a310bc22d48818ae643223f7c9dd135a1fbc440908f148a08342568a13147e148c4d6819703a2138c1ca8fc5147a1fac80b8ec914924144822876b1495423e4ee8881135a15cc29090c911323f5e7e08fc49f8f3ebc7d8818707b13f167d489ac90bf112c2a287808fdf26b43f78a450a42217a3f7cf470fdd217e4d6819910bd3cbe02683d890bf27743f789ad10be43247e2888189c626b40b78fc690bf14a42b98f2f14891fbe4ee89ad148614742bc8171213a1fbc847859d148a08342568a13147e065c1e681ad1e9a41c23f7d09d13ba26b452181710af2147427187ef013228fc1e6907110fa220442f87bd1fae0fea7ecd0c911323f047ec509d93ba26b452181710af2147403587ef211e1674522820d095a284c51f8197212f0f3483888810f7a4072847c9ad148622647e0819920391fbe4ee89ad02e215e428e84e3211e41c443b88810c5e3b243ff88970b3a29141068a1303a2065c0f581df01c603143f7508f87960f348208a3ea10f1a6c22d50418c9610927e3c39514793a162fb83d4925b0ecc7db47ef8676054a271c9dd1d0a24b427187ef08ee3f1a7eec3e308411fbe2718a25135a24b44bf807113ba1fbc524857f1fba425c82080a501ba032c584504192fe01c425590869fbb138c49689dd1d0a3f1e34a90411489138e49689dd1d0a14a410d84e308ee3cba271c9dd1d0a24b410d8581144a26b44bf80710fde29242bf85291f8e138c51f8523212e129452080cb21520f2c7ee908f09c1425e4ee892d212d3f1e4ee8e851e8f14a4797492d9e8e27747428529125a29142c085ac925b27743f789ad144a29242bf892d147e01dc7e3847720b53f1e7a3892d147e27747428695148a122c7e3508f8fda05a48474fc79e8e27747428695148a28944d6892d147e01dc3f78a490afe416a7a3c9ad125a28fc512807713ba1fbc524857f1e8e11dc7e384b1210f416c5224fc79e8e05244d6892d147e289403b89dd0fde42e27a3c92d147e277474285291e8e3cbc2458a449e8f3d1c4d6892d147e148c512807713ba1fbc524857f1d0a14a47e3812f028e) (ReplayFast.packedGroup 6 0x1954196929da3620a7a76dc0550c120cb476d8254a53702b414f524f807a049c9274a8788f6122c54352998cb61a2a1d8c5290b0a0ec294bc69708e94a5620b85f700860f6a949c5f30bf61d7a948c51f09021672947c51f24794a3628f85a2a517121434d9289a5121e7427684f70b3a445422d528991da23bc439889d08b613ac2ce52878d36421c3a4910ea50b14ac046818303994a0e28f849711c94a065ff8d450576374a93fc0430bee105c1ec4d2b8cc217fc164868e9a4f34ac67c86d71a4d49f6163804701bd364e2c283dc9a6b003c00e80de96b717f43008790969b2d34136826704e22d2a5a6cb4d04de098c5ad4cd799ae37625a6cd351699335e6b382b51845331e00680d896f32d1466b8261198d2d765bc826f04c62d725bccd9304c22de293dc1c1031949b69368d66a4f335741578c18a4d349e49348bf705622f7a934c2b324d149e660e8d61055e36e293bc2b31c5949d60048015031549ce13182671a8949c600f801101bd49be70f8db10566305275ac5ff0499351e13182671a8d228628c8eb4873b0e746de47e58fca2282936cc23055e36f2935c603049549a615d8d40a4cf011c12452658fda3cdc0ee48e783a6239a81fd03f0b39423e79b908e996f0d8465b4bed9aa22fb415c8d80a4c734bc1598ce8a4c30e746744e939d2615a269ac2691a69497e1448248a4bb006c0c8525b9f5e064292cc5ff0495495e022819083cf15f406781e483bb077429e81e6a4ab15bc248859ca4a7012492752518226311a927c0b501b1493605c80d8a4971c0423486f8a493089c112829aa48f012c27352458096013c27052438d6212a437f5241a2da424a91fcdf3028630328e2d1c5112d48f62b8859ca4770ecc86552398a8a116a916cfaf245a3ec291bc10723bd48d67468794a4673e948565231876e3882917cfb11f5e0584916c04d031148ae1da8e20a2bf0eec8af8f8ea45312bc3248428a44f3cec7c747538d661ec43d785050ea6154c2708fb10c023ee2912c4350049488e23984710a26159410352218a4e10a290fc0450092138284cd209213148762f9829aa1334264215d209040a080c0d2842aa4373fd43d840f181e203dc01251bd808e46f28c1c495230548667dc8ff98f5a3fe43d751c98932472290bc521212548562e08354a42718a4908c891102d483e24288e4a41b1da4472520b8bca2f8c7858254a3b302648ec4f839f0643227f1c7491fc548260eb81a30401481e38d88c4a1a3075c86852058c5201f4901c7c71159480644b8fcc91b7066446d51ff83ae15a28fec469097147ee01e80d8a3f310bc22f51f78d0e1e52875c5630f5d42e60d290eaa10f123421783e1210d21f6246842f217221f28fac1710a3a3a6e0e88e9aa3e741fc7ff88e91ea147c607c8204a3df14b42568428a3db1a5c3d551eb8a5a12b42d850698af2066483451e983a242228f3c67323c54796065857d03c5478e3b28780a19f0f8486751e18b9e1a3a8efc4370ad1380e1a683b51c05477644588e09ebf3d7c26a500390221f3a269c51d0aee1c6c80184d2a3b719e43c051d98c9212bc21251d3a3a6476c8ec8daca3b70aa415a8bf6a3b30abc5ff51d39a8a474c6a051d785520adc6dc51d58562374a8e9c2ab17bd474602591cf8c0609420c7c00b0036063a8e6c68705c53a6e0cb8e9b2111472e25086fea39301cc74151c78aea135220cc419080e145a307c6110c1e145a8e2c86708a146262fa9188a38708841548232a383390c70583611acd46fe3a488e591ca16728dec5ff23793d3e2ba8f4ea37b0b7412851bb879a41c28dcc4a50b5d210642088f0a36f14b42d651b587ea34728d9cf8911ad20f60cc834d076e1d2483f883d071d46c64128830a35f074c2bf81e2974b2e9458c8119188146b61f184a1085146ae24e85a0a14f15cc85351a9a2d21082798cf311f1d236e0b788daa34f1cf43c851a583a6078a7cfc74d1f3d468e411829ea34305bc0d7519f894a4302472c8e511293d863fe884683273cdc7b0418d832600340c6502d833205c42bc901d0fda3cdc816519d82e2236a8cdcec91f1d466629986450841465e7b28802a32b002c04f519391121fd28c8c51b10f9461e0b89186a31f05c42bc83bb11a9456e8ad87f4a31b011c06b518b817a00928c4c5f30f21461e2bc81d31e573cac7a85185820e11d28c1c67308a1460623484baa2fb05c48be517f876a412a79cc1710af23ce28bed0ad22f73aac7e6517982e215e41da88d49e733ce47e65177894a45d635a86fea2e715442d451718926452a8b7ce8722db43fc44a516b80b63f9a8b4c04307b9459e1e48568a2cb1d241db8fe2a2c71acc3d851618ada16728afce970f45457638d8f8aa2b73b2435f51598c1a3ee28abc3b522ab075444a91539d92432a7f9c8eb1fe5190e02382508c7318e432185daa2a31b0c3d9514f81ca07aa882c1d522094536309800904b5452e038905a90af215c40b46bd9bd6133c64946b78d7a1adc2ed51499f623ebc3c781831fa5451e1e68175119d45160e881eca287032c3398c1c93bb0fb428b4121824227728a0c673079a397280ac19b202943d607290f4a27f1d94444513d83b203fc0ff502f8e9213f44754fe58fea3b240da8fe503d50e1e81786cd08a104861c38399024144ee30083d4a2731a0c1ec513787c6)))) (q (q (ReplayFast.packedGroup 6 0xd7c6b9472b8e7a1cac2ed53d791da21cc87a53d58f721f3a82ac48d20a94f4e296849f0b5141de17182e10cde41da9e8c47f1d4d4f3e76b82ea9eaf0f847ab53cda32e1afa9e5c47f08b943d6247842f21e93c462928f10a79314b41f1849f08453c1e1e38f06a78f4ce40248422a78b0f8452053c38a4a487c9ca51a9893e0f8c29691a923d94f062fe85f308414efe3e687c2a77b125406693bb8cee1142765cecb024546e619a81209d831ac425291b91d8216a29dbc58f276d4ee67c387aa8ff329943fc8a6ea76f10bc072847f269207ac278888510054ed61e5871326454ece1e5844aa763129c34a4f5f82e63d7a9d7c2a91acd4eb621789129033227c0298818a7571cf43958f92a7531cec3448796a74f128c75d488d90e622329d2c07703654e8e0239368a707187412d49ab8b7a4e0a3bac5d50ba20f243ba4963935601d44b153a1809e445a9cfc37d273b012c127539b8bf64c6a9ccc04b26dd4e5e2e285d30d1d4e562928f1121ba44629c9c4111f1a0f628f0c5c123c14e4633082a488a7089411482e0889f113c29c8452a71f03dc12b8318a71b08e417050cd881e43329c5c16106da0d5a9c4c5fd0cbe1a2a9c3c5ff049d4e16330868aa707171c34552519692494467e538184ae0a6a9bfc0e508b94df602b809ca6f70b7434853798c060b3c56c537785a21a429bac2d70d2114062808568a6e717042e7868aa27f163c89f537188f6168a9b7c5ff04a14db621c8888a6d703f475d53698c06093a9b3c4a908e13fce4028ff2a6cb0fac23a53638ed61e529b0c4a90d6a29129afc59307c63bf29aec10500494d6e3028642a6b33aa47c55357845e359a9aac67f0bb54d4e33c80cd08a14cd625093348d73109c35c842481e70f8c0795351879a396a9a7c47108ea0f8c25e44df8a4e137a9a6c56f242d4d2e7c681cca3db14b424f8f668e8b1d148f65349885e03940f5910908b944d63c0853b22694d1e43588c2a68719dc37049f5a68611ec4fa534581a6035401250c38a5605f4861534388f2122c4fe4ca79c1a329c1b18e52a68313fc28581cca67f06740b3533d972639541378d72a67737346eb84cf191d4ce62148423266f17dc1ee499980ae00f40504915892a124423e8998874323a47ff83a0922712fc2ba888489a3244c48a8024810713441fc40818102000404153358d6a44da7f6c69b0f463fb48fc513f83aa44fa51ecf350a0a28f2999c0fd21f7128c87d53318a5a127c2d5532f81fa1b0c239532d894e16ac281850708de15940ff51bb8aea46ea76dc2671db54cae2b99240a3cf15ec8f351a1833246827adc51b1eb53d562f98f54a637198498d532985564a6a543c491150d22862b688a0a55309ac95451d585524752382c4c30e094c9e2ca9326952709f4549527d817249f292fc04124bd08ce10e8232a233149488c51d1871247427a2c5271e8948e634d92390f414896239847107d648922cdc59b092e226c45f86e29dfb131477e4eb7885e3ada761c42f0af63b0a43cd0950a9221e2993c4c7078e14dc3a68516a5171da494553258e661e427afc71b1ebd4c8e29285811f5d49e61e483c7094e03f42374e63879217442ea84c70046007c0ed87758eea15a26a5ce611bda1b347314d3d851209325b0c4af1b19228e5a68d4b114634f41358b60a33349e46da495988ee466423d848b12b136361e283c7012e14d42114d4b969a2dbc6a582611b1946661e283c723314c861459306a63f14a4270531d91023aac808531b85861a3a98cc3cd128903ce079843508dd417694c868b0cba1eaa43ec3e10afa148c1e6817120e2417443b81b510f9439624a90e49fbb12847ee51198b021382469c63722311e0e28e88d28efb1df429d8782a2db16442cb821295af45b42d04ad38a7615247e448f1901623c43d04ac195ae2b0456953178012004c06d5315946a0eec508531380924c462fe83dca61f1abc35585daa2d719b42ed489f843e227a549c13d22d52a465488a92a61b48443134ac185522b0275ac0471d694c2e28c9240a61301241ee53078bf22b66023824c956f2b6455b530583aa4222981c5f905224c06020824ca5d30a1497452ff80fa4bf63e38814a5f7193497cc5c70d1d4a963e980e8958f0aac9524a998de20d22548ca91153209ac5634a9184da2a4297bc3150c321b1297ac61904b54b8620e80a095b30e5c9704abb806602ac801823695272aec549826f15b14bce02d805706314bc650d83cd142d4bbe2ca859725db0edc1da8a22a5d720344118f16a5d3184c973c05b04b54b96329829e952309c454852e388b23a42970c5910b2e0852565cac115ae097c56552df80a201f274bce970f4940563a49014a5bb0fbc2594f0b9e164b1296dc51f14b9400e80180d0a5b31f4406852d78b2a165c1df52d580a64b02969c83106594b46057829ea59f044c19452cd8caa0a7a965c6d12593181c31452c782160362962c05525814b0e02a8254a583182c12a529d8caa4a7295fc6c725314af602a860904a94aee0e8857303bd4ae644a91618a32458295bca2f08f628aa95ac07d0f8a20ca959c255256318a4957c89110414ab6057929da53a0ca2786cf0d053d16b629885aca55714cc29b80a2a5530aa4953c02d17c5484e3039212a54b02b494f52138bca484c951c03317c54a862088ed6a53f) (q (ReplayFast.packedGroup 6 0x214e153868e8e43133c78288530e411eee26787bb1e0953ae2838064a9d3051406e54e78b8e1932984c5f726113c2e166837704950196779825b00ca145a335c3650cd5382678582349aa702dc0ff4ca18026002c0504c9585924c0a641cc95190635941b18d52992b382464a8361194138261b2835f1c11539667e8c47021e2f6aa71c01300160272383c7070e1a0e2aa70c13d007a3ae2a6fc5ef06ca00dc11a52fd805e4bf403e54dd8bca08d2410c8211056536e12a8005053d5366929924f0845535e2b38206a9ab08348f554d3895a534629685a8a99f083c2d64feb8a463faa9fec3bb250d4cb63a4819b03aa1da41a69000a4c3075c0ff48d98ce615fc3b1908711b221ba855d0ab23753fb62be8f11264605a41e593fd03b9345e253932c8343068410480f503fd1e6623e8fec8e3f345c9308d0482ef056c267870302ee1e6438f54cd84c209ac6c854cb99020d7c68254c5a98a1ae635c84bca993359c651835f1c15531e5c483f51c515316299852f0979530e2198474932f1b6c1fb89969cef1b4436b8e76a21f11f488754c186a63c0c0b181cca5fb4bf411954bf9e6e225c2d051c58af64712a5ec81d049e17e421351c5885e11ec33991c50b4152ee1068ebe8fcb1f940914f3f9e7e3c42a02c225280a093a6d2cde51b4a099c132825f1caa2e4c6b994b9808252de2fc824ea96b132c2628190a1db1e34876534ba69637e43678df2a6971b4c3688e64830714ac0c1934aa9671c2c1aa54b183aa066c0f5508f8af6032c84791aea73b0e249ce54af80a200a4086807ca95b177c30483f70daa18a2a3bc1c501394a068098f1095634a04a3b46698cd20a92557caaf156215a2571d46f15c550a62bf8f371eca42b4a148f8aa9571fd446b90ad0fee50a60b49428a9531ac489054a7a63e1d0aa52c37f26d1528e13692a2a503528c94082b51839528e15d82b717fd51de6b09477250152863b58f98a93f1d241c8549d8672526e98786f8a93305bc46a5497874e4c92a4ac56f09261682a49c58b0ade44c2a48c5850ed61e3aa47c15f0311523626284c90e8547b6325809b23d94cb607d932d041a15442aa846f0a2607fa1c3c42f08fe03942be80cb03a207aca098803100e219c3f18386a917067c1058204a913003400582c5054a173c1ab54878216126452f849b14f1521625890d8a9071dac361911ea90318fc31a8fb8a8ff0ee453741f18ae216820f7c1f1112a07ba996c20d26593d562998f54a377146c8dd4999824e2662812d02b204945262c29148a12f147484b51478a36451a854c479215121f623e887ca227444c3d8547d8c6a1d7a9acc57126b24fdaa35c64b084d0dd61ba910b8e161d0a884c3df09ee442c23a4539833651aa0f7c0e5090e51f42d1853d0a7213ac0f7910926fd504e072941308bd51f624385a103e22252a3dc6c108e9166e311859aa8f30b9c9c382e0a8ef0ae45ef4a3780ea188c5ce497b92f601cc51b547580960942a39cfc3035951c62fd874298bb1d8c3c04bb19762046462e546f899613241ab52398f4613dc91c546d8e9a1d7c920c64707351e863b187a0a29701c40d94e99893a452a569c521032e0eec3a4924115a614f474c546b8e923a62899c6450849435689988ee89f301dc82d41f1836a3b2407281f103de13e486a54698a424fda997c4a3265d51962ff82390d1d03ce25180f28c7b18f4a325467808e4f72a32c6330bb5518e33c8450a2cf131c8b354618ae21e02a2fc8112545126624c8983093a298224cc499092e262aa2ec76528b715c49fb8ea90f0151663b286750f014d76080935ca8af213c45454558cde1b72a29c325268551463248ed0a89f050c0a08700a89b0f8c8924b99973235e41308da6a8971a5c18c510f8d36443c82854498d2e1a6c9d38a6882f706740bd81cca88f1a6c4f444d582e21352a22c00f00420622a21c16903bd51061d38120a87f10fc48944e79f62139c2938ed6a87b00342e08356a877012c0c85439857633daa1bc4970b4550d64248820a867138486e8fb0a863012c124515187664542a17cb49199a098466d5007a00e3ec2a16c80f046950ae39f8f10a8531c4c788542784ca4b52997c3e3265d50965ad83dca01f1cfc807512581fa4492a11c5530f5950860b490aca83f225c79b90a6a83b0f8423c83fa9eaf10bc7ab541b80c2096aa0cc5fd0bf63ebaa0bc0450315505619b8120a82721d440581eaa82308e41a082eaa7cb1a5c8944845a7ca16bc2828553108940262bf8679280e40243c0540f868204827e4c3b51f9150368bd91aea817122c52e4f5f8aee3d7a78ac0631e293f262b88fc8a80f15f4a0354098aa23a72a03c0cf03c53b2e76581eea80b170c01254038bca08daa00c0c903c54ffe7408436a76b487c06c444b88964ed43bd4ec19d821ac425285510aa611b428887aaa26b19cc2bf80cb092a078c3fd87ff10d2238c89a512988f244a29fec42f148e11329fdc4ad0d294fe629885aaa7ef15c484953f59092205a9f9c4410f014fc622081e2a7df1b0c25b485f8af6217a9f6d00903c54fae35a86f8a7d312bc38053e799fa2d241358ccc9fcb03942178fe503c54f9625885b09497032c52591e4a7c719cc50253e1885e293a9e5c42f27954f7e6068b73021a317a9eec2c71e414f6e2fe83d4a7b30efc39ece111956) (ReplayFast.packedGroup 6 0x22b43e384d719c2014403e810b1e4a09cc06e8bc49e4b03745e344d784ba2cec1568f1d197a334426b827702164b7c59e4ce784ba17a43154ce399720be46654ce199c22ce41398b3699c309f41448cb890ab17a442a4cdf84ba2f2459d82b3055a3c741538cbb199e0a245e28c3d19bb00f409e89ac999f0a9c65e8bcb188201049cc4cbb854e2cdc59e8b09163231d60238f1a979318241fa85e9113e215633b92b08b7300e42f48f050e421eec42a86750b7222b43124b3b99be3c9467085e91e3a32ec33782a706ee2f241468287051e2cecaa38cdd19c6339caa28c75199d2f261bb82d908922f2263ac8a918ea011c4274f0580723c12792cf1d1976013c153860504a20ddc66f484f909e00bc1fa83cf099a064400d8f2499cf0a9c78e8cbb0cde551caa2804719ba337caa48ce70bce547442a88ad199d552e2fc8642999f097413a828f199e338c30483f50dae18a2a8ec02b054e3c7465d866f2a8e55140238cdf2a92339c2f38f0507ea0a3c6715399824e26b206bcca101ad06f602c81bd01394ace3ab8516a4c7098c30480552565497e30480552a393f7e13f8fdea22f1824029951c9e3702d478d4f1d856233a2785c2a724d6180c3218f0b050e551a785c2872a8933e667c8bcc9a7b1bc478e47b78c1254721d7cd11075e1edc1538d3d19f23c2c1bb925e9e172d1c1598b3a9a7b0ebc3db82a70bfe2d24696c0411a790ebe1d78d1199d20abc6664cd98a221d7a63fc75f0e960d5a63cccdf055e32fa1d7c2a718fe33e49cc83af274231fc6848cf90f6e0a9c63c92631a2131feaa583af27421edc66c911718fd346e2e7874298ff31fc3018f0a98ff0acc63f93a11a3655446964cd9854e23341c185dd0bfe3362aa5ccdf075e4e8467087b71e1617fc2248ce4a4c70dfc1439258a48f4abc3154d118bfe55447858d1099b30a9ca8880290096092412e8273248e0acc692926319b21824029862b115a1f1c066807ca48f33942248ce0875f491c30187b7054e1ce4398824b075e33e419e8690a48f1edc153924719f214a49cc84e528af0a1c768539986fa4e62931cd2507ea346a923c7b724c6445e2ff8f0a99f3343c1598cde99d733ac5e482a9178933ae15a82ab19751edeaa68bdb09ae0aac67444d7aa9a552c1538cdd17960abc6768cbd0bfe233463b803109ae1e3434886930d8e196c67c924719f6515c76b8ed1009e445c1f7864904ba4dbc2668cf506ba0dc42f0860719d618a438187b71151515e1538ced055e32f42ff88cd18ee00c43c686910d26491c67d8cf1099e553c1578cbd19da0a9c2ff88cd0fd1491e2e786c7070a49acaa4874304ba013c0208647099a33c459e8cf50bc60fd41e794570c59135e5e582af197a17fc67682a7248e1e2c26b95538b9e1a4a923c2a70bfe233463b924706ee4dba923ccfb248e013c6789551899e553e066898689af23341c295490e86529c26b9244aa9b0a9c06e554b854e551c06e9544aa930e148e75547aa8e0ae41598cdcaa8f33941558cf6aa8b2f2c5eb82ad1791550e02493c8aa8314b424f9173226d215e2f883cf10ae08caa9dd53b2375491e0279246aa7f42e428b5353885e4d4aa9ec749241940de29b9036a06b1d3481a51db8e9a53c43af50718afe476a7d0c17120e125fe2b98fa08e8b16244bf874509f954ee43b81b522513f1e2c085250e724c8ca928fc6aa7342c43c051138ebe234c1cd44d58af21352870c87b0a924382875d0eb222554de0e891e4aa6b00f404f9533802603620efc57902e2077a9e8c57d01964f42a98c1710ae61484425859caa5f404c7d8552d8b0a15a2a95c7312a291e7e3fa8f371eee225c3cf84ed212554a61078f68aa4f202c25f854a8fcb1f942d04fe583a2032c23f8fe4aa4b17dc3af55238a6610a29cec603273954861b98f02a8471d34a118ebca9b7182c32a94da8dbf19cc36f48af9dca208c76685b7115d547e14a864c9733547c69d82691731547e116826f1731547612a92af0c4d31c66388c6d07ea2c92589c02f1625546e2f9868aaa3353c437b5517877a041c3d985630ace11d42898206aa2b3db40df8f10aa27474c17081209d274c9c4ab40c18182198474953ff8e621e4a8ebc0b701b147560cf81fe86430c84518832512f10c86190832313153a265e5810d167937866ee8de10d92377a6c4d3191275351e6a38d889c13098c7044e3ba7fe15a271accbd19ba0abc5e54e2f844e08a418c4d619ac23a2471586c91c5935867178e350daa38ea6a0cd4123ae47546d64d419a8a35841568d4083b307640ff551185163f428d3c683234d543e3549136aa1b021404b81bd13b9414e2bc9052aa17082ca765509805617841fa84cf079e515c3155507839206ec28b55038382540a785c2871e155416166925eaa0700fc149813126f954062f582bb254553fe34d84890ec6439445d94fd836a3ddc82894fb89ee1e72a7cc4910b413aa67a991e68b473aa42d154f78afe52621d0c769076e0d341d08f50a9eb1d9474a54f38d0e525aa78cf410ee2447a271c74d09c642728b5ce3f1ace0ac46de4f8d8b023e349ca4fcb84023f2c10349bf865620cc3dc92c48f6b1ed445749938e9a1ec24bdc4c7099215742af916a8e4317b4390496392c625ec03b80711325258e4b189bea5a3194c96854ef881e0f52a76c5310b61))) (q (ReplayFast.packedGroup 6 0x83c7929529129e254c2178673121e1d940e98bbb1eda25125e0c93123e6255a5ddc57b097e4772403c011003e201c490819f0416243c74981d30ed255d2403c5910b160f140f481d501ca52c4405880712a60ec42c1890f19f625143b084bf0af210bc2a5480781ca52c44038873100607543b2842f08fe15ec8174bb7927e42244909047128a12fc47f890f02e215e40e980230baa0d6c008818b0b16007c2178cad11f6036423f80cb2a8a40345e08bb7177624ec3fa87fb0b4a0d347f7888910d224c4525894f0eca4ef43378953292e0482656c1710ba2170c10692af1ed21a2c4a7895308fa19cc43e8cad095a24ea844c93f078a42241d88583142611dc47f8945276e23eca6984b1121e24ec43e894ea76f0f141d889450aea065c21781d5276e504c3b087690d2e447c4ab51638d363b0a844c9530b16075421788ff0eca15ec9db88fb2aee200c0f491052112255c1d9874d0f5a1ec48b185530d2e253c82394d32aba2512abbc7651226411c4a253b7832e4edaabac10b0b1610bc2be91e5019603643fa8a9f111155ce2bb84bf0eca074cab8d1e726ff162c89888d6a36b15cc2b6891aa05f162c44284f126fd25768da8d2892b706648178f5092470f144ad4901920216540d483c50022008c3b583b119f6248c0c5858302e20854640495b92ba0ec44ad491b878a0044011801f003213441d8891aa347194c2f3871d2346231a823c3c50022008c88c93230e7206227d3c1d11f4e411a7afc51d1ebd53b629494eca64f067c993556f8e7206162958184a9730a44a5c4f899f121fd284ac51b212955b62af85590a2d55ae1668fe4aad316147d75567828603729aac68526a955962c185a88fbf1f7c8305563909220aa5e4c6511791558602583830491557e297875eaabb3b0c4f3955d13613b0e1f083cd1d85557625f857b085e162c0b8887d142e07448c990acaab7112461150e79f9a05bc87343758c060dd2aacc28d2949555e32993288d4b19543525555821e31a2aa7c2e30dca228aaa5c37d1cfa0b82aa3c10f161111761f083cd085e5074839845caa8b074c29183cd019605c446750e9913a07c2752cea5078a0ec2276d3f709da43a2752c5291d4954f628c953ca42b48541274841876e1d244208f50aa3b15bc7a888ef113a11ec2d0550983fe15947d95505841a3da2a2bc5830a5e41b2420c84128ad53b639c84e4a8af066474550f9a1f25252755ceab03b906160c284e4a7331ce478852399eee06d434d848924714d6e23e86730ec6317434d92dfa9fa235a958c19f01f207fa8eed1dd0f010e1e0cb8386a55f0834a4252478962284a7eac5231fa9459e0cb909699bf129c66f5159a48a473a8a5c60122d1020e28d83cd08f20f84041510d83a21e0a450c1751141429e0e890a703db3cb40f648e78a32239a87cceab23c941fe0e8906b9f1e3d6e7ad8802a003107425e4fe5870a49aa7d2cfa503593f0e01f910c9f533e9480e4f878e9a264c8ac87ac9eb73cdc8f24f3b879a42a269cc26d1a713c9610794849e3b44e43c74f0b8a423c160cc914a9d4b0ec4398858516b643e20e1c1c3036e145a751cf3b0d7d33ee00f802303b6459a678c4a1226d339e83f81d3108e1ff48294ce380ee05c47ad4ce1a4b249ac3c84cdf841e53b2668c57d1fc9333e7b6906b1e8d33162769000997712ac7a34c778e4a3e1a63acfc31f511a362f986e50d192f4602883f500fa480c3164bc78cb61ba43474b3b80923c3a3edc5690ed6198a16cc5f721f9009e0138b3b05660ab478e82a705b232fc684945719d90b663ed82d917a23a8c76842d986ee190c16c86051d491f6e5e38cbd178a1f6c06e4c3f80b62a4c0e5938297ab18245ea47db8bbe042c09e812b028a2cdc61e8cc5015e014436a8c3f1996116474887db01d130fe59b8c3d07ee2f6417c8cb897b318241348bd58c524abc7664bc7978e33325e4c6cb0c16116407486a30fb721243ed4bc786ee2f1c678935b1795009e59d82b3055a3c741538d13004e33341bb8bc71796552c67a4bc786ee0a1ca8882d917a9001e11080af00a2001a2dcc5e90cf205da06bc88f0d45009e6898b3b05660ab478e82a7004e0fbc1fa83f101ae0ddc2dc82d90492010458445b9850e0a3459e40d7997a2f1459b85b9052600f406b484f827e0372426c52b1f5d16e609e81451685009e6898b3b05660ab478e82a7004e213465e8bcb008e0b64aa4835d070633ec2dc8c76909b009c689884f109a21561bb82d8909b2cec6898027109e17a4159866f054e215478582492a0a092c5ec800900962c242de8bb71e0a2134772889f04b62f1a42ac35d07060e145db85b917b1213e59d82b31e3a0a9c5e2844329d23312315c2691791135e09e80dc804f17a459d82b31e3a0a9c12e84d7004e00bc4278ce10c1221545e28b37027a26b43158c3c90ab213c670860904ba17a415982ad051218ac65d484f84ba17a415982ad197a2cf413b8ccf19a21824315d2471d99135e59d82ad1e3a135c304862b197a09d4668462b850e3c7426b86090c0e338a26bc25d1a2617a459d82b3055a3c7415384d710aa32f45e58ccf008e32ecaa48cfb2a1218ac63b88a90706213a42ac4d719be2cec15982a710aa09cc5e38c75187d215678e84d719be30f417b8cb889af097442a8b3b05663c741538ecd19ce) (q (ReplayFast.packedGroup 6 0x152e3b58761041a12c42538a1514aa4174527858f0d7e19cc217880b15ce152aac8c17502de26d27acc00b1eb1545640190caa63f14a47cb4fc99f26264a7cbc5f50e6a1d7a701d5911f2e278a450c1bf1905211e0b989ea8f5307547e447a78ed627c43d3876b0f5228822fac5f70bea3eba3d4d5a70ec21ea23d3c7a72b451ea61da88471efd1e9ea8a931f0f52569c3b5856714f626ec7018a21033e407c1038209131a1dac4a989510f4e1dc43b9855f0aa6165429b85170c2e3b8c23585db29023f14536875f14ea121c38988a09c07569c3b583ab0f521dc47015515a63e1ea4ad387710ed6154c1d589bb0b5a2884701c3551c054c7ead4876b14f656640d485530f521494a8a931f0ed625447ca55998ed6154cad594d32b32083453a8a6322ce2882ad5c76b2b4e074c0b7895112a629d44c685790f061c4c848949300e6520453155a991b6569e3b58a56ab4b003405045ad841616b2ad1c3bd132556861798dbcab3f0854689559d877a08427b0d0ad1ec253d2ac7d58f1b31566e80281cca63f008c00883c503124c7aa8acfb11f5e524c1e285f72a2a51147c34201833e082c100438d871a382aaccc5531d79565e1888d9ca10b15fc3b085531e6e3d940f090850efd5656a698210ab271dc41aa8f978ed60eac7cb55918ee20d52a53c81d0c06529a90ec04b296d3a8e2ff921c908f3a8c423558f84de34da9a9c3d726a60f52a77c5f729dd563620887eea09308a426484c72091562e26293a0a0931984824558984ce4af29eac26727aa4af2ac3c8331156189aac2c5b7053d560e2af85090f5551de020828d28ed5606363937aaaff04bc9be557d851e52daa1dc4c5099650eaabdc043262155e62f282630c1218a2abbc3ef014955d637591fcaae305342d4450180a2044c03e44ff89fe14025e4c1111791557630592c5286a1a8a6d6cdd317fe0acc6d655599dae4e747d74ffd8a363ff2a98c55108d939a67348c2f1cb6111c72e4e69aa6239a42228c38aa63110c2248c32aa4b123c5ca551794c60f3453a550f87de3f4a40dc65525aa206c14f4e358052046c03e4bc980aa02ac5e44ceb99d638d289dc3d522765492a75c6ed23f91c8601c8720a9631454a754997823e265a996c3b52659423e249908e9a930b146a44d258af63492041c575010545c62b7917090af00ec42b4fa18a3a3e827c6c5251f19528e15a94a2a92f0ab496854938e9a557a346c65b0d192c4e0358b12a91304b492944d58a3a1352a35c4332a1d0dc61b89488a4f349e40f7546380825562990c2cf26413ad616e8eb4a04b07bc812534988fe4d228a4c52b2291514e2bd9462a3231254a294775898e1dd24fac59913e945762ba91908aef15dc8ae54378a3e50da914c099245147de2c191f6a78716049e149238ae6248a79fc0cb0af63cdc7b291e503ba15240b48f3ea843415c0b494138336429a9dbc03d13594886025837d0491369e024931324423f4a6c5c5eb17c5360e15b82b9178935e61af83631b051af635e8e009a930ddc9db4d1b9a36362c6a482671af1362e131825f1bd9346e6d38d8b04da34ea3ddc5ed0f7532de2df8d1a990f32dc643499b88f6266a9dbc24b04924d4e2df800b0549349e2f592a69a4b11fc9a94cf59a4e33d436686d11a4933d667b86c919e94dc66198e69057635f29adc3ef07d94c763619516a1d70ef4361810721d53a6e2889522998b0d341da81d50336526474d853b19894ae60b481e6a1cf15cc87352899cca39a43648e6aa41f160c2d795650a6208428f8c69b22bd1416282909c9ebb01cc58b4e7b8022006404f801f01b223fc48788fb1eba24ea65ace7b196a397a270d11907024c8a1c4cfaf071213825dbc19f176d32d62678cb4a37f14547e551b586ae532274bc3bb0e923a5c7c75145877a508a891c011003e036288ac57b26b543562d0889521fe255a844d11522c132b628f9129036a32b2832c56f085e4a22817c6e71866043c6f948018bc6200280cc533084d3f8e31190649ea715cc80c4e939ea61e02745c28f273d3636104819f077a47c25dbc20923e1292e3b2957092b315f4525493f85562f6a480cdbd1bb20ab471f4807a232474499144f780e613dc299893a89ef0f141e3806b00e651ac49d41ef92b2255c0f788ff100e252449f890f122e13dc49d85331f9a225c79b8f65176e254c7db83b320960ef44804bb7878a42b43fb816902e21c4c272894489ef0f142408bb711024c741d88529112e24c44a98f370e7213da4acc1ef100e24fc1e28769129223fc2908749076e243c48b920f1fc6253c4a9895907622eda656c89526e12edea98894489ef508427241ef927e201c27b88fb03de24840cf8e931292121c48b8b61a1aa3d420f7c949090e0ed40f74923a246451227bc93f100e13da48bcb61122e15fc2bc892296c315c48da474585fa1eb227bc3c512922edc4a983b1128a12fc28c856d195a24ec6c68b6108ee253c217928b22c23a4c4ab8895113206547db876b072e20ec0da8745076624c427b8e8a995b0f145db8953076232b47648f77205e1afc490502f833e3d447494cad9292120495c89449777159c3c74bb79292243c0e98bb70eca2524274851f292624ec46b8b6123ce253a5dbc47b0ae21d945db8921033e3a4c1db91be976f455c9b84807927e162c5db880711f6) (ReplayFast.packedGroup 6 0x43862bc878321c21352b1bc2f11b7958d610d8d12ac670e5c1d556319d0e40e681c88969d8f1d242c68f8f03363b1a86bc3e108f206d486b562f833e08247b181ff0aaa075c3c9878f200a0b540a7562d8c460ffab15c579203a3d367a68fa0ac530ef4b14920903de33dab14c3bd263a041c28a8204a13b42743408ff4a9af1ec43d7851529ad589e01e8ca101b158961cb9618ac475764512562183de14dc3a685950c8a1d647a09035099227741a9561f838a344ab0ec2e32b220b9a4eec015033a2772b0dc2e327460b9ab0cc4611e913e4e3a685372c32160c5098f690f5616542718f9329261e3c26483990376106477a5619a526160c397878eac2f1b0c0f78f92ac2b3ee488f436782ea1c6c1b356138aaa07fa903c175240d58461069144ac1f14cc3af4fe389063f8ab06c58322421dac39994930f1e0e5477a4a3f947e1e02b05c8d70f0133163618cc50ac6447ab04c5ad0aaa08023efd407091e1f7aacad595236d4d1e8c893472779581e7f180770f7d581669782d717b5493692682e2ac072274a4a4d439e6e350a883d10711d158066068bb5022e30caa99c0092a6557fe6798d210dae347aafec49f0b6157ee2478b9aabf31d34afbd29320b957d69a784b8abe73f0478255f1829a050461955ef88ea57b62a885630f254eee06793ba8427084c689540783a6501a9e6d3cd23cd14fe29183e10d361d2429f55eba412040c10255e98ae646aaaf3cfcf14ed50060e99400abcb118488f55e3842e344aaf0c47503dd43a687488e08f7f1efc4315559abbe5562170c2eb05c250649c255df9dae0e22749c57b0ce629063b18e931ee514fe520853f1491112e34d87630af619cc21794fd10ca235c2254fe38a4601dc7f15559a48a55649b484e6abbb14c4105819f0399576e010800f037e062283dc357190512a6254907b068e191c8ba507ba0f60e6a7c0cf81169d564602394b6908f564442389a0a51b122c94655d99712359c1378e38abaf308c71f82b31b79575679e8790aa1b12a437e4dd7ab52495a6b2cd651bae0ad461041cb8396543297ad2f50629574e6998365190157469b791cf0f21573e6d38424ab9b002400980dea40b014c3049204a57b3ba495e4bd1805e2f42ae5c5510aaa030aae4c2ab1b6d571e1fa9112ab8b37646dccdb91b79570e309941aab8303a43ec8836a75f36f49d78dd8ab7f0f1c1e4846d03dd56f63ac879094870f1c1e481ef0952290aaddc0b91e3219a43ca46338d5e18cc37f4ce58172339266cc50319b156e639485daab6f02e41524ffd8aea3ff2adad5b10df156ce37e860d0e011ca62c2876d0e521e4aad8c6b503de4c3aad7c1d1032e3ea40ef53ad8b164eb26ddcdd718420aac6dd55ad82a656ae18586fc9b730aac6114dad9b5a56ac6dc82ab183936e66dc95ab85720ab45fb55a9803656a2a96c4c52a5950e600780210321079e75781e69b0700540048190997b32f405c8bd699ef040c21549a590822692664c48d079a113a65ec027199232f467b4ce5807a037a664c02719c932f61548cc897af32f46c18cc9056a2f5a65eccbd28722f2a9b3c0fb26cd456608381ee9f5f45647d755a9801a037a863c76d218e19a28add15b20a54976005925cab4f00fc0c4549b8e461cbc323949aab47180c3215599808209222a6c54d0ab21e3aac9c31f023e044c5d84bed863e2fb415b82b51871477e7ac948f23bd2ce659b8263167114162828f349247065c2908922998f006c663558f91761b82a9cc493092225f2a7ac04b1cfe170412754bf8aaa16b2a53c74d08c21eb2754cea91ea1289e5138a10a20f3ffca7a50399eca479a513ca27145e1ea46dfc3971351289e7b58a269adf0f642724547892a19cc2a34d43912e5252613d10720721b72276cf77113a13b2425c57310963a1a5fccc2717f2350c1598be097f30aec1588bf8984f309c6b782af1b7d402e299874d20154fb69918f2f1e214be625290d8988305d48298b3d9d5e46ea58ccb3d022e047c58c4b3d967a0454620521b8a660e6c1bd875ea43317941378be2a403014c130807ca36316f497c511384d22062844c0ad04c20abc40d50858e461c4240cc02910313f2629485169f8b17e4145864c9f2f14cc2114f5b83de486436248cd8bfe0b6c4664f39855a044ca4b91b106593b9e2b994bf03b9151e2a385492a721142771d24f1711380e0e99134998b129c52247738a42152a3b8c7710ee63e4c90d47a783a615fc9f687f6873b38841ce8e0a8c2f089c1148316807700ec77345a382de33122a5c4910b46479a230d5930a96380c0e9855308c216b4a678a1513023d6c35f44618a961d343b583ab1c061e9c2af859514a6344c23083b3077a285410b86bf0336200c8538f6502d2479c52a95070ee20d5449789310a6e1dac2a983991e8240d419f8a271de6529c0e288a288d7563c5af44618a961dac1d58a531a2624bc49885370e9a159c2af85530b2a264c34b8f390412067c10389810a2e038c23583df0c2e3b8c5278fb91f8a121c528908908c13ce63b583ab24562852573c67314f1152eac98e030f4e074c4d7854b14a63ce45288529210a48022a5c92f126226bc3a68e0303a61dc43b9852f0a9629443c187132225152e29785530b523af449789310e9a1dac1d58e030f4e074c2bf87711f2e152c10883bd1f91))))) (q (q (q (ReplayFast.packedGroup 6 0x22243fe887f03ca10fc7d051599d52287a883cf51076e441a22dc58d110a21bc47494fb08b5446e0a08d12a223009c68750e199da2f3415a8cbea12b343cb238cbea0d70a9cb3685250b023d1c7b684b1028605340c1503384ca34fa80bc2a70751060e1538182a00f1704aa94f3183a215f40678f309eb319dc33c8a7e9e7f2f7c1b08c0e99bf0f3452645a3879a29820c1cab123a6506476940838306020c2d190b319be05a40b7817114ae3a0682b8a508b47020c0c185a314b115de15092f50635020e041857699bf074429c90ff0fea40ca2a4ca7b216629f21c7c363071d020e0c18549010514e61dd85388ff3131474045498a9207443fc952923e641ac4c047f99ed2284c0f49457042226e48af84a70d3626ca2a4c9bd14b20744a95915b14ed020e0c1808306cf295c8598a5883d70c9cb20408386ce2a0c4de819b073228d40f58a811e7e263c10791eb19be3db45328a6f14ee188c38d808283d715fc0e88f25131e33440658a6f03c612943fa90c11e8e3b242a88a7703d6425407187f886cf15241b3907f2166263453f820f23d6337c53193fd14d915260e8907f1f7a26ec792898c86cf42cc4dd41838a92060c1b38a53142a541452c8f59230e29427acc9811426415c1d8847702d20f2c7a8911111d10d9e2a481831eb20d9a7d4cf7f12f201dc4c14f7f80e601c45144f599eb25a0a7afc73103193d66a8291f3035206640e9834d1eb229dc7d490529eb3263c297858320ae3d6478180cb276a304a7aecfc329ea2c5a41ccf77223515260c185490aed14fe241853e8a9306a42a48a151442288c3b18f5f143620e44bb8ccf143e112c50c84a71e8d3d360ae922c90731d8c7af8a1b0b0206a408582111d7915262a48a5714b215fc3b188391302345c9578a4f14aa11f434d867329fa582a41cca570afe151c52a883914a205c487096490e263d3452648398196042c0d485811fde29347e194f51eb9112e23e844a8a9347cc54185492c7629da2a4ca8302de066441c8a810b0215fc7bf898f297629943398523035e152480b4f7f82de066441c8f3f9c062a0241cc581255e3fbc4c78f3f14ca1fb47ea4183830615dcb40906f2d05060e0c1857794a60d9e8f98a7c83075a04b41820b06ce20e40c18577076608042aa8ebc8aef1d8c2bf858d0416067c8f98a51223a074c25f88e9110a3af42aa81ff020e4f820c1cf7f0416067c2c0857703060ecca4591592bd53dfe8f9892e907347cc52b4577a00e44721b3ca5915060d347bf8a770aee237441c83669eff29643b2895712aa082c0cf8581030657ac1d98f7ead0b47cc5114f7f9efe210ca555683944647cc50a5681935e47cc4de567fa9722e22b3ec25f1acd59ee0d181d71f9559e66e5835f1aa116e65b3810d18b100e601c85b89e0f3eac0be8f06acef3f4c1755675889238faaa5c827053d483e252920eaa8f396c8958c32994b2cb4652811b177d3f0e7e18f8ca9eb14942c0921f01b23d649e1506588f641929a4c1d1269153ae30586a28f7700e43dd4177807205da912d5bf244941f68c2907ca96304e4a7552e38d9e4b8aa56c50b2961528e13494aca30b0f1c8c2437386e653d290cc02d243142163a59084a76f049c9db4fa18af23e82a35c5e529454d9e02490cca0f31284a3546ad8d624d9c2b190788d4f448435386ad295207bc79e551986f2552a817c6e9205d3696adf95188bdb09746d241778bda05da931c5e524c53a268f08790974b2e9474481132a8d59ce05c93b49d033a049da567188b25572593c10f164d59be6ec8e3f0dae38e2b36d0af100d59ae1de8770acd3401c7a8566786f2599a5cccb991735599e1bd8f10accb041c35a84a52445598e868959b833e08247b1959aa8971d243b4883b10863ddc1c883a328961e928c2c5c30baa4612b30cfb90f653fe61e383c92bc11dc63b88ff8a7734ee481a4f1d8e623c741d8544b84a60a74a2553b98e9a593439c8725277135be1cb853706aa52cca608f030b82025c6b753b98e9a11849dc5491a0fe261a9d8c20f276137866f08e771ca9511668a8cc106c2340298fc3b1078a415c39885850a5213142ca874d22421daca48931f0ebe196c4048f03210a176ca228399036e2a9477a565f89222d82b2ed05706f23fa2b2dd0f9130d31de3a695e528da31dcb26c5290e6a18ec3af552f8c8a593251fc4a5020e45cc87745498a9228faa14c5290e7254ba8d2c7512c2d44d60658573292a225c79b91a487a70f4c27245478196151c89a5007a85223a20e7c555039e401a958c2092561596626294191dc1595e24584f8acab09946ce56538aaa48b2b28c46f03dd0c5611382290629584eb0985aa88bb146c23c845cac9f1a6ca9d40f183de03c2898c58b2261593604b84af2a45592e3a7874b26a959260658b3ca30b56c41e4918503dd591e15d8bccac8b158410356438c5a480c0405641891e01d4830563f82ea2cf659e81dc9e9b05c42978579095619143af85112a46108403583cb1e9a06aa987c645204212bc9f486ff0e961a0c987563d8a0e14543af4fdd8c8a14cc7ee563b8a3a21e28afc74922bd505ea0b804500360362b1cc1d320a547c63a491f098830744620558f839e07fa3f0d4bf03fd0ffe24a851b00ea188c1e690610fc20ffa91cc4890d3648e4ac75409a8124f4a9c6c3352719) (ReplayFast.packedGroup 6 0x359c61194af1e2e09845028e40887f2e2401483ef1ace0aec21f8dd9023209ac69388150fa2195e3e380d10c4b001403e443f9ace0aec5c4802907de01542cc84471c62103c71c95d9243220543e892c118d252c472086c924250e7e6de80ad073e31a409996b31c821b4430392cd104e22ac312439f8bc602b421f856f006a2ba45768f010f9e1f2c3dc8851104656241e7829f259a36748b086571c8222541878889073e3882b5bd6ad184534b62ff82d11a595ad6a35826d102a205c3e888911e024b2c6348e4102665ace37391fc9e1b3c3413195349e1b19547868232ad6352c417c8c691b3a098c457880d04655abe13888ab0f8a4b2c03e85011c82014cacbd59718d14b666118dd9023200d46b38cd704d608cc97e8815000a4b62b56c4451c615aae1858e40a9fb57ac02a859929fa38e490c880d102a208c3e892c118d252c41788e41259a36f2a7ec6f32bd601542cc8aeb15de17cc98d8dbd29fa03443e78811254e09741308d9d0c2652b43ab8418a9fb042c08684b918d211a4a7e56a985ee31a2b53c13301415a3e6b3823328d65a3ab52d69f09795a8e9668e40ad43010402b924b05220282b4fc1491a254296306829121495a760028e34958f09c408c8ac71b7a00a41fa85e3259648144568d9d0f8e52bcb4dc30318d15a660a584bcab971b1c02a8599088e38c437a86ed1c825a6422a84b5068a0d1c2248e291dae572ab4cc6511c72181c5c484491c523b5c6b395d90576349c06b880cad2f0a9c90c55eb815a02acaf55695ac4638c2b49c599097a5a462238e30ad1f097c71c968da5d23672b45d27f1c515a0e7188e3f0e02110cb4156898bfa43f2b43c3f707e638e4b41c2d91c5159fe63481291a2559be0a38d12ac8f111c2228e3f1fb638a2b20c13b1a2558ee3478661275d58de0a18d12ac470534689560baafe111471f957b1c5157f60628e3f05d657de2248e8eabd758dc63455cb9ace0aecb11557f888e112471884111c51554e634953585ee3672a7ec2f71c8242246ce499f92ce267c03989d4a88f098c71c53e38eae01929dac30b18d10a5e71f8dbd0ca609741538297051209f471c82e91b3a493c30487b518d14b06055810d01a11f5e3eb8e389d9f02d46344e8f9dae38a24c8cc69115e36724b1c89f171124167208d9d0ca25572412c3ef09691f5eac48d9c871b0bc46344373822e044c7188b89013612f202ac90500aa27b41c68d1304160dcc6ec88250fae07ec7108f9f29f51f5e63487d712d520961b98dd9095638c4771896a8faf044c08793b486e7344c1058339067a037461187d718d207ec17f82f105ee0e747208dbd1b3a20940528b892112359c7688ecf06e638a44038e431946133c4b1482581ba308c10584ab1c6220945c4811b12d52096abf80430fb7111471447d78fb602945c4810d0fad1f6e2558e31022225aa3ebc95f12da01dc4b346159a262e242d3c1c50435015648289ed00aa0e361068d1280ab01546ec8d1304160e34a7d8e2103ee07e40fd89ef18d22bac577896b13e61254089810f1ea238c45c48c2311d2169c2d29535007a3d94a04840901b2479c3ea8517017627c472086150fb50e364f783bd00aa37646898aeb15de242c487896b092a1dc41938e310b7e17044e985a5071a07d407f8107086e26442b486390ed64f8cb37438d9c620ef46ec8c691d1e535c089810f06b61b0c5c48c23073a264420e8f192cdd01564f78d1300aa07ec17f838c8fab511c4f9438d9c42264ca7d405598d207a41c6805529f6388202ac2fd05de0bd47208dbd1b3a02bc02a87d501da1a6c4f947d58caa1f5c3ea87b9104a4b0414f825d13a30a9c1a4438d877a388474794d705f21b0c6ce81ef13a217041ad838ca9f70edc4f9548ba98e38e2a2bce292cea308a9f0c52d2bf94ed65c4953518451f860cf87e0950b11f42468a84a5eb0a84ae5427b84ba0a54149828704f638e45c48d671b3a179495392112af144fe1308d9c920b241489f89eca4634d8407e86b511661544281906ca27f44fc2978f49245758642a9839720d9471e4b089b100ea26a289fd1c7227d3b8e08e8117023e3b8a4e5c26704be099471c967f1acd24164e589052456567a916c9c5079a2722915c5832b2a270c8e394a12c1a1cc44f1818d108e328a8e3c3bf245544fe51183bf246105ce0b9851d238d40f61578c22940b0be46ce4905920a270c97a83b913e524164e58aef0ed627b4a50858319f60e5c7c98731296624141129439299127463b8822b04520e72072c96b01ca27a24e5c9cb207a2744502922d227e38fa573cae714f544fe29b95f8940b274450393b5140927464f789f1227e274297ac3bf1c41272e4e889cb139a273c89fc67327c638fa81ec9c325ea27b457489f113de15ec0ea91e71496235c4f4913f094e10b47a3903d27c126464c884b71c614f8e3a6852f2bed4f864f889ef13d6279c33983cd1c7e4f6c71452f58422344a8cbd1e7232e4c12507c57b18b928363398a2093a34f844e889cd14164bd450649d1941e15ec9f193cd13a14f8e8d98c5c9dc731a47718c22a7c34f844e6901514194f863398a0f941e40544e753b59d26282297ac57b148148b69f18a068f6f1b5c1c2c5df0f6d0e0e1c2838309cd461e217869b08fa116a8adc47d29f921fe0b884bf03a615fc8f388d711c2)) (q (ReplayFast.packedGroup 6 0x1542cc8969021e1124abf8c691c5212f425a927f249509f60548c231c7e376415c80290232111c4b48e31089257f41738e2907de103c71c86d70bbe09c490289711b3a0c1437c40a99c7e0154054827d028a04ac09e8e3118d22e2414b927d059e4c846de8e390bbe1b541fb8bd91b3a09cc76896c8852f359c87e82a7056236f405c80df00925b2213ec0a91c7e01542cc80dd05820b3c6de8d67083e493c01e829701b21ed47188857116a38e41318a0504f922d69f58e3090af124c4b347b5987e1ed220fc0dd059e359c1608dbd054e16645c490fd1c624acc693880d10464b4406e82a7059e359c693880d10463b941608dbd29623904a6d9534815302a4b2080a9249e00f46ec8e3f00aa166406e80d9017202ec171890527ba38c477186d912e211ec877896e815338fc6ec8b89083e49f46de8901008e02a4b1b8e310db2042c45a82651b3a215c6349497104620bc19748578622215a45ace3f1bb22e2420f927d1b7a240402380a92c6e38c436c810b1e7231a442b83111b3a014cb65832d07de20cc41787c5104601f400192e490af38fc6ec8e310db2015437e847b01fa27fa054c0550b32036405480b518d2044c028949710521f6407381e92bc5107e5c48dd91c7e359c016826b056e349c40a87c7083e58dc6ec899707de1966280967e883f2e2471f8dd91ace0adc1358d27102e224440a87c7005a01542cc80dd05c602e406c80491c52110c718841f1c82196471c86d7298e55e428095968cb31bacaba84bd18d20fbc280441f97120adc1358d27101e20c44068ee50d9a554a13ec5e51c6231a472086cf08b2195474888b5115609f412e961f29c509f6303955d0c5236741f7827d194100062f286092af2229c4548ee5101e09540008be2837b0b2c6de82a7007a2bac577927f1c52215c72086e50932102c20f865904ba1d5c0de4659a4fe38a4248865890af1b4c32c825f2d1906f60de85168cb3470c407849325a5036e6b38dd9007a19bc062859908ee04fc8008e3904da215c79080db1b7a4ebc05493f51c821b9c82184bd0d222d6c1f7865890af166409f90011c7209b423b866f018a0a9c1658dbd27ea390437391fd097a31a41f78411015e196671491c310ae20342b691611046225c14f88670cb211429fad0011c72179413693f507de10449658e291152203c8e153f5a00238e4368826d096a3f6c22a8e291d224fd48e150018dde4002b50c65b0dfd480e5c48e29298e480ab4dc6e72085480e01785e30a02480c965563b9ace17945c480511bb209ac0168e29298e140497e87c10f924ebc77288912b124b2cab1cd9d060a3902975cd671bb217cc37793670d1e410c71486611c8217c46de93af25d64aa295ac3ef04d600b436386e50c92390451282cb1b7a4a7c1968005256954e62f2826b005a205440b87c7112214049658c692d663902456cd670bca2e246ec826b005a12f43738e412d1238a4a6392cb114e22a44568ee5101e1f1c1198501275e5b146344ecf9ace37642f986ef1d9e0a9cb1d4ecfa6ce38a42f885990dde12f41f7847704d600b433780c5254e215c40688150ada458477288230f8e225c280886718d21144b5984311c824b34a13969b1b7930fe12e813d007a2bac57794771c72098c6ce81bd187d1ed601e813d1d7236f415885eb0ca651dc71c87b507de104471496b10466390440b889125911ed6a3b8e39007a04f475c8dbd2d321bb472086071d9e26640508c6900b61ed46ce4ecf807a04f475c8dbd04fa0d0c6ce80db0f6a3b3aa3bc6f5083a5a629eec25d007a2bac577813f27ba36f4a3b8e3904ce367402d94eb837a028420d9382a8ef194c09f841d25c212f425a899900b61b1c375845518d2367472094972ac653aa482ce3f1bb2166406b8e310db200f49ee8dbd1202194c48283ef28ee38e438085df2d8e54e413b8d9ca8ef38c471f93eba4fe5b22482c59901ae38c4b41849881af376401e8e3f027e4a8471485e927ba36f4480890507de107406b8e3918d21b5c5ea8d9d00b651dc6894905827e38fc25e84b508aa5a8463493eb0d8e0a4497086eb00b62412970c03d027e4b82b65ced72d93110c71440d79c7e38e42ef8dd90dae011c05a812d01b60b1c6de86532d8e36741888e410df24b2c30384b9114e115406b56c78c1218a44488820a86b509ca1a94eaad8b509cb4dc3031b39554ea138d9d2d36044c19649979bb238fc7189687088614047148c6905b2344c71c87010252265aa51c2ed1b394ace6b38b8915d62bbc12e95d904c21bd46ce84b9097a184c3ae94ad07c64aca964c6c925914b469688c68a1fb359c5c48aef08ee110c714804921fa0974aec826105b2104c2018d9d2672184ca5687571df943f62f58b89005a349c40a88170f8e224424990fd0bee38e41fb86d5294618a46ce86072d8543f65c490fd07de01f402880532aa55b0e17c8e40ad830cb4419882f1156208c14f85b50b6e18a2b5fd2631b395af624980d0ad3b00a43e887c72d3a0342b5dc02925824efc28052019ace308c5c480290bfa0fbcb5c9201023638c4a7e840f0bca38e2b5ccd6717120a9c1578bc71b7a390433082f1263634f463486c71c7257642f28607295e480c3145201984657ac6b3802901a21f3c3e588110f8a208c90c8e392d7231a417b92011b395ae6378931b1b7a) (q (ReplayFast.packedGroup 6 0x18f6003802905ae037421a8e3117120154b43849113f21bc41a395d913a910d65c48d67005a00a400386f301a2308c21a83ef240238a42f894fd054e0abcb5c91e11b7a17ec2f982f11c8638e4aec8c69295e1f0c40794dd29be0d748e08e7f194510d601480070de601542cc9623097908c60169003243103460a280a985ae0372014cb89000e01546ec80a90462308c0688e310f9200a471c842504e21b6c1e293a10a4e3d9c21483e5086a1a8c32c86611b7110d63e483ef02320a9cb4e87b480532e240548231184603440038dd9086a054c014863d1b7202f49c8463d81a238c46ec800700523eb472086d3015208c461187c92d5a2784a288e2880532e240548231184603446ec81190052001c2ff8225054e0b2432b96ad1b7a1f2c71480ad10460f149d092cd1c821b9430692990e523a3221ace310f92376408c80070bfe089402a88f5088a11ec2488e2912de25c49d0804f082641e432486e50c7a4e1c12691370e5a0b242a884352a323ec23e4ced70fb503465c48dd90462308c08c80290152001c45683ef01a238e413887c9095e34acae289048f932e246ec80a90462308c0148119115a034471c827107de001c2ff88f312d25a6c6dc8e410cc21f243498e29274242bc1be87f291e70464014800700aa166415382c90cae5aec6de87cb18d202b441196b32d4503461f784771846001c6ec866f00aa1884377840f1a5638a46de95c5015a03443e787cb0fa22144411883725364b342da83cf22c2226c45f86dd065d22b65c48dd90462308c08c8029000e02a42ff8ed71c5217bc71c94c70bc65abc3e786572d3639043e4c6d1158d195e15382c901a202b46de45ef9846001c02a85990dde34ac2598dbd2b8a02b406887cb10464b347208ef508d2097413c8990846302a46ec8b89000e49f416e8047237a3ad46de927121e631a411885ef1c62195c2128da727420f94351865b0cba1bfc7f4937a8d4717fc11295b90d25196623d89de8caf3eb413c8e411b3a1b4c32a8459286917be054800705ba58dc06e42318152001c16e804701be02ec06e8b8900aa58dc7189687092227d49b089f8815337645c48d6704d602a4085823107de195c71886591846335cb4e881528d64a8c2f78e388cb32e2405482310cae0fbc6b38dd90d4638e421280490cb20a9c85a93ae8cb309ac016865924311a8e32b8e311bb2359c135800700aa17cc35182a7275e34d4ad495cd24e202e433080250d1e01248ec944d0ddb11ec4eb46a387de359c135802d0cb24a9c2f7c5ef0eb2390a32cc8150f8e196232bc3ef021637646b3826b005a001c3518c2319ae4b64714840f1c721794a3596af102a1f3c32b46a39bb2359c135802d025a31a428087c10f861f24772880f11221a8c71c85e5243256249659563275d1a8e6ec8d6704d64d9c9758e29054e08ca118c0a9171208c471886a319ae308c0858dd91ace09ac02a86ed2d3a12443dac83706591bb624580548d4708c47188b8900aa5a1c24889f513f245d41188e3117125a1c02a849113f237646b3826b0c8e2752118c0a9171237646b3802d000e01542cc86a31846335c1188e390f6a51aa118c0550b32001c05486a319ae308c5c48dd91ace09ac01685f30f6a4a8c11982310bde38a41ae8e4327b63f4c7978725001a46d2351c10b17125a240968c690d4658ec71c46a380a25a247148dd91ace09ac37792eb09660a9c1658455046636f440680af254902a65c48dd91ace09ac00380550b3202a46118cd7023225a44b386ed07de4b6471486a31c625a74248881512e251ac3248e388d470fbc20786a28ddb01542b780070cde16644b6848b0a3e38c42ce84bd112e1bbc34388671eca38e44b983f510bd02a66b38dd91712001c02a80dd054e02a41f786ed1c623b8c23d849112de25c41f192b52b9d1bb66b38dd90b323b3c351ce392a724862054cdd91712001c02a80a91c623b8cb43896c81532e242cc8ecf115a38e2003ce3f0152308c003969084fb04d468940078152308c71f800704fa359c950885684fb015413e80070152308c71f957f0b3251dc71c814b2d321b1c3768e410d460974b0f80a48d47181c2ef930d2a01001e13e9623000d10fe2248e29081e3b5a003c43f0152308c5c4802904fa38fc61f83ef0d4631a408688f3089238a42078e3917b20974768881d054e0afc1be836b258236f46518e0b0f96056c0034bd98bbe043401494af12ce1f0c13987cd1b3a4b0433b92048d472e2413e8bd91c721a8c13495348d4709f471f843f0152308c2248e290c0a013c35182a7050e0932351cc3f07de38fc5ec8e390bbe09f402a85992962390496488a7111e181c3648651194212e422a86a2994309f4650833d1449328619c827c987f09f40548c231c7e01542cc95cb09792f6613e80a9184638fc02a86f52d26265e2078856887f02a4611827d1c7e015421f95cb2c465a4a21fc0a9184638fc21f8857889238a213ec0a9184638fcb48827d10ae5a7c5c448b58dd6429242bc27d0152308c71f8dd90572215c45a83ef089238a42078e3904e2241614b96bb18d122d60548c232bee38fa42bcc23005238fc6ec82b91ace09aca8087b5902a1f449608c69052f04dc689427d8152308c71f969104fa2e240548c23052e0bac95096751c510a5e13e8b890152308c71f8dd90572) (ReplayFast.packedGroup 6 0x1d163a68745223d259e42389ae91e7067c10347e58f221ccc670403791e600dc1608615a2360d2201bc8f3006e36f471f86151ace0b3c9bc81210f223d6230ac2b1282900de4798e3f1b7a367400380c5063e0d2415382cf1ace00dc1308614806f28c451789790ae612743f28ee7115e00dc4068d8a920b448417e8fb691eb086c10148f391e60cfc16080dc91e723cc19f82cf01b923ce19c8e3f1b7a359c1588120916f17e445b46a58baa0f24b0b86a49197232c71283f71701232e1f883f3170922b64568e329093212471648c58a6e0e6a455c6090bca189c90892a288d722ac23548b598ce2eb415d8c4a9167356470f82bb182922b66af82b11b6d22ae455826304d22d3a455cd5f170a09846cc484f898a3f22424cdb505623572415c1430aa616a23f3c3090ee116e62dc8bfe838f045462c41b9838e06e428b4711844a3efc7c8836b0e211f26009800b0145196632c87c8837b08940de47e194f6294c2698a708fb751fc50c47d18b2e54fa3e7d0b9040d196608f81191831042632c8b83022e2c8202fc10900be232a3e5c20b0fc11f26587811d17351ed63da8b0f021e2c823dac11302322eb202fc05f02111d9e08f8d0a8e8f3b74a13472d8c261d749f1472180b600f409f94ea8e2f1c5c5a782711abd1c5e136826b17091c161f784b68ddb000c07446a5878e5782351c3ef07b1196608f811318c5195e6b38261140917be1f787c5089238d4714840f1c61135e9748b88878304bc689439f861636f210ec10f1db506f630195b082f3015cb53415b883a22d206dc05b050a4b8202ac30f1eb500a696193b4800f001c01480db1a5a036c003802902b6308c6b381791c6206f410e8055055e36f41788c690222111471485fd178e390475d84592cde25ba02ac21d02f238c40de80db000e00a40ad8c2300aa196422283e30926582c2488e2912d20f444f08131178e22ca10ec1791c62359c003802901b6056c61180332bd6015415382c32d7a36f43e787cb1022223c2228e2924fe38e42f292a304c6367417c8e4125c65aa20dec0070052036c0ad9647184505e66b380070052036c0ad8c23063e01542cc84770de6052cb4c84b9081205e434881bd12e225a41578dbd05e24c6c2fd8f45130e458444d88bf26861a5caf741bd81b6001c6b3802902b6308c0668179005201542cc80db000e1bccb4c84111c521024a3b8e39029612e423b815b184657ac18f866f13c206f434b86e12c06230a0dec6911c8206f423a94c30aa2158c070868e837b0bc47868dbc82f300a402a859901b6001c3799699082238a41e094771c7217940a584b908aa0fbc23b815b184600cc10e95eb054e0b0c6de96b11c82181c32a8f0d18d23c5c413882b10222144452884928060f3c352871722c21d9c3a388c5112a0d7c382415b85ae135a06dc029000e01546ec80db0bfe01040de8e39073e38c477186db0d46056c126809912e211ec37f86b512dd056e06d85ef073e00a400386a307de5adc71493a1099a308c6ec81bd1c7238c436d8ee3008217fc15382c91b7a02b4b60825d28f20d749cf836b1946382c018815b0cae1f9c0bc46a38bde308c1cf8e312c8e00a22f7c39f037a036c014800705ba3ad4351809901b90e7e01480db0082001c2ff87210dda0fbc01480db254238a400385ef184606f471c85e308ee376402a8599054e0b241cf46ed800e036c2ff86ed00520104390c28d04991bb601480550b325a94003802901b617bc61182c91b7a02b415392a11c5200d40de8e3900aa166436386e71c824b34414882b0fa2212432b8e910216115425a45ef85ba213a0dec0db0052001c981927f05ba38a4b5b800701b600a498182dd184649fc714803500aa1664800841d021617ba06dcdd90052001c6b380db1c6206f46118cd700661114714927f1fb638e41f786db28d609b49098815102e39043e888911e0255e4acb41bd9bb2036c7188ee31ace00a40038055249e00f463481bd1c72179436d826d0d460fbc39080dd01be026407986ec8e430a9c1658dbd015e0cb4419882f1156208cac286288d4737647188e390db600a400380551fb638a41f889f922ea27d20dec02901b638c46b38dd9000e0154b2081bd01b9036e6b38dd90052001c02a859901b6308c66b80330d460fbc20e8e390bca5ad2351cd6700aa00a400380db184600cc66b8dd90b323f6c714968f102a1f447808c69026610d62d38d128053001c5c48029086a0b4431e8c230d4638c408d87c907de5ab47148ed1051609cc71c91131b391a8e0038029086a17fc16886f326ee1a3c32e87212c461a8a390d3a11fd242ba351c029000e1bcc21a85ff05a201542cc9377236253143bb828b1f8a54441268ed107de0d74399804b1c52390c3908ca28c7b17fc1688bc71c8249f40238eb5264203446de8f1b04ba09cc71c8e310caa31a46ce86cf2ce110d60148b89000e01546b384351c6218f4611872d1c721a8c90087da8e5b2e2421a8e310c7a308c08d8029000e57ac6b383f7088a08c471485fd2d711a8e37885f31fbe4c6c24c8d9d1b7a42247208fad06823bd231ec4351c622e246b3802d0052001c16b80dd021604ac63480510c7a0fbc3518e392bb2109403e80490bfa1f0406f8bc7111e02e472092e31b791a8e6348e31000e01543788fad1c823aec22c849113fd)))) (q (q (ReplayFast.packedGroup 6 0x265c6114127810236f471f80011ace0ac40938dd905c61b5c71c8283144a09ac26b41278002049c71f827f1c72020436496c2824f36f471f8d6705620204000812105d2049c51796c30d921b2c71c8e3101b6051420f41279b7a38fc6b382b102420ba400096c31c7e020400086c90d9638e471880db028a4aca059c83310224aa2058c26b04da0a92040c001016209740e3827304f209dc4808b89010231a41888e3f1c72177c6ec825d1c82181cac3832a816336f471f8001038e09ec6ec890102420b9c058831118d2525c411882f06560cbc089811717124f7471840b1838e09ec003890102420b9c0238dd91b7a38fc5748aed00023904a5287911c860dcc53c8a7f0ae61de41c6810b065e20cc41787c510464b34a4b8003000a02cc0588c69111204b409388951c622e247e6848b00f50e36000827b06e637645778aeb1316344c10d85a7037607245c4861d0226506c634437395de2bac39686f8854b135c71c427b838e38fc6de8007000209ec1528c230566048419b838c854b0b3c30a427b9b7a38fc19c833f02420acc6118ad9262e16f412d41c79b7a38fc6b382b102420b8c1748e3f0562048471f8337067229e468985a7083d042638b8d4516ce09bc6e840d78212071c5b34029854e0a92000cd9d1c7e000412e83731c7200a46ec86d701ae308c15c812105d60b9c146821d18d22e243a396aa81af0dcc71c8e3f0052376436b8d9d0002097413d862901ae1c047188a790f6a0b1ca3393b702164af463447b59c7e376436b85df1b7a2404329848b2d8d18a613d83731c7238fc0148dd90dae3674000825d1ace0adc4b78c69024e10d213dc3731c7238fc0148dd90dae177c6ce800104ba445c5c440299c7e0dcc71c8d9d0c12000412e827b184618a41448d6705765404090880d05d23b943da86c9005239023dac2bb115518a60008b89050e09ec61183731c72001c71f800104ba359c15d812106860d04174899118d20c2c72086c9071b032c4c5427b86e638fc000827b027a0a2401e8eb91ace36f415891b884f738e42ef8d9d04ba09ec16780471e3631a43da86290daa0e32314c60917aa18a46de88a705e63b949628e408f6b2e241fb838da9d238c213dcb891c72367412e8d6704f61b2436a8e411c620bcca588dbd005631a213dc7b504f636f41798e410ca20e3412e96712aba498c718845507de0cec25d427b97120974158802b024209ec634834124a6531a3dac347068603721b9ce3f0002192c3da8dd906e6308c15c95fd02410dce71f87b51bb220c436c8e310d9a3904000864b0c8e09741b98291171249f40408c69025a4602040cdd91c7e36f44808653010120c63da89bf00010dce9b38e291bb238fc000825d1ace0adc1198121101e0b8c418830b18d20ca4689810b06e6086a4dfce3f1bb209744df828f1acd26fe15b85eb065620cc40892a704665a2c5c44497892e26224c8d501102a1f1c22385ef1c611ed614a800080570ac401545b98f6a16e24bec13b23f525c6774942692d322bc77541c7838e373a4b1cdb524ee30622f7c333295d0f0670d811b18290cce1f784bc806f535c540402b915e20346934001806e38fc6ce8dd912c600ac71c86d70bde000402089690666308c1e0821d18d255fc0bc43c19bb2099c6118e3f0dae38c408e8edb12fa0f0463443339bb238e41338a2512c638fc36b85ef000228ec2ef80d7058e38c46de83330ca60fbcb634969806e36740158e390bde376471f800112021eee15c927d184500066ec82671c7e1b5c6b382b7144a0bac000832b07de20cc4cc87b92b1231a22f7cdd91712099c02987b71c7d00ae01b8d9d12c6376471f87bb00562e242f78a310db21b34718815b1c8117be0158b891c7e376442b89630f76289417585ef1c62107409f96268bdf1b6451d8333082e5b22199c6d9091628e2015c963000e37643dd8e3f10ae25c40158e3112d2390445b840f1c52556c0158e3110ae1eec4b48e41144a0b1c6de8653010231a4234812d0971020608992ac8057014c3dd88570db2047c51d87470666390441988b70f8a17bc1f7807d010200ac7558fcc92e338fc6ec88570f7628946b382e31a4e20344078ee51062509c720830b259e31a24b4c6cd0e8d1eee12f82651396359c5c4835d0bf2518c9cf836b1c86328c705870313220fbc20b87bb1c51258e6ec8e3f0d8e25a471c87010df218242ef826724be189c63488a71dca208c4b189710616035c6de9557184525a66ec8e3f0c8a26444df8b8912d21bac7189683088e308a4dfc6451322215c36387471c821bac718811f066620cc4088d2708863a3c6b3499195de2bac12f82651396359c5c4839700821d743ab80a312e701647bd49719bb2099c71f8d67056e2894171830b18d225be76e958892d338fc6ec8857144a1b1c37e8e41083a26fc6348179133201041754857854e0ae415b8c23260e359a3f2c04126d100de01b8d9d1846215c4b4896f1c7e25c46b38a31066e04843f28675146525c60199501102a1f1c5188a2f12e22e240a5969092e3042c029807d092e5a524b7c857006e308c003896d819625e24b4c007006e308c4b48345019e04824b4c857006e308c003897901920ce451248579c7e367401b8c2310ae2e24b37843490af09846b38d1310ae0534b4848579a26086c1cb881d10ad) (q (ReplayFast.packedGroup 6 0xbc6ec8b89000231a4028803701d238e41388a310da2390432d83050c3202cc2ff8eb500aa308c6dc86c508aa17aa074c02f147200de5c48c6900a200bc6ec80011b3a099451880371c7256243688609103e390412a87c7054e25bc75a90431ace17f401694c700f900de5c48dd91b3a09940178c69124e24a402880010be61a3432d860d1dea17a418488370e8e3d6a017cdd9171200dc017810b023e039e7188d13042e041c25c402f806e039c18180e7005e38c46ec80e91c721b6c12e89f91711039e00080e9005e38c46ec8e390db62e241fb8a61084a17f412e8d9d0536256472088570242039c1648dbc81d30a0c00085f3005e38c401b825d1bb22e246ce89591c82215c090839f01cf014c000832904aa20cc41785b30b6e204441192a92652359c16e8c22805f00dc6ec80e7062239040178e390da20a5c4c5402f806e039c18180e704f200dc1888e4104ba37645c48dbd275e544c94e8329025a001441987c5005d039e01b825d1bb22e240008d9d00a6039c71c829b0c1234ac12a82a71b7202d4096918c81cf2e246ce805300023a8c01b825d1bb2039c720860b04aa0a9c769828f275d039e32d860d08d20c2c36283130cf6185447c812d2a2500de01b8e391bb22e24634811300a20974003800101d2390436892030c0e29e419885fd106620bc40887d3111e27d46de8655015e1a8427d80e681d316d45c48c69060a1864000865b1bb2044c028825d016617fc074845500aa1b122dac0371c7237645c48c690226014412e80011b3a3a8c95e86090da2095403f8e40806f31a412e8dd9171216d4720868d04f202cc4148e310da600da414c001016619842f9882905961a3a414cdd9022601446118cd71dde17ac41984550f8a20c4259468d9bb231a472080010be62e2408980511b3a4b14428860b103e38c412a87c70fb20a9c4188ed31b7a02bc4ea45b5971231a412e868d1b3a09e418280b39ace37640898dbd275e4ab419485b501651a3630680010cb617cc6ec8b8918d2044c028825d13960dcc2f482291476176c0e3868c8bd31834000865b1bb236f44148a85054e4ebc34682250bd12a1612a85b72559272e6ec80010cb62e24089805104ba20dc4e58fad1477000415382cb059209541948c231ace16cca2f8832939709744e580e894732bbc575872c944b04540868e3101a2308a070c0e1000117be00080d118460abc95188150f8e17ba4ffc1970a42436a4fac9f5000127e6198883304ea20446b393af243127d63308d2b0d1e5a5c6b345eb8156570477740e99bb200046de80af01d21f4c41783291b7217ac9d749e184d2001caf5881b819e206a4efc00101a2308caf58b89021a09a4029889f1032207c1f787d913ab03a44e5c455096502a6000812b015126fe00080d118460434af5805325aa207c3e387d9295e03a41f784551a26053425d42559dda09524cbc64d13230a9c8d849719e324eba4b7c2a71712308c66b94af1da2531a3a3c3730a66196c1f1846f20864a6421195ed0e8e1cc49898452906f044c132800110621f1c41b832912d30a9c7d64959823e214242bc00100ff0a9c821402f897212f408383ef081e38a4017807f0352084a070c0e10d212146369897090630fbc2078501005e38a2414cdbd1b7225a23f3c00d008a41ea2efc8cb0bbd1cae2de872a8f77074c4ac47b59d1a03723bcc99b13391d1e79e95ec8e57171c349471798ae0abc625443f887e2c3a0adc15b091611ec52d406780ce369a02ac619044e1b0c02a45e98bfe46f42f485da8cf71b0c1898f5a8cd71b0c0f782290fcd19665438a8908f22a32314c21502a918763a6960e8c2b196c11285ff1eb5058e0b183528bd751948de45e98e563a222efce2b17060fd471145a789222a1226bc0a526fa14cc0218420887f2d941578b4e883f010412743cf80ba10821e4c5290e4a1d7a1c6c1a324c10dce1e383c92ca1004e0099194865700341a942b581723fea158cabf15aa0ad455042a5977a305c2678c2084f719645b38bff0236373a0adca5f08f229a2070d5f502b615442b180e0838f1c8c744415b8d1e197cafa41279abe306c1578db681b735646d882af182902c663c8bcc80f71a2484e403b8be64e9c97d40018076000413a8001007601ec18280db058e308c71f82ed1bb2390436680b114620a8c0938e3904e22e24abf95fc824f253c5778aeb044e184c2fc864d0a663efc03240db9c7e0bb46ec87bb024102c671f82ed1bb21be437e885702420b1c21f8c22807701ec00083050076359c71f81271bb2000472086cd04ba376415b832b10660a044088d27171100de18183011c420ed41db8037143d00ee6b38e3f024e376415b807b00020c1472086cd0162289417580c5007628ec00385731bb20adc2f583051c8219443668ae915da0cac33d88331022074c3b291af0f4e19ac3fa936d1dcd00ee71f8dd90bd60adc1828e410d9a00ea058c0b11acd00ee37c86fd06064d9c06d8c691c522e24089803a816302c46ec412780f60bb400040818576308a03dc0071c7e00046de80810d8e049c0e38dd90db21b5c3668e311c7239040ad8279116e0c445c483ef081e31a40288e29015e525c08985e9005e209c41488510f8a1f6422483cf00f656bc07341c7824e020471f80012d861b1c36486cb1c7238c430993211f8a) (ReplayFast.packedGroup 6 0x7447c7851b097e3a5c4018ec70d2e4eb41ef846d1365168e2d18a1b14ba065c7c78523072a20145168fc12749168e0cc918f212e285a2a3cccf0422428c2a2867b134e41fc4b04545a922286a074c0eb105203a468b94d5041a43647b684770a8a17bc4dc45458a8a299c52e8a7511b229ca2a2c1710c2a1d8c2a3867301c2151446b883914b5151e28e84bf0b1a168c5308a6b0e9206648678fa081d303a44dd8ea9137103a6075857d01d2599c53a89870a8e29ca074c0eb0236032c4c680e9131520a6075857d255e599c1a0882912c2032c1ca88579362258424789b50a360f3405289a900ea42a44d984a5162a44ac5ca4829acce4abc297867b130e297440583951459202e29181990e92163478287eb0fda3cdc51f91e514ce150c7fb467b872a3ea483144d39306032c33d4341acce14bc2558645072a486c1d68511084210a4abd83390e0103ae4f9834101d6284c253852f2a0a54a42c1906d29a626844e189e70dda27a4894887510164412075c9f3068227c426989ef1d2603aa269cf25255e333c4d089c313d6065c26989e30c7a279c1e6839513a601dc3df923113d118f629792af1e4a333c25894850c8a0e5490d8511084247bcabd814727d10e3e9ed93a126a62fe2054c51b01510d064f98829068241bc31e434193420e3c1a0481f82d2415c423438f90520e3c4b589ef074e037409080cd064a30341ca8348871f27cc4b5881f1052284c252905f1ed2268444989e713d254ac1cb90f513d6278c43788710c5e20fc7fe91bb0e920eec0cd838e903f20a44b583410352417c1d3839501ba0484052881f10a3033458b4829905258cc4d04837894a4be42978645038a3d9a419c39704211efe29187bf283920c65938b16905327cc1d589f110523aa44f74829833225ac41489e71ea223ac7e08fea905325ac7f78581072a3d444f589d311d61474af9481f835201c44cf481b899a05c44b3481983a6079e1e6817103ce3e82408c6770fb30f8475b46158c2a29fa01dd50b0f9600ec25584a501c601ac532845d14dd1f562918073091e42ea3e9c37b29251f162cc80828e8f188c59846ed8faa27ba362c05b01451a863b483a28d1b4bdc18d453b8a7614e233dc1990a3a05c47d281dc8caf14740b881ac8cab1da429c45778b2244647c684051df90c5618a8577004918f680a89c28bd729dc3b185ea8a8b15ec8dd915d10f6151446e87808bdf26f44dd89b3089617ba30aca8314ea298cb278a6c8bd729dc2f58a668bdf26f44dd89b1136a458c4d945eb8d364b7c07045e98b1a256a2dbd159144516d628e81711f4a42b22d9d0b3143d125e6778bcf02322d0222cc67313750e7e54183b914410de64d089f3068321044f14329937a45e45114297a02a287a13fd20919ed09f62bc81711e5509e624196068237066408d425582e248cc80e411b82e2499480e40eb938627cc68b8673141e1d8c4f487d522b6235a074cea9131d039e1e588671eca217a070c673141d02ce8c78a20815315d479d4079822e0474583405582362eaa01dc3792bb900de4f4847f12d5001e016826f07ee4bfc90c4001971200bc003803705e236f402a8e3900763904000834905ee04ac6ce89e11845000601d8e41005e000401b82f11b7a2e2416b82d11846359c844953480ab00bc000803705e236f40038b8905ee367401d8e410152308c8448d6705a209f454c403b805e0bfc01bc02f171231a401b8e31007638e41fb80551c82116436780e080ab015417c82f31b3a36f41348078807700dc7188b89005e31a402a80b31c82116401d8989130a3aec24c403b806e38c463480b31c821164000802f000e0cdc01d8a6b092229a2059cb89005e31a402a800700023eb416883370cae25e201bcb89005e00046348055000e00dc1a4897905a24aca01bd623005d001e0178b89006e042c02a8c690166001c7189487023610949298c22800f00bc0008007006d02ce14a802e800f001c0688c23019246e202aca25000100de017803705ee00dc0178d9d00aa38c40738e410166359c1458e390d9e09f44c540b397120974017803705e236740738e4125aa207c3e380551c62014c6de802d016601f424b898a81cf00dc17f802e81670d04095903d024101565c4802f000200dc1788dbd04ba001c0688c232bd60bfc40d8e40806f00bc5c48c69006e367413f8e390166390402a8e310d9e0fdc22c80e194c23aec5354055816600bc01b8d9d04fe38e41398d670bca31a400080551b7a0b0cb1180e0816700bc01b8a0480ab00bc00080d1184609745c485ef055e503a01bcb8918d2014412e802f006e38e402a8e41258a26fc40f8e310f8e1f641fb84590dda01f202acc69005e2e2402a8e312b4201e61fb860900a200047668819103e308c31e87c71ace00b403e405598d2277c0174037971231a4028825d005e0a2c6b3802d00aa38c401b8e4108b24b1440f87c70fb201e407581a91a2607a410a4037805e5684017828b1ace00042f9803718460b5c5e34055805e0a2c6b3800104ba2e2406889bf18463904ad08037855e46e2017cb891bb200bc0858113023e039c634402f805e37645c4803700aa36741888e41016638e413886d1146102ce01b802f00aa570c6ce4055805e2e246ec826512f228bc518803700aa38c424280fd1455015614b8978806f))) (q (ReplayFast.packedGroup 6 0x22647e081b30b46242c4e9948100ee279a2d1c521233a13062a58a728787074c7a9432f8a9627ba162c3c3098202ca14fc259053508de4118813106a0a7c11b832f15a20b1455c456b830e0f4e29383d287f315ec525438f819e11f42179452865307441da8f8483db009c697411b818a45ec0f1403b871e046c01d81ed0652160c50983f92a0a54a4a6984a7263e529c1d984d38afa15ac2d1949909a626d22d1c5a3134d15ae2b58a508b47287c50d8a1910fa285a1fcc11b0b220ca42c1803b03da11842d183f919f6447c3618f93127a247c66888f88b473da487182108ad728548fa89ae89a7074440d81e122a61fd2194c3ab03db07b41d3803b0ed6160c26941ed872e0e3c19481ed0b6e599c53989b5076a465a0f6c11b065207440f6857d071e00ec266852f0e9a1f4cafc862122f226e44dd84590ad644ec4d8848d079a146c72c84a71eae26ca2b5c8fd11fe18fc7c383b30eca15ac66289b28ad74eb4a8a432983da15acb338329143515ae0f6838f00761334297874d2bf215ac89d8329143e4bc45068e5c8ad700ec08d81ed0fa612fc2be94d50c7e18d4490891f1442269cb0a8f8702e20ecc0e98765215a3d843c187f506961c4c89887510d6e28620f6c11b007615ac0f481d104223db42d189b5130e508c0cb91e5076607b22d1c1e904223af4a1185530766447c8fa896119a21b0c4d9456b8b4616dc2b58673023600ecb338a1b130e12543dd842f21d6299a2dbd66714e9168e2db811b0bde168c4b045ef8ad616dc701811a8b6f046c4dd902d1319168e0cc82548ad70e3c08d898b1372599c8168a7287f341bc1d5438f871e586401d438f8ad600ec760811b02420e9c3e99667071e18843228951127224f44a083e1079a11e428d81d30eca4eb442d83f88ad7405c153803b075a417cb064505854e0eb21c7c03b1d8207bc1c787d28653584401d411b8a0a046c01d84610652160ca6794d3223e284c34b84a713c6207c4f389e92a764c7c4f545479b0236ac1308ba08a0b00ec08d84610652438c2c8858319f6242c7b48f9304210ca61d5811b86523da408d445f879a15d43ec411b86523db408d91eb08be00ec3e9862121b2129c75e8553223e1a5c282874d0a5e44ecafc89ef13ce45044f545059406282c4fd8a010a360f84894907320a9117e194811b007612c4422411b8a0a0ca47b6811b007627bc4f589f112d612fc2ba849503aa1d9475e8553223e1a5c361858f01ca27a4217888d08bd1416194803b1d7a1f4c86c85530dd6447a194c03b0a0a160c2a383288a8b11146064505823600ec194820f2cce163c4f8857b198a27a44d089eb085e1d940ea83b52a4e4c12194c329023700ec2a28f6d0ad6160c1d38505236e16bc090869708ee046c25884a70b4627244e689c5245a271c2ba88108b4700ec2a28a3d0ad715147b6803b0e9a3af43e990d90aa61eac34b86eb0ad647ac25385a31392273c4e689c51d86271a2b5c52f0076151486c87d30e9a3af42a987ab0dd657e434b8f6d29de15ac2d189cf139a259433985b7245a39722dbc67321b211dc31093e1083a192c4e389c1085e0c9c36f88bb117a06d443391f908a204345a345a3a28a00ea2a3d4d32c19151608d820d1385134e3e991210e663eb43c7411b938600ec3e9874d0a5e243c485838f0236134c2d4411b8e9a046c98e84b68237242c487811a89a7154c7cd438f9e820dec1b48750865307a4419411b8c7e59aa075d0d710c902ce3b281d3111100ee075803b0b06284c059857d0236288c19484b1095a533c2538a8114ca26f4537852310fa29dc82b81691f4d0ca607580b30236288c0e8803b1ed2160c4c78211019633448f2952b14de1fec53b920f27a621a45408a65228e332452c86772881046e0758599010603ac059803b2a0a263c065906f137a599c08d8a76816703ac2cc80830076284c7b484d302860ca405980eb074e599c1df83b702420e3c0678c251e624bc2269c0b300763da4108952b09a603ac05983290a8a25dc4c089871882260a2a2c4d301d602cc19485450a8e05d483f8a148a8f032c0ee96490fea466c50b44d3807602cc4198f68865303ac2cc832901050d066688a14865302cc01d8583072e5652059c03b01d6166405980832a0a41bc1d3966702420ca44b089871032260a194d06f2a0a033c2be8a13065212dc1a089b514e6297419280730fbd0d062c684bf068205c428e81dd0fea074c3b483b70e9206647bb888311121e941ef842d020e4a5a1a0c9b9136219dca008a4719910ca683795050afa14bc1ca88571f520ca452e880b14590ca60b88b3d09a502ce075803b0f8a160c9e9905f2a0a41bc5098477074e599c090857d019e02cc539898714ce19dc21787ba8167163425f80b3130a10bc0e987692326501a059c4bf023616344d9842f03a61da48c9940080770eac07580b32cce29dc01d8397065100ee059966714ee0e5c07580b3137a00ec54083411a2e5354537887d14c90d0607580b3137a40b44c7403b81d602cc9579667131e29dc01d89bd02e259241a08a64816703ac2cc80b3010503a674293db0e0102ce1cb80eb01d2151c05989bb134e3a4c4dc40b381d603a40599667143642cc53a40b381d603a42a380b3076e47d42db45478a5e41b466785510a8e12c431e85a31376269c4d889b50ec6) (q (ReplayFast.packedGroup 6 0x41aa276c013271905de1b1817687931d2c1e444c18026403a240c50f295910c600991a687ff004c38343ab807647da1c5c01307150ea600983a8874f004c1d5437b8bb246121bbc76d21090c9601d94a0857b0edca25427da96a477a11bc6312c4108d6291960683cf0c9c1ff412389962772081c5851e3903b601d8e2080df099c92f4031820e07bc081401380760ddc4f68397006201bc7a5806f00620ddc01d81d3074e048453e858d0ed2004c07689890436032406e857d280e2a7c3fa8889226210b499a8a68802703b401d8377006226dc52f898900e60e9c09080c90436074c06e81e70fbe2c24538831f0026161411b40ed80620ddc01d8a7d136e0e9c09080ed04fa2872076c06f067e00ec1bb8031136e074c1d3812101f2501c3fa83b70332512a037c03b06ee26dc0378a1d076a47d41bd8a7080df00c4871803b00620ddc53c89b7074e04841ae8a7d0ed2501c3fa87fb1d923ddc3f1882d10d2441450e848114be01bc4c480f928923c4a037c677019e15f41928495277a048c83082bd089e10bc218805101da01bc03885f11e3e08d2240c031074e04841bb803b280e1fec4348677019e26dc0e981e7091a29c422783cb07610dee01883a71efa415a1bbc39706f60ddc4d0896b072a45c44e9437b80620ddc1bd8fe113d615b428c9093112a3b24240837b1b1a00c41bb837b1fc227ac2b6851904f227ca240c6bf13850dee2408377006215bc4d0890b121e1ccc1ca89d32cae0dec4f3448186ee00c42b789a10a4227bc248859d112a3b2426089f30902270c4969304898315bcb2f4481a1c600c21bbc39706ed0f4e7f08a7286ef00c41bb83a703a6048406389a709f626f47db83b3282605a482b8f8513690f0e28c827886ef0e5c01883a702420ddc063cfcd018e225a1bbc3c306ee00c449589bc87873f3c1e181d321f225821e1cfcf00621ccc1bb857311fe23f41bd89b10707147c13c43778062438c1c18fcf06ee26e21d6c52104f10e0e0e98573137a3f3444b8f370786078482c8a7686f70cfc98743778062074c1d3812100db3d4447488ef1e6e227492a8519136a4ae482b4031807600c40368a7a84fb441440180c79e6e501a036c0c7006201b454140c7872e00c406389ba84f33de47a840c79f9e27c2018c0c700da00ec0188a7c846f0e0c24040c7872e031c018837a818f141406381d30afe0d741db8f51220e23a41a78f371ffe3d948d786a1213e317405691a2818f00c40e9803b04fa26da018c39706ee01b44de852113e600c4847898e806301b41bb89bd075a27cc2908279068a042c28287650ae21624363835d22fa3f34a06859f26b2225444b80311eca1e042f38671018e110405984c30e3a231c458823686ef0ddc3b285711342074c1db81e38f3e0f4c5b081e3088e3172240c2a719d64e445eb43d391ae13b447043778a42459213cc03b04f229ec036803b04f20ddc53e437b807627b21bbc03b04f23aa453c42c58ec6074c804427980da09e4541827913e20e5c7e789ba84f301b4162827906d30e5c4dc42c59d520b14197c39713790b163b98a8084f32a047e789ee8363146496d406d872e01b20b6c5711e8501b61ca803b00da29ec0b6803b143a26dc4f6917914e206c453c803b279a28720b6cf9f007601b44db8395145e06644a38a7b13da0eb42bf81d302da09e44c4821b00e216d48488a7102d21ce41e9962884f300ec0b689ed136e06644a4874d077a59ec19b80f9014e095453840a78a66131439c80a70ad60c520b6ca79136e28bc0cc874d14be148c98e827914d103be4dd854b137101b63a6839500da03bc4dd89a1134e07449e689b9036226d47ce8f8481df01b407789f122fe2882077c521007601b410a839527ee22647e080ef156a05b44e98199036601dc1bd900b13cd06c63a687390a525934805908b06d216da0b6c52127ee225c7b28f37112a15c42c48765235e4fcc05940ef80da14849fb88971eca225476485710eca1e0407786bf143d03be3d48a0c80db01b40778f9f137103be03689a113760e5430a81d313761d942b887390a52422c7d884590aa21e042a588d711c213a428f9131113a26c44d995e91f662582036c3770e9a0e5429080ef0ae201b490d816b0bde27ac4e989e7033201dc8e4896b0d5a27a4240929107c2225c44c8f6510ba3f047c581b107f505ae39c85290ebd03be29083ad12a6254451989f1204606642b981d31f9a05a40b88897113229d479b8fc1098a1ce42948fb103c63c2c0d980c5131a01dc1b48a6321a20f4c053802501de4bd2036c521098214841ae832f099a1d942b885210b123f34a068895112e0b1479b8f65215a3e2c3c0816d02d6179c2a58447018e1104518894b20b602cc03684c31db1130619785211f9a225c79b83c309810dde1ca875d06ee422c1b4837b0b4626ec47f88fd206a26e42a38615ac6226d22a3c9b913521d742ca84c509ca1cb422c95f924fe151a2d1c37b06d20e5484583770eba1d342ca85a312a6254451989f1206a408c0b88a75098a3ec4272872d0aa617dc93f88090f5a1934a1781f91549168e1b4908b06f61d742b885a30c7619142db85ef1216243c81a45ef9f9a225c79b83c3145a595c52e45b789ca0f141ec800f2069168e845875d0e9a00ec87583bd03de1eb42a985671f623f2c0ca852127ee) (ReplayFast.packedGroup 6 0xba6174926902412016078814e90031dac9ff47e3895e44ca3efd4cb19991f6601d8d128fa71da4832479f863e1e7c3d247c58b0a4ea23ddc02b12151eb636486cb1cc91eae9a58dff1ce61b6c73547a9888237b46fa86cb1bed110622086d50d9e37ea220c4411bdd1e966a586d30db239ba3cfc6d10db6399a3c1c26d16a1037606e8ab08efb24fc674477395623c846a043498692109a396d0af1f5d1c8617982f11ff1020671f80811acd1c766668d2f05762f6a383c52327490eb62b783ac8dbf18bc79b81df287e3e82356c69722bd1a96246862319c5116e34d845a81e303f407841e58bb2079224cd48709322654246899c8d43420c91a452b8a5620749229369109919ee922921f05d519de039952487f70ff440083fa8ceb14742794671a7be20c40898119176919661e383c5084107c629981f08c7b3c9c8fd46158d023a347df947c8b9b19148e5432b865648522cfc02b010513ce2798f5089eb007400780d908a513ceaf988ea895327944d28a08888f21044af443b809a031a1c8c37d09cd0e3e1c8838f299a40ca21ac3e507d212da218cba3172e133c59a4391871e2d6412f8b62871f2dcca668d50866f1c349c542c5802a0d5a11bc521032e51cc90b41e583de03f407d41e1888e10ec8ee40e78efa1c4c0b480e709c9068615c8dce82db1d8c290816c83270bac17382431e45040e00a95a481f7170c35240f580ea58b2053c5370d4e1d34a5482370ebd00be1a281e28057029c015859f226a26048f99619131d00ae01780a7005603d41cb819f04124a1404b8fab095e3d8ca9786451e0e1094332892f201647cc4aa40f5805e00ac0538fab095e0e5ca1c907c805700bc10480a701f60e5c25481ef033e4a142958f6303a6165c2b983991ade064c162909902d205f41d981c1004a03d40d085550ace10c408183a700564ee40178209014e074c2b9833f20fa053c23b80c503ca3cdc44b859d0a3e47cc532402b8b1229345278a57252210bc3b28895112e221441d88431eca13d42798aa7152a2af41d1878100560e420c9c0170b9a24bc1f691f3109e1d344aa40fb8b3e03ec01780a7095207bc0d885730a6e064c0f0940b14ba299c2ce91f3112a29dc0da93e52bc907860178537014e12a40f7887903c20b14781909b14c647cc81b8a64858b08241c7959a83c3426c49c4193841205a40ba838f1282566a07dc02f014e167c2548573149a293c94888951eee3d446c68a58814f03ec0c990e303c2167c3a681d321f2074c017819f1302262c4c680a72cb64d7c162898483c3438c2b984990b42225c7b281d321f2262c8f3898c832703ec0e985730b3e10d40c9905702d20cdc0f0419383a615cc0c9965b0a3205d413c8a58886b16641d38435000117c68f9898e866f1fd479b8f77112e525419b459f872e00ba22cd24d05d5064e2b981e10326596a19bcf51131d03ee0178d8d005e03ec4aa91f3072e24ba07dc02f033e08247b185730a6e0e641cb8bc101f64ac42aa81d706a64014acd843123e60d3451a845916fa355c1d4826b066e372a07dca5514b21d241db8769250629342cf8a4f01f654222cfc42f251513e601183c50762064222cc2091a2511063648df088634e7440e804b24b50e3e0cf859703ae43440ff835501f61724386812283e31d3c85e40ef969233f408c8bda814f05d4425402f81de236c053874d263a23fc47e80a7005e0e3c21881f1137110c62948c7683e300bc053838f263e26ec4d98485207207c21c7c0ef014e26d428c89b510f2438c4dd434982921082077c02f135e3f3444b8f65014e03bc52b834922fa1fdc52887130a5251b2077c1d31f9a225c79b80ee869329547e688971eca479c52b42c587f213a42a541e38c8a4fa2077c57303c60782053c0a70a4200bc7e688991f823f3c07741e382d205c474040efa3422962053c02f2d0101b60099410805f01b401790e3014e415c2b98fcd20ea225a063ced72ced029e85095e6805f01b401794f30ae626e4a7c88951eee3d4487189bc80db01b40538fcd112e3d9444a8521005e004c2b98f9f01de1d94a0687f722fa167c38987812bce05a429484e50cde03142cc8589088e11040598aab15ca086c0a684af279d029e036802f0ae616640638a7f1f9e2a0c3a683bd263a59ec5368485214229d4053898d1d320e5451940a7872a03e419b89531466029c27c8a62818f3f3444b8f65112a004c2b98765281a1e042c48ae9088202ca036c9bb00da3e7c4de83b70eca074c2b981e280db26ec3b28573137226ec22c8781092243a2017c06d1f3e00ba036c0c7005e0dec009857311fa26f43b4806d13761ccc75284310f2226d433e85191f7e0edc810874911ca122c4d8406d858a0482017c395005e048406389b903a6438c03689bc86471dacb2e40ef9f9e2a0a017c02f1376031e0638120805f04842b9802f063e0d240778fcd112e3d947ac91e281df15cc2c489b9135219d4a2c81d30eca03bc2cd88e109d226c4435888b085a4ccc1c789b2805f0c8c2cc80131f9a22647e08521033206cc035802e8647048400989bb137226a433a83230d22374a2f7c259060a5982059c57f0165179e13188aa8b6f0a0439045b585061cb22d3c03b1c7100e61b180388b474e4cac6445f88f2117a015c261005515b62d386588ad7004c04145478076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9c34844df854e1a4a06fc2a701bd0bae175812085cb0b94090443d8d12048211ec23d02410ea63428120848b09140904243848604821b4c2a70751034e069812081ab035409040af94e629e454080af14fe236c4f7858d0e660f1c3b0839703a63d444dc86df11d102be539857b015e2a044f7808306d227bc06581710a3a1d8c25f858d03a646bc46787f50ffe2224471843d141d0d3e3b6878511a50b862c6874903323eec7ea42978b02149401d90570e620ec43948297078e1e44026876f1fa6185426f40118022048214bc03b16b61cec991418383060b8409040af931629e454089ef010602bc53f9505052d02be1ae89ef2166287c68b8a6b0afe1d8c2c6803b085e03e40e98f51220e0edc474834f1ffe3d944428913074641c47c58a0f154e02bc8d147a3910e23bc3d141938326048246dc08313dd234e344861491a315a476f843683b3076401248c7827a3fea458cd9516fe386470e862b1c3d0a966dd933b054a0aac64584cf1b6522ae99d82a50572327c71384cf1c79223e6878cbf056e33b2445c30505061be2350c6670bb1004600886a08c2b004430a41938022064a441c01126b921ee00896628bdf00442f7427f802209fa18ac01106291ed600887b490f30044840471180221c423e8c0110fa11f3e00887ce90eb0044b0a4871802259aa435c0112c5d217e008964a90b70044a14407b802201ea42bc0112ba92136008949a908b00447df48418022449a3b8c0110ee120ee0089354906b004481d483180223e1a416c0111f2920a600890b8903300448ed4813802253c2408c0112939202e008928090030044a4047bb80224eaa3bec01126891de600888d28ea700443a9442b802210aa31cc0110c71138e00884e28d6f004435b47758022420a3a3c0111f211c860088b548d1f004479e46878022404a33bc0111fe919660088fb88c5b004446845db80223a322ecc0110bb5009600880248baf074481f45d585d20bcc55845d187de19322e5cc3b185e133c5e145c39b8a32342678dc08b3b1df467e44f9a07a359a27bcb1705722dca198c3311de218b2268c303029d131e5618ac50ad1114e48a845308fe24543bc4453951a124c4cd43c780763e621abd0d10061009e0138d2080430d5c4a8892f00423dac48f40218f7600821e2c68702410d5e4978021121600ac48f819b06ae25040ba83c512aa3edc1d990a6878b242c28c802b2656247a1bdcce9199a0abc5ed4357925e1cc482b95db06ad0dce8e6812086af08941158335999a34141b08d3280430cd44a3892f0076242c010891f06ae160c0e883b52196200c79b880120a625021abc91f125e3dac4a841918de60ba2010c92f0042003c0c8820b0312242c01d820d041623e447e816f001e007406c80cb1779079606c82e883233db401d82250042003c115819103ca320a19ac08312150b8e6bc8c86843308a4112845323a604820f7c2e31a8204820f2c5d70b8a3da43a140fb802208a48c5409fa4b2092402382e6803f160c9e940118022027c4a48917003e253c4878491005624841b990d48023027c008894912ae243c4a9802b21662482008c1e50021027e93c8010803f290c00840198dbe200a008c219129223ec07d80110032007c1ab809f066a07bc1e284a51e8e24ec98c86768433007c1bd801f06ae166407d82191cf50f0ea79812086af07bc1e28fdc866b03ec47f401f81f6007c47f42378ec623c2011c3f1171d007e47d801f121e05a41e2817102de2514a768930803f03ec0f783c50022008c2e585c30032007c04e82371232240c03881ab1f82226419a90472792062c488864d0e8d0cd64a489170a4212742ce42378032004407d801f013a24a40388236803f03ec0f780110032007c035809f0a66192c32c8477093e252448b8fd8803f007c27b8237866a252448b802b046e248219ac0fb03de0f140088023208e4f240c5893b26322cba00fc0fb03de0f140088023003e006419a821b208e4f24268891100e642aa19ac0fb03de0f140088023003e006419a90472792062c2688c7d12210cd648c8949122e148463a91aa81f70d5c19a80fb224607bc2e885c311f6243c4a983c300764be44a7868b22850f0e487894900563dac4904357866a03ec89183c511f6243c49889532ade25141ab89490a32423a1abc95303de0f142e885c325f2253c34580cb092a19cc6188c2d093e362219ac0fb1ed20f141d8894906ae24844a2833506e7520c0f7435781f63da44a489170eee4c9c0158357123903ee07d820b129200ac48743578786246a07dc0fb042d0cd68b7895681f7448c01d81ef0b2600442e885d50046172c2e1801906e6129424f85a501f61a2c347833506ae0b241ad8cfb0f0a22841cc825b01421934451839712490d5e891839900220e5ca3c4335878a170c0f7912306e612942e8868b07621a3c24f803b0b2600442ea84c700460f1c1688335072e0d5c27c95070eaa320c47b8935126e24cc48381e7124903ee891803b0022008c00f801901f61c841748399072e501207dd12300760044011801f00320b9c07d87950f2219a439982eb0732501207dc03b05ce0dcc2ec877501f607bc2c98e628eeb07bc2c98023003e11a4183899303b61dd21b9c03b03de17442e183732b7e284c35a830b05fe1a2c173cdad05ce0482404c2cb2169) (ReplayFast.packedGroup 6 0x272601d8399042926fe1338d38918b23143af497587de028a468cd7707ea2d5a435c6590f651e9612e88a303820e6a3c6c9d3282628423c3c987092611fc5454117822e0444586411f822a26fa02acbb1023e015216fc41b05bd1c368018be28c3b27040098ae315920d84582456996061b4457f44a9802605941a943a1acf2324a171d2ed27b1056e30e815a85b70b540df833482b7056c1d342d585c6355c1d08e1682b70b540ad82db002600844e0878b0952131e97683bf1cae35cc1b08e10895310f48d2807a88c738341b08e528837106c6b883631aa9106e1b2835f1c1d0b7e64b8c8506c232a216ac15b05b6004c01089c128de52cc1a98f0306aa006c0b293730e1e1e3416a92ed077e075a16ac59500f61b0c46841d79cae35cc1b28caa8393574c666415b874e12a40ad82db002600843c587870f1a10f4340887105aa165c0098021138200ec16f821b083651bc1a98f0306aa006c00681d70e1a15a40e487d1086e118c223cd7d1cda0d94657441b8076086c4e0834d1c2e355c0df83a186ca326216fc02b002608241bc42d5887a004c01088710d020f143c687870f1612a4015815b05be0b541d080f910d60de21d0c013098e00ac4e0803b1392041c4e584bd083625d422383a1033e563a20dc02b29f600ec5d28411083655a42b789f32a7a1e924e5c83d1381272600984c7138200ec25c883d869a384a263c59728de0d4c00d81d7246e0e32254c59702b60b6c01d83a7078a1a0425480f9020e03fc25c8437098e07d40eb89c100260d4c68144a9874e10f4009802110e200ec1e286810f0e1e2c0ad82df138220f41c68353069a12a40cf886b03fe384c2b084bd097214d44228f6e895300ec25489c0907b0e9c21e8013004221c401d89c1139212a625489b7107a29f2254c013007612a24e4c3a7087a004c01088710f1627240df8ff09393270401d89ed14e2339c53e44c78f1a1e1c3c589c1002643b4a378569098e2b841b08af882b700ec0ad861d0d631ac44c4849514f11ac62498491131518761e283a682b7272416a803b0c3a056c52f848d14f2004c010803b0d62272a30ec9c90c3a11dc01d89cf14f211f49b58a68939f187423b82d51ee1272e04189ec93930e9c30e8013004201ec24889ca8c3b18744e489cd807615ac4f649c993921ad430e8491015d272630e89c9074e272e1e280ae9393124401d856b08fa27f2314c03b145d187635986c3007618a42fd85f30c3a15b2314c6c30d66004c01088710ee20c4c23b82df05aa00ec2b6845302a6025c31449c78fbe2702319c119177d078e19f85330c8a12bc0f186330d0619f443c49c58cc2137a4e0c9c10076004c52940e79eca124433980e69383004c4e089c514b213ec4f146b18d62204c92149c59382075400983a71f6e0ecc98f8f8514a127064e080130056278a4e0c013142926feac98bb1021a30124d6c5ff04991ea641481fe8f4b27ac0158a708f3f1ea43cf86d70f492696422884e933f0c243e748db805629ea1bec37d06d64342463cc1317860d8c61d45b39926372c1b18e0081870a8406143d3a832137a1a7c74b0e9e1dd42ed8796815f02bc4f7808313de0d3c53f8a81005616ca1a7c0af14aa27bc540834f0056287c0e890450776200c79b942120a629ca1a7c8db015f27bc540894d069e287c46383d314f20a5c05743d383a22b4c1dd8f8507a626e2463c9ef069e287c54088c7244e23ba463ca8114fe1d8c1a78f73143d0d3e4f78a81129a00ac53c80af052e59a453f4121869e0482153c2a7118d267615395b693370a9c803409f854e027a4cac2a724cd037615380dc8f8b1f14090467b8cf60482396c2a70e591dce1538772887710ec09044f589ea048222cc459024100be0178120818f031c090472b854e1caa036c06d02410c5618a8120930b0a9c672496f854e4c5a0e3c2a7038d0ad615382b492cf0a9c9804965854e2b624afc2a72861256e153947492b30a9c8804957854e5a6a4aac2a72cd921ae435812089db13b4090485f90be04824a9d605024101ee03d8120929f5874090494bac3604824a4c2a71e1d251615390f2927f0a9cacc493b854e574249bc2a71bad24d61538d3492670a9cae64931854e56ea497c2a7218d201e1538806925b0a9cad1492b854e4632494c2a72b51030615380c0924b0a9c9c84921854e488248ed54f024120ee41d812092370a9cab04919854e3f4248bc2a72acd2456153954892270a9c7f24911854e3382487c2a71a79241e1538f1a92070a9c5e348ff854e337247dc2a729d123de1538b3a91e30a9c85748e5a0ee048246ec2a724d5190e15386428cd30a9c334481190220482469c2a7239d0eae1d58120919f0a9c9b74887854e47823bec2a7272d1cee3be81208e530a9c98146df854e4c1a349c2a713591a4615392588d130a9c8e84685854e3b422edc5db02411a06340812085b70b6c09042dd85ba0482168c2d1024108ee11d8120848309040904251854e094216ac2d502410b36166812085bf0b7c09042c7858e0482167c2cf02410b4e169812085af0b5c09042cb85960482164c2c902410afe15f812085870b0c09042c185820482151c2a302410a861508120847308e4090424b854e092a126c2a70499092615382488cff19fc0904345868a04821a1c34302410ce619c81208c2b)) (q (ReplayFast.packedGroup 6 0x3af200cc019032a09562a98744832b006431f852f2ae23af200cc03b03ca524c31f852f14120c94afc86410e9a165441587b1223e560c1d985530ec2200450584611d7a16a47e3820d0286129c17585f90c9a183c0ca88311282095400c8a1f137247d4539425594c6297412a89b0928329b44d9825514cd006600c89b52ae626ea00cc58b046a284400c8a2c9063279c4f789a113a608d44f4482b80760794a49852f14120c94afc8641105607bc17385f9128120aea4981e5105617e4418482b8a5e2824192863f2bf200ec1758309284620ac7994831861220c2320c395051e0a5431b8641294e07bc18488748c7f524c19281e5141214bc01d89510c7e0a3c31b8641106221d4184894c916f199c32d81ee8c7f254431f9493144a282c45b4a2592a218fca4988b70c7e282429785530b5228942a9959d1d7922de504803b1e66447c77a88b714730c240f74a25a7de264a4a8c63f0e8a154c5058ebd12a20842505c39708c1254629785a9141243ac25b463fa926079440087451412524c31f863503ca20c443a83090c9614bc19295f9007607bc173894194160dac8d241e5941214bc01d8225045200844a089512bf20ba40f781e5028247aa4a8c733064925060108229044a2824297803b2c1a25044a6d5f903dd2506010960d141214bc01d894103cb08a4112800f003a57e40f24941807614bc50480212c1a24e44a8894d0452089400785c50e9a57e41ec8fc705d22504339848d079a051472c4a0ba7465644a494a098a5e3d247cf922a940f19e471f405780ae009203cc9c10f3601e2502c6670df1280e4c88fc48e17014c3854223945a0c9c53942218232571a10fc21f0442088c6c243af875e2f6a500c57d0af6281a4ffd07b036127f61c58c830361058e3ae81630a2d27ee23b84531d761262082c3eb020a11ba4fcc97301391c5e38b8bac93eb114c55749818bfe012c12648378c2a197caf685fb10a506460c89512903719842ff84de8b5b0924a1e824a89af27d49d743678dea1bbc1754341894a3d1c2979409106e19141f18f671fba536426b8293274255ec175420181c627fa0f1c08313c506c64f181e314a600ac0d8810b042e270468941e393c606c406581e3094a1ad47a3954114a2293466f848f2a8d078e4f181b1149e08040f183410aaa29344f181b10196042c4e085ad135e01ccaa28a5129ea3f0c5874201836211fc4f189c11fde12ac2c08a5119a22854a85818d1036326a0f1ca4f13c6270452681e306ce28542d6820b04021f2c2c082fb14a2117466f8d0886cf0f840d8819b2691078e5268a4f13c606c4065810b135e01cc0548f5d14a100660e8801923d106c64c089c10042278c1b389f914a600ac50a96191d4a078c52c81b1265527e61b3924713010d9e4f183670b3258640414367ac32278c529802b06ce28524fac901237a57124f2c02109c527861ef847292df148c27e47e78ade53e23dbc96f1fcd13f60cd84fc8e17099c3db40f5893603d2241c04709051c1e0cc870680c3089c030460d84521832353c22b0e161762053c76b0d4e447c3a6875f0dca1e4400980a724811c462e0871089070d743f34235890608d222ed3db274244ac17540eb88fe0f3422e8119022603ac75349df8a5e00ecab28733078615043c8954d0de608622a1c5ff0bf21bda2a0c52f00760f1c3c8902b0eda20d229cc8350eea1e5222ec45d021e02a227ec4fd0a86150429c44fd8b1a1d2427e8ff293bb0ce4379808085d72ac4175419390760ce40c949d58b0200ec88c93c3272a3b5c558867a939f0d7404142e182e20b8248acfa9238d17c618486fa823f2c646798c4302262d0a074c4a50d6a03a4426411780ea57ea03cc5f112d5015602a8b9b022e01e458f4055823e01522e6c48f145103a61788107060e1ad42528ec1007617347a386fd01d23c64976891493935adc7144915982a38642228e1a92272494164484d88e611c428191728c3300ac4e94061816a018401244f78c32004c49689150082244c13a828f09ee37f44e48013125a245402089130c3209d414784f711e237e44268dea9393004c49689150082244c30c8275051e2dcc27bc9c909ee2e824e4c01311e2272461c81191b5639c4ae38e5c93930ae461a8c2f0572239e3158bf4909b18ac6c842ad97f60ab461c46a197b634bc15c8cfc80f3564c03c46198f161412306c60d0d4115ae146893e86470c8c98f4343931200ac4b5416d8a6e0394389801300420e9c39187310e5e1d643aa856b1f6e4bb41a1861902da004c99e82cd0bd91ade5788af30a2d18a6134826716d118660ad8013004200ec40880af0c32505482646199bc22bdc57a861900c90d0e1d38013004215ac7db92ed068515ae27183be868707140e0801301ca1f94a5989c11a0233041af8c7a82db27044e9862911ce28b2072c3990e262704009803b01ca05b450e89b7221a29c43988a7b29ee0ecca53856a82db05b41a189b90eb227240ad8d291a5e1b5c8dc8cfc82db03944e487131382004c0b7884d1ebe3202072c9c3068627bc01d89ed13421d644e4871302b6004c01089c11a5234bc7ba86d70d9227ac67e8d310e4a1cc439a940f05fe05b435b80e5188d21364e090e702de3f34a0f8a2082db00ec4d089ed13e605b44f843438686056c0098021109a0e9a4e5c6cd1cd5) (q (ReplayFast.packedGroup 6 0x3da20f2c1e512c100e64b082110436263c4b580bf03ca00e47d1898683cb263c7a888e91e6e3ddc4b581d3131a52ac83389868073004c292873f285655a40f281870072262a0f2c6c711f20a5c1a140bf8f36167a01cd05f22721e4201bc0292829006611680190bfe00da00cc0190a860bc41778667067e0ce401b81e50b7e00a405f88f32bc500661168213006e00e43018018845f033c11742138cce0cfc01c8f9f0425150e19c8667067e5534aeb43cf808e1a4a1e0c6690f2908b6419822c867b11fc52d4269988e04445ed42478ace0302117c0cd12d502c610b80b0845b268c37986f10cce0cfc19c833d24da0bc41768e391846359c7188c691b3a0444131897883cb065401cc1e5007208b410594bf0ae108b601c824709560cf419f822d06721a1401b85f9045e17fcaa686270cce25344b589f1019a19e2123c037045a17e4301803903ca0cf429790c10a861d7c2aa82fd0a2a091a117c041014a0274255852d079d08b601b833f067a26bc379822d1eaa0292116c037135e17f437986f106720cfcaa68667067a10941169199024e08bc320894d119610fc17a94fb0782260a117c33f067a1732116c037135e17f437986f1084a0cfc333833d05da11ac2e68800807309a401c81e50b2e16b433380370b7e0ce41168081133a45aa116c6671ace0d7419f8339067a1bc43748e391c8208bc11686068b5b09a419e839a84d300e40f2866706720cf430c839726ae06c201cc33d0672199c01b85ff0c0609a40d48685072e16b44af803884d3423413442478b8a0e6c1be8247108109a619e83390cce00dc0f285ff0b8a09a41cd824704fe0bbc888426986720cfc333803703ca17fc2df819f04d244f401495d68ae3067c0ff82fb203d09a6023892b120e354a0f2c269006e199c19f833903ca17fc2a1954d05e615c20f2c667067e0ce4aa681e50de202020f2c03704d20ce419f954d03ca199c2fe89c883cb199c0f286f684d31bd43798477077e00dc2de8667067e0ce419e867d0f6e1a144908807036216b449f82490012096c4589315106a367471c826916560d8c5ba48359c6e2e1c1348d9a900f0e5c10892ed1a0d1edeaa688b28cfb00dc30189dc8cf319e460e463f8cce49b419c4627806e199c2de85c10b8a20d42df8856807338fc7058e431c5200e46514571877e2542117cc2324da359c17882ed006617946348e091b3900de1178ab7006e15c41168397045d15c631f822f067a249c4ea862714660cfc4bc8a2f067236fc2b88199219247247418897145201ac43385330c8a46b46928a2a8c4f199c19f833d0e664c9433e83970de6211481088008c0f1b1c37886e91c8238e430385e50f6e189c5c488a9005a50b2116c667045a0cfc19c833d0d8e2bac40380a507de191471c88ff04c6528c93648ff91fe2a4cb5f8c68900f08b4aec8b890b6a44fa31fc037045a08bc333833f067228e44e24037845e199c19f8339067a282c1cb852f100e25947f784ab0c8a35742c0863f235227dc01b4965922a02945a748078d0a25944b3824d100e012c51d891516562e04587837f2aa22e1a51dc4ab226528e650986f32649289617782f10f9d282e1178667067e0e5cb1a4a0984d232e2117c339067a092c11789dc93ef033c5ef49dd8cce0cfc19c954d13ba38c2117c33d06720cfc33381b1049608bc4e2d54d24da2714040422f8cce0ce46b3822f08ee284c4eac33f067a28bc2498978935f0cfc19c954d1347199c040833892a34bb4937494d819e245458748b3a5da22ca4a0c2172129230610d90948b9b17344bc4833867e553419c483180160932415c2170c3318645174801814a24545cd47b19afe34fc1348b588567231c1598e790e8b38541b18cb28cf736bc64683631b8919ae01088451189040e29b94c106a60d54a5981030e964082333c369067101e603c898e8c833e04137826316bd18fe2d885958282553213ec4b10e01079617982e8832b09f40ca801903ca1d142a984611d7a1cdc438864084fb00640f2863f0aa6447c33d863f0aa6447c7998595003200ec333827d11ba0c244a545b980aa16945d2427d8c7e16042ca82550032199c1ba8603032a1c4c0f2803b073216e413e834d19fd199e2ca863f0aa6447c799803b147118fe2ca801903ca00ec31f81ef0cce19ac33dc7270e6e585a335c309294d199e75e81950e9a1ec488f83bd0c8110d621a861e8c8320cc230463f80320dfcaf2801906fe180c75e8595032a079401d863f05ce4e8c1cc85b88c7f180c3354255807609522cac01903ca282429785948b7321c4108459589c657e2269c5b9130d09f64f189af20d229420cac4d30a5e282432095f9032a006401d85950b023d1c39c94d3299e18fc25384610a8e2754173911f0cf6199c13e44d3ac2214bc50486412bf2065401d84d305d607bc31f85531e660c2488f463f8a5e3af40a185a889a700640f286030ee2134c184911f06fe1182269c0190a5e282432095f9032a00ec173837f00324e8c1cc8801095a050c09f81e50032180c3b883b327421c4c01d875909a634344f18b491a3a0fd431f480183ca0064301877127460ecc9d087130076436409d904109a6278c31f87592915134e6628a0909a5190600c81e509c518fe50b89f71182268a12ac58326c50656297819504aa16a20cac14d04aa) (ReplayFast.packedGroup 6 0xd7c644826f165102161d3802f073214dc0098021010a4e7443d8062810b14dc0178085014e27045db815d05c5029e0098021077e057443d4085805e004c4f24063805e0da40b6402f874e00bc7db80130732018c40e83b100763524195808502b60b342a68103014e057c0b1c17725d9057e4e08e571c220d8c65540a7873214dc0098169037e06dca1d8d83203e4e0c97685ed0cfa274a017c0130732018c017853700763524195808502b6040c05381bf0382487402588c519b252f43a683bf2562057a053c39900c63524009832b010a056c08182cd005e270401d85b302c60efc053861882c7004c031839906560ddc29b80210e9a44843af85f92c2d029e05783bf25620ffa042c8551382004c348895f056501964f983bb1385018e1b4861d005e0e6429b89c1002600ec0ad854d00c60214053819f05aa01941aa85c10b9e1d2c335951f1ede10647d58453088d029e4e08013037e3c0c19a4085920a06ea032c3990a6e004c2de85c70c1e19aa031c9c105b6056c2a6861d005e0e6429b89c1002600ec1aa8f030b8217242e7874b0cd6058c032864d0816101c1c78447145e015e2488a30805f0e6429b80130042270481580a7005e0da40dd815b00ae165c0cf810300c600640ff81bf038a0b541558353071e005412d402f8732215400980210a6e029c815836902b600bc0428057059a15340818079033e018c0ff81c50ce106ee1df92ed1382004c2638f0303ad018e00c801300420c1c18986f9204e1bf43ab897b00c6145a02bc03b0026008429b80a7010a05dc0ad8103203e06fc02b4177a9f600ac1db8a7c820715545dd405787321ddc00980210a6e029c0178079010a015c0cf815b0a9a40ac4e0905705be0d54254946f06a6040c2e085cf0e96081c00d800d038a19ac8108517227603640318ca502ee0d947248c29088a393a0bbcd6917c211146b54057833e06a400980211382215440e832b059a06ec8688177038a01047948057085505de0e5831502ee046433c417797162e440bb8b76862b30a41b18c1083972cb43198c90837706fc0e08496810b004c0108537014e0e640178079138200ec10b92ed077e040c68a94451a0221541668363092e070463d402f82b615340098537205600bc04283770e961db41a9878f024615449b04085802600840ad802f068a14dc053839913820d540dd81cb010a106c0b48d8322921614aac856725624bb41df8315205214ec2318d6c8a7709c43c1441b83960214004834502b606ec1cc8013118a14541aa8021005e14dc05389c120ae21ec0e683d725da0efca278ca7083614ec1388a11265a28d229dcddf180211246ed441b8a762c442248b8a83970d140ad81bb00260d540108537014e40ac1cc89c104b6106c3c7856725624bb41df862903960b7a314c01302d2070418a87a510aa2074314880488370e6429b902b04b60d140dd801306aa008405389c10aaa4ac497683bf0cda106c16f87a5062919b600980210a6e029c1cc855525620efc976902b04b60d140ad81bb10aa20740e581690382201418a86298c522e3c1328ddc862b00ec3c68a2e8397004c0108537014e0e6495883bf068a056c0dd88c50a2a1be41aa81670d5619ac12280f1062906ee009835502b600bc1a2854d004214dc053902b073227043ab87210c76153c2a885530aaa16142ec92b125da0efc354812303962084812873b037606dc0ac82df0dd6352433648219382004c0048d83296e0b7a354c6a92a19201e28280e48d271a4c6b648059b3e368c2248bf09003267417982ea8047008c5c68e4507ea3932011c02317160fdc723402387e6008a3dbca11146a2b4c5174745851a259a385c2631b1d1bde60d95c91ba11ba61c580208d73437c41046939b42097c6ee467d8026020c2cf89c125da504cb42467b80260de233ccde306c6372229ecbfd18160d8c5dc44d185da134229dcb9f16660d8c5bd44f795ae14f429d44998616267a233c9a1005626da1c0c1d303aa270a1b8c5f71ded018e031841908ce0fb2156c2ad10390b9619b912c855b192c76a42ab80761862124c1b114a9088618f8bed04420ab461c8c23002613dc478838105ca30bc12885f9186a15ac13a88e7162d088618f82b9055638fc6e189c109ee39e4110804b06e21d12110c2b91c7e004c4788e5d04a209242fc8e710ad609d45d082211b550b964e0804b05c90e064e080130492246c172c371118d0b4e53d8d4313e229ec015953714410ace159867a82bf12f424c415d87020e9c398818d06d205b42cb8399273a07043ac802109c61d6c3c5859f29f6057c4e9838f267a0c040ae925705c9057e1c083a70e6206341b4816d00421e2c391872f0eb2199c0df81c10eb600ec1698571282a057c77c86b91cd1199e00c95b482bb0054265815d2705190613a939c8c4f33f46978d2919b61c2c5a444998932348a303c01913a104863c881210f25135626a8eaf03bd16b600292fc8a87505440243ff864e07921a1c225045207ba19fc38b07fe0d6a19cc27725cd08b64f7847d13d1084e4dc847d136500e610989c10072578a109c213131a00e47b58976842707940ca8fb713120ecc191898712d600e40ba941312ed079601c8977202a263a05fc88326ca009201cc96b03ca263c05f839703ca00e41a141e5832a0d0a01cc1e50072)))) (q (q (ReplayFast.packedGroup 6 0x4c6e8460f802638da305c0131b0d180e0098d448bdb004c6e745e1802630622efc0131ab916ee0098c9c8b73004c62945b38026334a2b5c01319d915360098b3e8a8f004c5b345418026319229ec013189514ee0098bac8a73004c5fb450580262c8227fc01318b1138e0098c2289b3004c6ce44d78026390a269c01318d10ae615c8336856f0adc19b44c78026135a0d0c3370026068460c44a980263764aaa8c22892f004c715448394be00ac4f3437b842a0dea235c02b14d1118e00987168163004c0584453802611aa223c0131a1510d60098aee8863004c936422b84561ba2215c0131c41107e0098e408837004c6de441993c600ac529440b802656f20e5d2af0d66284451a81cb13a5101e009897119ad0a460ca81e484ef004c12e94971e72209c5c487b904ee0a443eb43ff8782004cb2a83c780262e221e0c0131bb10e9e00983a68777004cb3e8dd884bf004c9398dd104be357a1d3d4471acd0e8600980c728ad0da600980b501b2011c18581ee86c74534126435f9dae4e8474d8efc868f004c09f92a105d50d16020833904ee16f41264337802638fa195c0132c690c860098cd6862b004c2ef4313999e0632171c0130b0a54b427f8ab70e5a2b0216fc01315d50b6e0098e30859b004c9d742b5802638e2159c0131a190ac60098a068557004c48042a98026344a152c3950c0d0946009888e8103004c04040858026575a000c013000100ee0098cf8805f0214009c03b00260ef4017424b829a07b211fcce9199a0aa467e4221851a107a10fc6bd086204642e5420586160c2410241d794f200ac4f7418f8db233f2031c0631ce639c43668df882b700cc38640e58532028a009c013294e00ba031ce771bfa1b2436b8dfe805f00ec4e6802b005e19ea01dc02f1382004c01d821500c606344238c8080c7075c01d802f042a018c0c790570a0a056c07282cd04761fa47eb821e80c700ec01782151382018c82b88070391018e01d802f042a14a44e0801300c634741d8850502b60394697833508923c245ed418f807600bc10a88cd00260a1c0c7821f84ea0a3431341d7807600bc10a83a70a5200bc4e080130e6216141d8922f103a0cd20e5d0b31465071e2cc81950105063e025957c81bb17142e9868b0685030604f80210076160c7b481c71426030406e879502be1e443b7800b01721cbc347893b108a0bac400814d0c0e0bb43bc843481bb0304330809f01ba1cbc42940dd8182027c0108297032a00ec2cc83c7125e19a4005893b01ba063c64181e281bb00ec06083c70cd2002c49d892f1ed206542cc88a103c503060e580c11ed2284c0a6860700760a1c93640c18076135a04fc03b013e284c0eb80c1032200842a0891107321a242588ea501b903060eb80210076027c2a0872f0b061c8c29c86311426164433386f30f0a087c15880c0843f027c01085410e461cbc01d85830a7218c4333893b0016244a0ebc09f0397284c29789171e69027e00c809e81bb06c401d822f108e2ef204fc09f0076335c04f80dd1336072c1cd8f252a99037610f80dd099a06c411081d70e8618ec13e954c8443087c06e84cd036251c40eb421f81ba133404f803b2a2607bc989899b28e2088206ec09f004200ec06e899b0e56087c2fe85d90cc2544c9898cbb2d11087e06e899b013e00ec10f9513044251c42a3954c844324a49918937007627fa10fc0dd1336027c0d8852f0076198426f85fb25264c8c0eb8d65043e0cdc11080cf13d508865ef83651779087e0d8803b190607fc4c380cd1e7d07fe792818c83af00ec24180b901bd037604f80dc839700ec17581cb03dd037601d82eb03de03740e5c647111609f415a829a81bb03740b6cf250735027e01d895511e215ac0b6891912be1a444ca88dd07363c940dd86f9013e22ac18584d282db191c143816d0bfe09f4aa6852f12aa0a1c3238399039605b42ff86f904fa08fc3af851519b209d42b5802100760b9c185830900d218b40c688f112aa00ec45589870b7241b20b6c52f0c8e2554143839903961d7c13a825d11e206c4010803b12b609443218845001a05b43278c7f03ae19846dd86f7054a087c2f08987019a14f45f78c0f0e06250c0ff865b183d07fe30585bb1191075e50282e68397255401d8cb711a6180c49684df001600a417341bb850e181a0b6c03b096205b41a3839a82db15ac0a9816d2b560b9a0b6c5ff0d22137c32396a08193032460e415f8076160c1e040dd80760372053c03b010102161108dd880f32e640a38cd480c7137426c922f066900be0178063002652ca031c013005e0e6405387e5273a021429b803b00c6067c0e6882b02be00bc1cc80a7273a14dc00987e5010a018c0cf81cd074e55ac42a802109c600ec057807902ee0ffc33881fb1bc9057e01783990eb2029c1d387230026180c125815b004220420aec58b279610bc44640a782be02140178759073205740df81c5074e1cbc391803b042e004c01089c110e205dc0b6873d05560bd44e087b116ba029c1af8263196105764e3815d005d05b601d821702b6004c0108811138202bc1d083ff0555057e042802f0eb20e6400980210a0a1e2c397872302da06fc333815e82db00bc282878b073202143038bd7005e14143c58399010a181c4e08cbd12b21f7a0afc60713820c841d040a796ba) (q (ReplayFast.packedGroup 6 0x45c5cd81e5091611e44f689e9255e48c2037c921007a1b1202fc019078a0dcc15188568007004c00c891700be05e400980190d8e05b41e082b50dd209b4037841b0006107c35a86e7256e0b6a0b6c17902da00648bb805f078a19bc0bc80132c321b1c14886e907820ad40e3826d13b627644eb806f08fe283c2bd842f216220ca02fc01300bd05e6323825d002600640d880210d8e1ba41e082b500be101c33f83a9073201bc20d8003083e1abcad883c9031a209c33d86a702470d9426b40038bca232445388a91046203c966800321a501be2f282cb09c651ac2f3881709b2224418288c9083d017e15a86e90bca00641e086c703de1be4182830b09b201bc269401380321b1c263805f0246004c37c870102f20b9c0be839907820cdc20d832b04ee04b4269417d898e006402f80130df21b1c0bc82e7008e093c380881d0bba05f20cec2c504b505f617382df086a0f0419b841b056a1de4329817d09b216dc18883c709a609c40898bd082fb182413386b882f30b1c182830b07820ad427184d9043a134a009c17900be191c1569591002505e602f84c70032008429481790c8e18ec318888b103a487415184e50e4a17620bcc0210a52048c02f84c70032586437c870107921ad433381bd047a091430284e519b258f41cd817d038206fca5e84b50a8603c439d8069061e058c215412380be131c010852f024616047f795590c8e08f41e488108247017c26380192c32048ca5c80410df21c0413e84ab044208f4b1380a502f20b9c3e5830925da10aa091d3a10a5e164402f8019004228ec0e5943b031a49746c1804b03fe036401282e7033a03a40fe851703f6184409141cba74214bc2c8805f098e0064b0c802103960974323823b047a1be4380917704fa204435786ab052213243a5875f04ea1a9c384832d06ae19c492891d70b4a38ea196c6c70bc5072e297859100be131c00c81cb0a2a14240fe888b05ce1be413e953327060b9c1b486c7066e106c1e083c707fe3ce4269431380ea0f1a0fec05f098e008415182c7108a18ec0fd41cba74228ec297805f098e00640d8802103960a8c15082c703f618ec31885d9099207f425882910ce21e0c18396090cf107f6ad6827b052107ee00c86f904fa0c2c31341cb9106222c3af405f898e0ea40e5939f00bd072e26381fb075208841ba405f898e0f140fd802110be0cb429783130ebe51c42e483a9291a00648bb82c904424e8451d8591270e002400583ed0a2e12040e586e709620c6418b81fd00bd072e2c880190362436437f95070cf208441ff81ca8627131c0fd93a105ba1bbc46341fb865a14bc26382c9075200642c08f6d1e8e3fbc922955928661b9c9f683990626190418c81fb062d1e0e2c8810b04f619c4252805e8cf34abc48a88470cf10dd626393a1065a14bc16e802110be0f1400c96190d8e0974323823b07321d7c0c6827506ea178c95783570c4f19c414845e3a5da0efc3c7878d0f06189c2f19116865b131c16e82c9065a4e1c020881d05ba006436383c109c61de41e38119073606a441786ef088a0b6a417c3c7056a22841389642865b0064b0c86c704ba0e641e084e30656239420d810b01f205dc056929f065a134c215841f105e22bc18784d8898f006449788cf00162494263492f8032131c93e802e925b0f0408c84e286b30d64413492b8ef20f1c1f982da92430b2c4cc8318923b0c140f7491b82820aa248cc8010eb218d43ba879080f301e468d4917880e0ada488c5bf29cd0ade1e082b70dd123fe47f8336920f27ecafa82da920302941e348ff856a1b2420f48f9987231cc0868ba08027004ca2b419180260642064c0130191037600980dc91cb004cacf48d380264c921a1c0130685233600989629197004ca1248c780262722090c0130241231600989fc916f004c45b48c18026230245ac0131281049e00981269167004c870436780260d9a458c01311691176009845c81af004c06b443f802610fa456c013115921260098848906f004c41b41938026064a1a0c013068122ae00989309143004ca45434f80260d3a1b9c01306e513d600984f48bab004c2ea44f9802613e210cc01304311f1600987c48023004c008477380261dca21dc013087511660098458818f004c063488f802657b213dc01304f5036e00980da8213004c084476780261d9a446c0132b89222e009894e9107004c4a5487b8026576242bc01310ad060e009818290e3004c9b1439d80260e72173c01305cd2156009891c906b004c752483380262392415c0131ac1209e00994c885d7004c175482180262b2a403c01316b5201600991989003004c8c447e5802647023efc0132a251f5e0098ec48f73004c57247b180262fba3d2c0131a6d1e5e0098c1a8f2b004c6cc47938026357a3c8c0130f251e3e0098e1c8f1b004c6ca478b8026305a3c2c01318c11e0e0098e188ef3004c7144743802636ca39ec0131b991cb60098e248e57004c6cb472180261e5a38bc0130f211c3600987948e07004c63146f780263752375c013183d1ba60098d668d9b004c6b146a98026356a174c01305d107be00981ee8d23004c56f468f8026381a344c013191d19f60098e048cf7004c651467980262caa336c013193519ae0098aaa8c87004c574463380262ab2314c0131b8d189e0098b7e8c3b) (ReplayFast.packedGroup 6 0x1e5c0a281411a3d0dd616786070f2e04f40a08b44859f0b3c3cb41ff8ec207fa1b9c2eb270a1f7a18ac3e301cd0a461dd84d880730a4401c42b1872a007a0fec52d01cd0756a6880e6823b262c046c08d015e3edc1d980a914f202bc046876b077a287c0ea8f85062a29ca054c195015d0236057811d143e07f453f94d514f202344dc852128d222647e08001033202a208ec11d1372023653f80af032a14dcafc80010562025c04682a90276051c1d0411d93de29fc05781950eca07440d4858f03d215ec53c8215269a1484a2e866b112a225c4448f3727e10446b0083730222047462f4373a05e31ba1b4c77308b10d0682788ea866307bc09e82e8820314b41f194d90c7903a60748101066200640f7410182020cc400c80e905cd0406252919f0aa2011c877810101fa0362198d19f06820cc437284a52a82039c7a393db12550cc61a08647094a0d04372884d249e0da4097855108da0facaa086f10142010419843698b6216bc281953086a7089c112833c868300648bb433d91460a6c00f433181d21f7a196cb7904de2822195c9f3005629f218ac5850e621e42170c09701cd0b6618a82c5884a039a156c5510ac61c3213ec3eb224909de04d80e684ab0c9412a85fb0ee1099e1fc847d0f71093e8ab87e6848b1cfc991423d87be25ba11bc2372be248fa11bccfd1a4605145ed4235a26e039a0fec1951f3e0ef40fe8397294d07f687581fd0ada0ef40eb84672cf6066411b8235072a10641a9883c846b119c0738235003d08de87584b2840323cc47a41ff8cde1c820fec46b13d107ee1de87af072a11820f2c2e70fbe07762ff868a839746e400f41ad8ce60cda0bcc7330181046e88283b9046d039e08d80e713ce284c0ca8f6914ca05e453081ad041a129c50b91f114b506b607381950b32279c4c1808301ce24e408d8179052e29740ca8a65072e0e544d88675003d05e650980030962277a08dc11b142e039c0bc81ad041645144f380e7035a16640dec397010506b608d8a1701ce06b49578982835b26c408d8a1714c606f41de81ad14c906f64f380e70196046c50b8a630afe599452d833d03a61d948d787a70fea1c4c8988fed097e29720d6c0e713ce074c7a888e91eee3cdca55906714b905e653180e7032a29947548a608237298c073819514ca42cc4f340e781ce046c1cb8002823726c44f38a5f090645fc50b40e782363b24073411b912a298452f89e70ae653e2073c4830d7e285a054c06b0365015e1ca80211069007e05489a913a6007c30c8a1103a228bc02b962514621f9c44a8ec901ce48ec7db40e79466007c30c8a2680af28d44e9801f0c3228440e88a2f124e4c5485984f71f0a28cc516883500ad02a64e9801f145e1864508904b076602a43db86c3132502a600f8a2f1456039c2428a3108ee186450889d30ae6074405489790032080400f8619035208544e98a1103a228bc2b9811b02a9039e00f8a2f0c3228444e98a2b12460ecc0738a29195a1a5c4c9931481cf007c30c8a1113a628bc44088951d9243c407188991f82225c4338f370ae607440548979035208540cb85210a6605e451881bd085e4eeca0a81cb018a053c03584110cae06b451680e7076228ca0e5c1d12576077c8e28169145a415c51941bd803e18640d4817d842a111a0bcc3ef0d8e006425786451a3e0cc467940a9832e121c7c1914e803f02a40e581a9037a25e400f8a2b094a0d047bf80a50b9a2e6a00fc1bd12f2072c0d4801f1efe240200fc0a90956007c7a38a2c803f274c0de842f02fa007c519896d0396163425f80b302e21fd40ee40a9803e274c5198a31037a380c4bc401f93a606f44bc81cb035205f4493801f14523dfc052852302f228ac1f080a9052e2a6c1708a2c8153274c0bc8a2b0396007c51481bd12f23dfc493896d015220d4516417993a606f400f85cd039606a405289791efe28a44938b9b094a551414b8a2c803f007c0be879b13a6417c51881bd12f216644938a2b0d3615f4217934702f2020a0e5c9d31b7e071a0dec1bd039654a44d441cb837a160c0e58a31096243020e5c9d3037a160c49386c714260a5ca6984a7145a28a443e8a2a837b28cc0e581bd21b1072e0be89d3095a129c2588a291456236451841bd82fa274c519820d216628420bec195146905e62c1852f14261ccc1e18121096d05b6377892a824711241fa8796822f00f402082ea81cb236c4f8409f84be182c13687a480df0ef48df87b280bf1c3c38488c4802704a411f4003800618ec01086310032004c02f82eb0fbe19842ec83670c8a06c427182db06421ba422287791d0a10ec3928065824619ea02fc00302f2004c00c805f00ca191416c80c5036228a4037852f013e0394b1f8a2c81cb3d1c2c093230dde12c4b39888280df15f451786190916147c2eb8a1080cb0b7c1dd84350b6a136202fc0130032245c0378537000619144f3961913e605e44e98631002600640d8802100be27c4072806b00ea079479280d501a627b4946838f112a1d643ab8f770fca3bcc88e946f0fa20192072c00300de05e432283c713ce589c792813f13da122c16d406f800619144f3817913a618c431d80130032586401089a100ee245c03781ef054621142ec84c9078e00f4362875d01ca20844b9406f8c8a279c4e989a100ee006437286ef00de))) (q (ReplayFast.packedGroup 6 0x540d1805d000103c626581ef0cba197c07883bf0b2e47fa078c1ef0fbe062c02288b7063604b409480fd01f24bb4078418b925219fa078c08d0b5e028e23e8e5080bf174c927813b06361ea41df405d81f208340ec404583de19742e785d30b8e1f7c3da805f198e54cc078835b032a028c0c7804500ba062c862820b23a9063e2cc87df03de063c1c58397072a1d6412d8fe70679063ea3882d503c5028e29280a281e3017c078819525da03b20bbca23070e26f20afd3e7003d03c602f8195077d028e2c885810ff1017e3ef81ef00be197c45b89070fbe07bc02f924f0001017eaa6867e80bb01142e980b501e239f202cc1ef05d602e44be813f00b20234691818f1a5d01660bb839705d60adc09f81ef017225f406a83430c8e19141e180a300b2017437e80150c7602e455b88b70c1a057c4d284c90b0e49d413e81db00be38ea0bbc2eb027e1c020afc8290409008e01182c48273144c28386850e52108209ac7332c79048e80c80e6821b0c042f740db8bb21964392912e819b379c1fa8dec81770b6c27184d909a60f0415a86db043902c6058954d0162246c05d40b18162033427181390d52036c08684451009043609c80cd01b6138c1e381230a7a043401c81350175036e27183c70246033409c853d021a00e405d80db0cc20cec176815f003d04e6271822f02ee036c09c8661019a02ec176815f921e114a09cc4e3078e048c0668463021a00e415780b10e8602ec2228805026b05346884123819a02ec178843081b702c4066833701b6048c9b88443066d048e06683c70176138c1e782e90072043417888b081b71e2c15d86a8819b02c405d80cd01b61bcc37882d881b7138c06680db078e02ec09181390516181c09a80bb078e036c06681230272280c2998543000104e605880bb05b206ec08581390f0a1504ae385b882470f1c06d80b10176043401c812305b205340af85b3021a444c159415f817600e4058827305b104d605d85ff0516131c4cb41238176033414585ff044a18544cb84b71231033606d83c7016202ec19b8085026a0b6417180cd02be0d8c139812286c70f1c06d80b1026a02ec19b808505b20b8c066815f0f1609cc1c2415f82be1e2c395872d070a042c889415f8246042c0a6815f0566571c2d9415f91ce1e5a091c60705e60bc409186eb0a761e5c3d886c900a20dd2091c2f10072057c086862b0b710336058813505b2048c07384ad007203342714123826a021405d83c70162048c3c58363070b00e408682f10f090d8e05882d9017609ce0a684a4824704d419b8123078d05de1e980ba82bf00e408682f10a8104d6042833701b602ec145860705e6057c37a84e309b2107c16d8bc9026a134a0afc5f901760a2c126800b010a0cdc000815f1eb1036e05d827305da181c06d824b017609cc05882d90bf20d8a06dc0bb04e617fc12680090032264412d40b1878e02c40bb84e28163036c01c810d016202ec17884d2816302c40bb808486eb194412e955d08aa12ec3258384822b2e6c08a870282ef553406dc0bb003202c405d808d01b601240a2814100021a541ba9337066e20ac17988490daa22b206dc0bb02ee023405883370176175406d86cb26e20f3e0a6871c81b71bac15d86cc8163036c1e780b104cb013482b40b185c602c406d84b7099e3f4a0bbc33b0d09036e171861481630b8c30a80bb120a00e42018265017602c415288f1095e10fa058c2e30176100c1e78265054a0bec47880db096a05dc05844b580420a5a257c463021a13e429c44038bfa02ec171931a87a70cec00f43cf85c609942fe93a101764c6c2184115822a04342f042e3803202ea132c0bb2d12099417186f30de2369a171c6151322221c3be84b7099e1ed2132d313098a5a2402485fd017614341f280190c2a1df425b8775129102ee13285090a2a0124b4485fd2626149c49a80df101202dc05d82e3079e12bc28683e508060f4ca9684b485c718544c8877505c512be13285090a2a5534b4493130a4e0f3c9148da70dbe101a1e7c2650a121454b4484af079d109e21380e68a2b14b428a800088fb124423e8a688a2b14b428a850904ca15b40a18f690c2915b629785090a5a150eab286148a5b1454284816d0fc6039a28ac03909660992284c265122e49f415544d18dae0f02132c265005d131e2568000896f160c00044b5ad42137a1e9c5530cba1dd41e94265911a0994695832084cb099425a84b7095e039c48b8ed702d912de0a9830b0dfd09961e38661096a131c07384b702a60c0c13244cfa9a60002132c5f30cc2214c32483c109b2099400f44b78be612da263c4c707de3b5c20344c78be619840b68852896f1bbc42944b5807224b442844b3821655321e7c03907820f1c48b8113079e134a252c95d0a99097e2a3825f0c390e161c2879687230dfc1c8448b9e8e4e8209ac1350551121e5b48c01021a316a241d39d08db0bac2fd8372886b0c1c3ef414f829e10d221dc4d1060610d65d2803888371824131920a87ff0ffc36c86cb0ded0ffe4e585ec87db16ec39684cf0c1d0fae41481d88793283450f43bb8d2a4f1a12fc3f50e79027e12f809f0f2905b60b688a0877312bc07341d9871a07621d0ce0313750dd634a93a0859f0b3c30386850f2e051409e8141084a039c1ba83a107e634621d0c2cf0c0e) (q (ReplayFast.packedGroup 6 0xec10e808c84d31b7c04241bd82220546334870c80ff0f8c75d807f0a664f020a0c2f105e63aea098c3e30b26181c098828905160d7c2838f66807711dc509803b00321ac209cc49313d900ee01d811102723afa01dc111007604e60a380b0825720dc156403b8032023423e8477025643ec75d856505e60bf41018139027a025c1bd8d2d007504e687d85630aba0f8c2c9815111ee3e5a095c019011a03f423e41118aa2160c0de814102220064046847d26660872088c1110b0a04ac9d081bd04d20a3409c80e7055e0fc4159c78b05721cf2157c61d05721e5a09cc1bd0256044413480b1028215442c1828d0d4204bc17384770aaa026404b8139042a43ec103847d0be20232146c111025602c40a0927d027607b2134c12b043f1ca405841418222161409593a1037a11dc01c954d091e039c01781318c0e0a240a041118b0a04ac9d081bd08ee160c2a88789026200e4aa6848f01ce04443038d2d02830a2c212411180724e8423b888d1a56044437f8cf10e5219244c0821f0f0d0446446830b022104c609585ff037a160c2a881310282083e107888c828311dc00c8903011a11f489b821c826304ac2ff81bd0b0615440238945034611dc046807f08e211f2095c1bd0b0615542a88131025609a41468141080d0a36218832105e20064046847d21f60872134d54d042e10c419082f105de0802095c1bd0b06154415b80810256553211bc13b016104c60988251080e04c60de84770b06154411b82690032023423e821d226e43ec48189690262201c21242698072553421882f104d108de0de85830aaa1544095954d116a15c4460412b88ee0064046847d043a44dc87d812b0ba9087624680e6837b087406281bd01020b6c11b827d8162052c1448606846f08740de80c5005d06f616d821d018a160c2a880b1037a17fc3a241bd864210c4379814b0379087610e82372a99009e0a08026846f02c409f82da843b160c11b821d042e2f6a10ec583046e08742aa8551003230cc25c8107269e0bf41004237843a0c7c11b421d805e2234190820f834634aa04dc09b016106f625c82f105e64d3a0cdc289016104060d081490a11039610e89b281b303640728a2114f60abc541810114da11ec27b410193e2040401c80d9055e2a0c0728a2101fa066c07386ad274d066e4f880d90565040616980d9855e06f453f820f01b2066c29781bd093e09f415d8e9d0aa21a5c4f882af150652ec14640d9833614bc0de849f04fa0aec79389f114fe00e406584950bc20404aa180d885771aec1f180fd06160bfca6c81e484fb066c24f89f1037a29fc1578e9f1d4244dc51080e301fa15440e880392662032c24a821123da007c193839f1d95083e13e8a6c8337039c4f8819b1376148c15d8a6d05aa345c51084a7055e2a0c07e915f09fa1a5c4f0419b857629b416a8d17055e0e7c15d8a6d05aa129c10793f90aa2039c9d88a750a3612fc68b8a21055e2a0c2c680fd148a11bc34b83df0e92066c3d142d5855e2a0c7c489f103a6479401c42bb837a29fc157827c837b27c40748a6d0afa06f407382d50072006400182bb14ea545c22e80eb1bd50b56073847909620b6a0dec9f101d229b42cc82af09563d1c53a82d5144206f44dd839f23e90b562558f4714ea428c957820b007226ec065847f02e230cca0b8cae857714bc2c093990e723fbc0c393ed2bbe50641b442af832a0abc1698038855f06544f880e5144229ec157917f13750abe15d932f14da27c40ca8a7b0ae60abc76488950b421214b12808c855f065415742bb81ce27c40ca82b394f615cc28f9093112a3b24157c0e50d7e288213ec9f1150609f401c84890ed2074c7a888ed10e61a6c2be905109e2461a13eca830d3627c413e820d051909f6541827d137614c4157819f01f22edcb0983b3095a4a1c07342af8a622a0c3a48a21073e4ff43cc910f01ce038c1ef84ad012e0eec0a8427d950609f44f8428da2be288213ec76903a63d4429f88e901ce4fec9d68a7484e73a74073423f893e039a117c20f0071004e1518012843b29b40d7c9e903a214849fb88971e6e22e4527904b076622647e0819703d206bc80e816914ce14a439c8fb10aa63ccc3ed420597ce2e9cac48bdc83c7245c40d802e83b71854040406580ca1ba20d1c1a30e66000a0d1c717031f1a0c1e28019122e063c4468003072a01120c7d1bd072a3ad20c5c53501cd057e1468eb4825b1b9440940f194fa0edca4f40a38d2626fc6a3405d84860ea40f74045922620c41644013916e004c2e985c70b7e21d2009c045116e174c3ef805d00264e3c166873a80270114009808d014601740f7865f116e174c2e385bf0fbe007c078812d0c9a4ccc166873b08fa4bcc5cd8df304d635f2078c0f1008a004c04680a3025b22dc3d540f18026028c02e8045116e174c2e385bf0fbe193429780f10e76035497983e71e8e4ce2078c0130146150c0f74013808a22dc2e387df03de19fc49980f104b6004c18c40f1814622dc32386fe814701143ef81ef027e028c058867e814701142e785d30b8e028c3ef814303de08fc2ed40a3808a22dc3ef812d063204fc0a181ef00ba174c30a873b04ae057a02fc47d1a4501760f787df0ba6062c022808d001a006c45b80f10aaa017c02e83bf25da0c6c096812901fa4364051405d801a) (ReplayFast.packedGroup 6 0xbb421d421d80163d62075c57501d5083e40d82c8840315bc50041f78c7e1f7a0fac835052d07ce00584de83e317e474541ed801618520dec225045506ee005868081430fbc05041a187de0f520cdc3ef07b506361f783d681cf10a407341798842039a0afc42301cd054e25080e682a3103c07341458822039a0a0c4a301cd04c620980e681230244073412b8812039a093c40501cd048620080e68233192407341118c8a039a04cc09901cd043e1e880e6821b18d40734103882e039a080c41d01cd03ce20680e681130224073408b8116039a049c09301cd034629380e6819b0f9c07340c787ca039a060c53301cd02f62e78710814b1d9443f409b80160d3a008c00b0021025e113810c812b0fa4a3d407b8f76002c03d8870807700ec5cd408da16629ba03cc64b01cd01b607384ad0071015e25580e680ab1d843b180d900160eaa014c0270016089402786052b164e8476b8d9300520e4440e873120ae0d3ca90837700ae015202cc48700b2044c08c8bae80b32c440878b2280af09d41c8957d0e62015c11282970a4e016404a81f080ab002c3ba805480b30fbc005850f0a1a15642c992ef25ae548c39084b9159a2a5c35b82dd0216444c55140558bb61c8201bc055005f054c01c4029a7423f8402786051b260e6429540278086009c332860120ae0f72013c0270e2e55ec0e08ff0804f010c005802700f200a401783dd07ae56343008415031a00dc02c809729c501661508330806f00dc04c839a806f0084005803908b247ec1748037043607240d889e30d622f4a01bc1030b0616ac5128210805f00a41cd8079004e010c0058037005201e4013927f0086002c04c940f07b2437406383470b821f1409d876b005e02bc10e95fe805f06c419a938b039100a603c80270086002c01483d921ba1fbc2e2802f006e0cc4a07806d010e02e44058058806f46e422c402f80860f642df87ef0f9202941988037018e01641a3813b0d2900a602188cb00f213043f98f45098a105455b80270086002c04b802f01120cc41148028805f1dbc021800b011a00ba04bc0990526116203cc02724fe010c0058681087a55ec7ed8d93098a149c2088097156e01e40468395005d023600b84f5052642fa03cc00b078a0264046801f1426026c1138947092201e204dc73f0a4e002c09040979fb610142088043001610f46c9957b0e62149c7d8802100160f1421e86810736026404b8f4d1349025e2c885570ab2156c2c9916d13e902567a684e6805f21144fc402985421a1a013c0430c0a364c9d083910441002e013800b022200a445582aa8053002c013802e8017002c01c8027012a025c3308029017a12a204bc027111a0256005954c808b0c0c338400b808a08dc0054047884a039c0238095019a2db204ac3f107ee2daa023c425008e039a005c02700160c82042c3030679002e0058027041d01fe0f9809a808f37b45b783f31bd1002e013804700fe002c17580c1012901fe013804705d601140738ed70566025c10f82ae8017009c02382e705d60d0c02281110e4219a40058085056601fc0738097055e17e43ba86370499025e1f8810080ff009c02382e702221c84334800b0eda1dbc1758343012e01fa060c0990161025e2fc8639049901fe0138045008e0b9c08181110e4219a429982eb010a01fc2568a1280ff0d24289807f029202c203fc2e7017a006c00583430342054c03f8097011a085437d83091081021608893a1072223c2023c237008b011c02281ec80ff0874079847c808b011c022802724fa0942023c045016200f4404815f004e0b32022c0270d42009c2ce80470bfe2494022800b072a233a023c027116500ee73283f51cb5009e00c807f008e021447d802700fe011c01d954d1199009e03f80470076030401388cc818301fc023824a80ff01fc69680b0813707d40fb862c80ff011c01d843101a20b6a023c09b00fe0bc417780470076030425c811102f2165c100824701bf142cb2240a79afa09846d4409b816200ec04d8147088d026e0a580b080ff01fc0dd807f05e6023419d809b105604442fc824d0016054204dc27d00fd025639988dc80ff0bb401d807f26e2025419d814b003e102c2294095807601fc9b880470c0e029c25d809b118101fe05c82a70161011e09380950676007c06f800b007604f40a2804700fe0bb40a0819b173101fe06f8047012a051419d801f011a00ec424899100fe3ed4073862304d1049e04a833b025604c44c8807f1f6a0254046833b003e04ac098807f01ce188c06f81bd024d01fe07e84a300fd06f602080b08337244448781bc812b037c303803b0182066c04a80b08337553430384bd0512066c402428985e60bbc178922302f3085c22340df8256037c0bc954d00760a2440284bd01830a94060428981be04ac0dd817981ce00ec046833b003e188c0bc89911f6a09a44d6812684d3034424b4179807604c40628145109209a416741318076233413e82e881bf04ac01d813101fa128c079807f01be2332098c12b2a9a10c40bc954d07c604ac09885ff093e255c42994c3020e085c1d74179aa9a181c095819b05d104ae09582f105e611d4281851102f24e6c98d85f30ebd05e614488fb05e20bcc14583cf269e05e438b428b84fa0a2617982f108e100ee01d80e70512123c01c42898032))))) (q (q (q (ReplayFast.packedGroup 6 0x20c4258086811f10645298a1526162962005c00b011d021e0058087011f119c4724087810e29c404780e5064603941cb811381b22b9c19b937301521d34529846103a60d343b291e706aa235c348884307f23a548a88a6881cb29f40728a1d01063f84078d0b301b103961cb859e816758944e7408f810e023c50e83971f3e167a047c087034658942a440878a6e00ac0438a1b09f629dcb12824f0151021e0e985730056023c00c81a301b21d9405990ad235e05a406280e5112a225c4218f650fee5184389866f039e1fa41738087053a40c41d240e58b124fdc2d084e903c102ce0d180d90eca15cc2c487f51e6e1ffc44b88e327ee1684a3084e9087202ca047c0a9011e036482b816901ca25fa047c0a9011e039679b88970fcd023e3b280a90ae642b48d78169018a039404784e50e261dfc470889d0fcd03962b988031d923d9444a9459286e1684af4847708fa0944130828c811f1d943bb80a90ae6023c19b945b0f0217f428f88e1253222742d095e9059e11f2047c77700561afc1e44087837a00640d882e705d60a740278605074a1a8c1a58393267e093415482a1042e0714012826901ee00da005c1a9001600ac47240698d7e2852005c1a900d2023c108800b010e007a005c1a9011e084400580d900d202c42bf80e5143a46e4077856b0cd61534928876700e6044c0839489018201e4534842707be074c3b2815c811f01a40588251011e007c07883c7078209c415a40f1878e000403b8110811f002c06c8069016209442bf80e5143a023c11d80d505d619bc3b2878111c21ff480883950831023e0728a1d001601a4058808f01f2251c0d483950fc214a42cf8829077a07ec103967b105a594a047c0f901a603c2043c0710a9901a60d481e900d204ec154406980d2033c271406980d6002c06c857f01ca2874034801f069e094407c82a90292023c0cc815f010e05c40b78a71083214a439c84e51f620f2c2a881d30eca0694093846f14d2162c133842f01523e7c1958f51057a23a43f5888509d206ca0d2c06b035225d43df810514d1057e12880d90122045c383866f0fda3d948f1408f80d605a4043c00b01b248cc0d54069835207a40728a1d128e03e4047808700d204ec06983ea80d3039450e800b128e01a403f80f10f9e0ef41ca808281e346e41508eb309da0b9c32f81e514a658644e74069928e0e34b14802501060a84276400b81ca287487180e5143a0cac005806b068205a40b8905714e1002e1ad801f01ca2874195834f00d200a400540698afa068c054876903a60ec453884bf0d4a461c060815f14d1002e1a4857d00160f2c1af87df05420d3c0d4834901ca28741ad801f0b3e15f41e5835f00720cac07c894703323d44b1588eb14e23f0441f85850e0e03c442d812104a60694034435f81ca287419581d3018a06647a8962b11d229c479b944320ad0d6e0728a1d072a167a1a7c1a903d10d061a08f50869306a4005825103d3084415440e5835207a4472408d936616640ca8083032a29bc49e80e5143206bc0468a6d03ea0e545338675145502360728a19035e023470180a8835f0654537808d015208347b48ea914d903960ca8a6f127a42cc53681f514ce51fc8fa408d811a0394001408d834629b41a49625035e11ac0468a18835f14dc123822f0b6103960d7893d13660394297824701ce3d1c2d88a67041a459c50c40e5834629a423580e5143106be0d18a6d069226cc1a78a6908d606bc50c434f869226cc49e80e700e60e5410d83c686930e5c0e38a6908d6085c1a48a6f2c4a02a424e8275088d0d262358a1909f629a2073c003003214bc02b81110e021bfc32d86af0e8e1d7c66c80e710890d1e0df82108077126c01d433b8392058419a433380321c02198c237003d039e2fe8178819b03344b980e6817302e4963432d92e625d208fc11f02ad0c960b081c106da569a0cec5c10b7a0672190c79f0df602a217ec5f30ba1057e18a814102bd0bc608880a8852f043414b41d580ae0752177c179004e039a171c6c704f90b86095851685ab010c0c642d39ed2052450942cf81fa0b22166c1ed066d025e33b809680f7160c03d83248143016c05040ed877e03b2164c315028211ca15dc20d01f203540a742b984d20b12159c6b501510abe12390d8855b0f7c85d83148557006405442a7822218c49ad42a5862a05e214bc0c702f1085618a8472807300bc01c80f904290a3607e802e83af039c99b815e815f25cc04e40a9815e02a40ca81d6823b0c5423740a981520474085c2170551028608580a08517042c38242898216209213ec10b06650276085809c84eb042c25c421b821655da10bc10b042d0846085821a82b3042c108403982b200e20aac1550071055e0ab80388283050401c4091812200e2134c3b90071026604c80388113022401c426185c200e2128d4150071092e2538038826f04dc01c4143828600e20a6c14d007104a60948038828f051c01c4247896200e2099c133007105260a480388297052c01c413d827a00e209fc13f0071023e047803881fb03f401c40f981f200e2106c20d007108dea078038810f021c01c40f781ee00e2069c0d30071035606a8038827704ec01c4209841200e2097c12f0071078e00581e2817b172405e41db8016076a115c06b065908861148498843f) (ReplayFast.packedGroup 6 0x65c9cc81691d5a3f5200bc009019615f403481a902b2002c00b808d032a3da423f842f01b2111c02b80a902ee460c3b1883910c9005e074823f01521254223401587fe0cda004c00b001201b47a3800b001201b450980d9032a005c00a8069013a02a40359115144501ae034800b055208bc00a8195001201b450980d9002e027403580a90b1607447de80a514ed01ae054857d08aa269c4da89bd0426074421784bf0ec6116a00bc009001601b450980690552002c00a80d9028e04ec10c800900da0e0407382670151002600a82a9001202c409d8149019e11e42f0400980d619bc03d818f01b215f400486e50016091c00a806907021d942c5878105b6190c20f88d708ae2222004c06b00f60ea433f82510012002c154822f04ba005c12386ff0d5e56c43a3874b2abd005e00b800f12ea0d4a03dc00b032a01ac1288009002a1154154806900f603640dd8a1305a604dc97683bf17263794346826b1a5635ca03dc0a90016002400a8455055208bc0618fe310c61ef4383406b8012005422a800b055208bc46980d900d611e4061807705b605241e3406b84a20d0c00482a90016091cad986fd0d5601ec175813b00d501ee12185d92182154c05e406b83de0c141c74009803e08e411b801500160aa4034800902760524175866f070215f4035858301b21d943c0864326fd01ae860800a8013007c00580c900f614942c09419001203540434009801608dc11c82a9045e01a410c87df054201ac0048187101650ac667846c80f719bc11c8237001601a406682190fbe0a7406b80d900f64bb407640d780d20e042be800b0eca1e0446b88430746065497640cd846e08e400982a902864c4c0058a1305b205b4a8d40c9803e08e411b800b05520bac1a1814301a60354035818d125501ae03580878d461382035c5810a4a1d042fa93811015005600582a9045e00544d9824b1426002c154822f002a03344de806901e2269a00ac00b00d2033400a858100d6092c07480a9010e032448f80d701a6284c39c885b01b24c8c08293890359035e128824b0a4a16040748a130722060a043c00b01d2021a064c00b0496002c50980d90afe4e640b4806925da2352035c00b055208bc046401580160aa4117808d019a002c12580e901fa02a415880150162094401780d5019201dc2468b9a802b03f4005824b002a07f418a917308dd0056154814702760864035825d001603a405480fd049608bc0348623010e0b540898975002a489434b86c101ae19bc17582430ba2169a06bc48d01ae1b740cb88bb118643fc3f8814e82270b5400580e9010e02a4311852300d601a412081170fbe123406b8197022611cc1ef83fd10b2218c87f87bd029f195c53b411384ba1b0418282fd1a35035e9a88a1a819307f418a81d6818702a400589b311b206544de408f81d202a2034c0690192035c047800b04a203e41a180c2812b094404a40d780d2002c10680c9048e02a40d680d6819301a400580c9041a3da42be80d9048e02a40ca824b035e11dc337808f02261d940e987810bd6235c25f91308227094412385250b025064089932307121cfc009868a8227094403686a30b460aea06bcf6901b1030e29780c2819301a4005820d21b1030e10681552c26034c06a8828812b03e40aa408f801608341578087843a0b32034c0870d8e01a410e81ed09660322034c08701ae021c066808f012a1b1c005806902d250ac53b873314260e5438b823f04460edc337923914cd01a60438095019a125400580c307960914066808f00d226d453b8395003e01c41a040c38196440c474857d0016074c80687fb10d24f442268113029d023e00581950186032c04384950af212fc005809503fa074c70181df09aa03643fa87fb0e26160c7bb8869117e05740a78107047e0c54177847308de188434b9455011d0576217913103fe11420a7cf5114dd030e04a8069010e030c4de858d0af212fc0058f5103a61da44749187110a26cc089c42d020e09ca061c06911fa021c00583bd04aa0e8204ac087012a01a406189b50a460e5400f8f0510da07aa072c19920363f52061c39503ce007a04ac0950e26021c034800b0a4a16047d89323030e002c29285810d4617d406191b9003e086c51b4095810e025406bce0301b102563998087012a188c1584095810e002c3638e751426223c400828b072a041c04a85d0819b065400540698016082c04386c720de1f2ca859609020e0bec06e828b00d1021e1cb80868187506430282b703de0bac059c2a1258d024e2de85c10325021e0548087072a024c00f409d8032002c088835301cd024e04983130221024e00c800b06a60c4c0734087801602a429783950436075402b81110b02021c66c81792af60cca043c00b0436015c0ea854f022214bc2c88755019a027400780e68057035c13d80ff258d002e0058397010e00ac20c4087810e00ac5298329142900ae01580d9010e481c015800b14a602cc08989ce8117132c2ae856101860092041c313003d01a60cf913d031601a40bd81cd03024b1c018814e80d3067c89e809301164b1c13f81d9004a0df421a402b810e020c01580e514a6438c50e86bf1e5a58e2015c0871d0e225c79b9639112a3b2401580e500d1020e04180e5872e002a047c5510ac61c82041c0870af2020c0ba808e8107)) (q (ReplayFast.packedGroup 6 0x1f7c18c8049016a1a8c9638119025203f4054869500bd01861658307006d016600580630052010c01587df060e1a8c02c827702b25392015c0430016018c351924f013202cc18c401b8016018c0148013044e00ac0428061060204843ef84c50d46034404a92f3024e007c13b809902b24b1c00d8845034e05c204ac02900160214030802b003e0c340058029010a0c04009825904ae002c01481210fbe02540698f47042e047a04ac063044e17643518215024203443ef81ef004a10dc7eb8da70a26143404a83bf016e059406d40b78cb2059ca9686a710321a2a04ac16109ba1d441df40858092010c037c7df060600da030c02b001600a4009801f04b201bc042806105960a0c190406180c6089c2ec8121063602d403092c7025203f434a90c302fa1c7c23e86a706a20cec124408580160a1419082cb249e0c6a037c02900161f7c1818281006d016604c802e805701bc00580630052007c12c825700b20c041de81210fbe021406983010fbe0124140802a810b012435180290026089c2ec800b258e009404a8209010a1a1c0824085a1a20d440824059801600a405b80850092010c02c408584ae00a404240598fbe0c0c02c802e810b089c13f807f010902de07f82a10635021611387cf01f20c0c96387de80df089c00580630052004c1d9801f04b203a433b886a80c717f42fb832080af0be448e400b810a002c0228057015205440a2802900de23fc03182f908a5018e054806303de0c14451406f810a002c022806d039601ba042c5fd00160114036805702a205140798029010a46e414f9249002621e405b4175819a53fc05e40df834e0e6c28b8755067d02de2fe859106e6012498992c7016e1604b2c409790f6007a042c01f001605440a2802910f501d603a83728107085c666895319d234c466d9089169101160058151028a00a40418175010a00a40ba8083054601140058151028a037c14d817b012e17f403740978452025a0bdc083001605140a8802902ea037c14d8301008a01bc0b182cb00b1037e06f801e824307bc98987de810705d401480df008a002c0a287df0092048400f92c7003649441a382110726020a090c029024105d606f81ca824352243ef40df8052002c0a8814508a60974022800b024203cc0bd801905ee0be417682f501be05d40c082110b2e067c28b861b0739060609082030aca11d413a417582f600a400580f3028a054402282f505da05d410b871f030206240c181871689062610b8b37030f01c4061418384de15320c0c1cd06de07240bb40df82f6002c0a2804502ea06049a0821705ee0bd406f4181808a002c0a88145005208445598a8f04de2aa20bdc029001605140a8810882ef0e5c0894175808a0d1c0268045001605440908145005205b4113817503d201bc54885fd262213140e18013108905d60a28151009a05b409080f305da0bd438f816102ea0db40c4417585ca0e5c0db94b502e318cc28b416d96f208ac59c407585da0ba2034c43b0fbd0116005814502d9002e014800b055201d40a1814d029204dc3ef821905d617f4a8781a1009a01a41b3833d06021d4c0b1804480d3050c0a682eb2a1e0134034407582e2002c154821700ea012413e82890032041c3384075801601d413e41718552002c05cc1c5042101a617585fd00d2415c0d0408382260d640324075aa1e0064037c02900e901166b98c2b18d639545c980ab01d9002e014800b008a02a40418027017201d417581ef01aa43340a1806e8173002c01485fd0d460684006804d1e2250ac1ac81128107002c04185fd0d4609940d040838016020c38b86010d45020e12880432372020a022c00b0052063c123801900e9002e014800b0152091c05c807507521bbc351804900860644022833c8173002c155407585d607bc02480b880df0cf41828cf480d31a8c024837280171b1c014800b00d21a8c0d080490b021494128818280d300a42fe85f704a20bac0f78063027e013e182833c80170364363804f035a00a42fe86a30092002a027c01f0c4601d41e3927f0b4d00a6302804f0d4601a4037802900ae08fc9d08195015203640b7c0bd08960332034c48b00dd00e6034803882af1eac054406f80de20740ab81e9046e013c30286a3013205b400081190e020b7401c416d84d200020b4c4d10569057e57d8add0da62c0a0abc06f073220720a9c153015101be1cb93a10c0a00a4112873902be030c06582010a4223941b583910aa61554897806f04f202f2037d61700dd025604a80f901a60e340ab80890049057e9d085810721057623f80cc80230084008415b803e0844193815580ae02a2004c009157504e60048138829f00240ad4117801208b2089c00913c50416004837881e3002437640ed801208c2074c00929f503960048f0081af002444940cf8012242a066c00913d1032e00489ec819300244f540c38012268205ec00913e50296004890c813b0024484408d8012270a01dc03b0589021e1858036802b0054054407b818205e2035c211088d01a610880ee802f068c054400ba3720dca004c009038e002a004c069002e00241cb89a6802f40540058195065e00260048069001606a40ac80172a8a01ac50d81951ed203c453b406b80d201ac004800b002e06549cc8a2302d20392035c0170012032c2be800b03a2) (q (ReplayFast.packedGroup 6 0x22e05c8002811302dc0014085816a000a040d581000501fe059800280f3029c001406fa1ca000a034c0a10005019e85b800280cb4afc0014063812a000a030d0870005017e368800280bb0c9c00140558d32000a026c6730005011677f800280831234001403f8db6000a01bc6d5000500c63678002805f124400140258dba000a011c6e10005006e3118002802f1b8c001400d892a000e001800d017a006c00b8023019a00bc02a8155004a02349eb8f72804b00bc01280c304160aa2012c00d017a3d444758fc110ba008c066801b002e00bc0aa83e1004a1a7c34e80a5013a000c29180730bd23c1426183fa805f003405e801b019615bc5b04025801a02f401180cd004a1f4c0654025801a02f43a48023019a10bc00d801700aa4f140aa40238036005c0a9808f0049006e0018139011e057200bc01b0006008c477889d002e5254065401b80360096065928d112a3ddc011c00d1ea202f200dc2ab011e03340018f471be603ac0644017819e039a006c0f70006065408540038552000c00680b08007005c00680370556006c19e803100de0354069802f05560cf4037800306a6020402b8305061e0e741a880e9004a019c011403182a201140184037801a00a4018401b8556003400180b100360d4c01b80ff00ba090c0274037801a006c0588015006322840ab402f802a0b6200dc00d0162000c155806300d2007c00d8143025200bc1138225045203e4717402f8162018c02f80f301fe018200dc2190229005e0018069003e0bc400683c7072e01dc061400d855604ec0a4812f000601e4006811905ce13b400d8065010a0ce405d400d80060aac09d821900f20e5c1508149001a239400b809101120bc403f82210061005e0a48003055604ec10c807901260a8c00b884501de03a401792e9006e01a4159801f00c2083c148403780060aac09d821900f20a8c0a480ef01d2024c422802f006e32540308309085500de0a4813b025e0aac10c80ef00f203a4001809305462114006802f25d2018c1cb88e5156e0bac04280f320920c7402681f91df500be00182ab006205ac18482d5006d0036155813b0432000c03c8093054621141cb814901de03a455b820d01ce4304047852f077e153c017839512ea007c0068041007e069c06f938302be028a03cc2ab027604bc0f182ab02320b9c04585ff00f207ca045c2ab02320d1418c401b80360aac10c811102320c649798041270e0ce4779808b25562adc00c81b9065903be155808101de04b401840878596021a0bdcef325ce109a054c1fd02f101d6363807480ab015405441718d8e17420b3c6c725b90596363828a81cf039c05441618d8e09d2049c0930151057e15380a882af0ae40544151848e02a20a2c6c7090504b609680a882631b1c23641278d8e0dca090c6c703b5017602e80a88007000c054411f8d8e077206ec6c701b904660fb80a8822f1b1c08b4115832602a2088c85f0151040e36381ec81e31b1c07840018d8e000207fd5b1015103ee3638ee081f3215405440f79f3e02a2079c83b015103be6d280a881b71b1ca8d40b98d8e26aa05bc6c7271102d6363937281671b1c9ba40a78d8e198a050c6c720b902563638d2a810b1b9405440818d6602a203cc6ab015101a632380a880cb1abc05440638c6202a2030c6fd0151017e31d80a880b702042ca82a880b301a419e404d89921724281802f26b5010e1d384d88073051c1544037985639442228e4a805f25cc78a802e8033030414b4015802a00640548251092a002c16d401b8072005400c80a904a2002c021800b002a094401c801b0172111a00dc00b006e006c00a91b900522e6c053801e8087126c244849d042a29a201cc0390016005401b80290036029c5cd801901523d1c6be8da91cd64a5413187ad2af6398201cc1cb002900de00a801901521254128401b802a00640548251092a005401b8019015246e4128800b00720b5c00d80a1020620aa00dc01500720b5c00c80a92372002c41585f70c2617440058015003202a401c82d7105604c40058037002a0064000801b0b5100e600a800b008600a400a82ed05d200648dc802700b600e2021c2f7022a094201cc9ab04b500de005801504a200dc024804305ee00640548495022900de014800b002a09448dc801f008600dc0538b9a806f006424a80a8802b002c00a802a80631bfc05440158062002c031801504ba00a400983dd0d4613140868111006e089c42280a90902057c1b84037a4fe0054014838e806300540058029008602141c7401b8b020f7200ac00b00c6007c01b80150eb2006c0268029072a0194089401b833601e200ac0370eb2006c00f800b002a0c5c30b831d006e0a6415080590072013401880fb01ee018434a805e80c306fc0ac40398542002c0148f1100be01240328113072600e202fc03101f603dc10b92c701dd016600f8037001a3f5a01bc01b002a0c5c0058321059600a419e800b00c61bfc013837280571bfc0ab4015802a006c00f802b006e01240148fd7067900ae00580630052004c0218059098a00ac35182190fbe034409382a1108a1f4202cc0430016018c1ee40158036002c031801522d200a419e9309006f002c01482eb00c21f7a00ac01b003e00a402c833d0016018c02f830700c200dc02486a30232005202fc33d00c6) (ReplayFast.packedGroup 6 0x2fc23a817f0a061392010c041085e44a47588832803b03642bd80130116037c00e80cd01d210bc00a883310ca06d48fc80e3072a03040bd8318803b00b418a8141011201ea009c0df0122007403f808100250076048865f0cb619842e985f30116037c33780d9003a042c43a8021063e0b441288119046a0c54080823f29860bdc0838082805b050411a402181160244330865b0ba617cc43a864f0012037c06c800301e607c401487e90192027405280bd0e321c5465a85c30b96015445280ad2a95007614782950fbd006607380ca8013135c001c00906fe0e543ac8003012d003e06f82508007007400487370e721c9c1bf83950eb21d541cb8ab70eb6452c001803d065a02bc09e813f01ba00ac00c88b70bb1000e07a803901ea0c7c00f80d90e6e0e5c10d800f001a030c001917100d20194022865f0196046411f8234800703c407a873705d201d417982a300061d1c095861e803b002439b873906fe0e543ac83970eb62b2400e914b003e2bf4564826d04c6006c56d8acf02f62a4c0458074803b2bf454e826f003d002601680d9001201fc08b4009804200b43ac801d196e002407780b1006a036200ec0210162036400e802d0eb21cd40198065006b094417f804d11f100ce0588251002a446401a4021804200b400e82df0526518c3aa87590eb6044c00f882706de15dc019808b25ce010a019c293003e036418f80cb0af6013403380b916020b82010c02d003a0a4ca3187590226007c413910b033a010a00ec02d003a00cc8dc8759005a007401980210e6a007c93d887a806b009c01d403381be016a010c759005a007401080650066007c02b8042806746e401640218eb2008402280ee804300b401087590e26171c43a825123720c7c06c801f001a01342bd80bd02321d8c219877b11be22fc00b801b046a08fc18a80272a0611d2016c02d01be17ec0228033237a004a019c02d01be1d642fd80650056002c042947101ea518c0199119000100ce07a802d0eb217ec0328033010a51c4a4684db01ee012c0498399291d00ce0708adc805b1d640888336804f040c07c401d850e4e72004c5fb0089001606f80270bca00241368005003a017c16580070dd61784005878b046620347729589060a1ec200ec0ab029d0016004805f006a00740998149188a00d400e81330012009c13685e501be0b2c29d8033029e0014182841b0b71007606f803500160024013826d00be0b2c01b803f003a00b41fa9219101a3b94182889f18a900b601a80370a09007606f82cb0012017c013826d006a002c01b803f0bca0c1400e8b07163a00cc0a78005083500762f29219005a20543e3801d00fa014c5d4403f8c422c946368c71176616b4076403781be0024013826d0596018c1618621007d00d601a80df05861884043802a806b001c0278702804f198401b80270012017c06f82cb00c6001c0238d7b17ca35d41828d3b00a200d46274051800e011c01b804f825e111a023c0370012017c0318149199600dc0a48661004e018c6618305006e052400480df0596018c0238cb9006a2f12023c063006e05240998c3c806f002402f80df00c60b0c01b80470016013c46840478012017c0318007008d00de004805f00c6001c01b8047810e35ea01bc00900be037c1658063058618840058037008e0c145a6805116362d4c5858b4b006b00d49ea80e480a318845898051174e3124ae38c4c80a314043e087c31dca1f340728204808f017c6bb8b5718a22fac01a82710a024efc072403781be018c1618137067a0c44665400981be018c161860301be0b2c00482c3000e301401b8b0d02922f2a01bc0df058600241658007180a002c60183f504de4bf40288bab026e2f2a004c0df058618840048037008e021c00a40378012179403180df058618840058036807f04dc00f821f053500de084854704be1cf42d6814e8013179406f8037015600240a7835d04ba006c130839a806f037c161800709fe04cc2f64007807e026401b80df0586198400380270e79001e01b80df0596018c161803f006211dc00680871812353c5b880ed000a001a043c0df0586021a027c621009d00de01b8336813300fc01b84770c420f2c1f882c5024e026406d8445130a301a06dc621079611dc1f882c529c2049c018803705e6111461b4099824e00c401b844501320b0415f8c3717d20be45f98263001a0cc204cc00d024e00dc01f83f1088a301c1638d4d08ee036c31083cb058a026400f83050e15049e06f82cb007e0b0c2a240a9862a02a2013c0270bfa011200ec625029d003e2e2801d001e08a42e992c7008a0ba2090c5fd0112019411a40c7803e0e54089401199b2031c399872f0e46004207cc0f900160c54091411f8cde008a001d289000504660ba8002822f06b4001407580ea000a08ac16f000504460b48002821705c4001410385c6000a07fc167000503ee0b2800281f30584001403b8076000a07bc145000503d6098800281e7049c00140f18242000a077c8ff000503ae08f800281bb037400140e9822e000a073c7e7000503862b4800281bf040c00140db8882000a05dc0f5000502e62cd8002816f03c400140b59072000a059c0e1000500060008002814f3f8c00140a39992000a050cc27000502562a58002812703ec001409181b6000a047d1910005)))) (q (q (ReplayFast.packedGroup 5 0xe5c1ca8015003e006c060805f011603640bd8005018645c40658195023208fc1524005803600c40028027003a0b140a38446803b00c400e802780661f7a00ec14b029a05b2003c0d900121c6c000805f0026021406f8003000e009c00e802d01be0944301402d81be1c6c00e836506c200b49c5800f0d1100b60078628804f000401880070012004c2ef836506c20b6433683250cf9001e0008697000d000600080df0bfa019400a400781be0052000c001063e004c00480df0cde03640018007001a01bc461889d10c2009c01c811302ee00d41ca802d018601ac00f80c90a3a065429780710036046415681788073000c06c866f01be0024009800700020c7c03788c3113a009c006871b019200ec3f44027804e044c01bc71b0039009e00680390069001e00780018026002404580df0cde03640018001059603cc2fe80070226009c01e8005006e125a01ec00d006a0e541cb801f00d6006c68d852f02f500b60069323030a01aa013c00301b20024009800101be0b2c07985fd000e044c3378477004e00d401c889b117e00b40374039872a007c00c805d0036065411f8118806b0094461889d0032065405e87490141009e23b8007022619bc00280251176230c0da889d10c2009c8b0817701960e54061806d0496007c05380cc800f037c337871b000e11dc00e8005004a22ec46181b5113a009e23b80c92646032c947923d028213ac82880cc803b0324991852909ca00f401340078e36037c165801d000a001c06493230a52139403583470382016200ec7d705b21e4c19283610d1d00063ef801d006a0364004871b0026000c06480cb0a5200bc01c84e50076000409f803d864a070410883348077004c00482d90bbe0c941b0867c8073037c00585fd00ca00aa01ac0d900121c6c06f8003032a032408a93230092002ca878120803b00740894021872e239200ec0130116007403285fd004200d423b8037808200bc07480a9019500d63ef8395072e007c061803325ce3bcc091807700362e72019c33d027e346a010c01d00ca17f43ef80c50cde000c0068021006a219c0194035801a03642bd801301be20cc21780cd062a0e5c0608179047e07a200ec0d90af61f7c062801301be19bc001801d001a008401a8867106610b421780cd062a08d423a823f249e009a01ac00d006722f4011802d80ba0ac2010c00d0042219c45e802500360ac2010c00d0146113c06483cb030a4c8c081806a803b037406c8003003a037c2bd8021019a01043ef80d501a603f418d83b3005a21944338f77112e1e8494780bd032a032a016c0412a1e1f7c06280df0cde028c41980c9085a) (q (ReplayFast.packedGroup 4 0x11cc11e82c8801b1a5c00480070a5e003450980d9001e083408d808c801f03642bd804d000e06a40ac8107001e047421687491ea20284474862110ce4ecc152400f81b21d8c29180730e921e744758fc121ed003634b80cf049608fc23284690a461da400780c9097e003442c8f7722122922006c0c90a4606a400687d510ee3ddc884400f83ea0002006c0c9079a46ec05d8847018d002623b8a1301b215ec0268007001a0834520808c800f1f64002c3ad0195000e0ca806d047e017408c400181b2045c00280010bfe019406f802905a2018c009800901160364001800f003a03249cf80070d79003e002800101d6197c06f80290bfe036400193230196003c9cf83990186148404a400fa6460194272850301a2040c07f80fd08e9001e0148225099a1c6c00e8113003e4e7c120836b00ba001c00d83ec800f01b4060802102f60d5c18c4005800217fc03280df05a2004c015400181be000434b8015000a004c0048085000e1e4c1ca81130fae0d849c5868e800f001c00f80130116027c9738108800f003c002866f01b20034003801f00ba005c45e88c31eca227400c8195016602f2003c0d90012000c00e9323000d007606483950e36044a003c00d0026002406f80d900060e541cc8113006e01aa002c0070226000434b801301be) (ReplayFast.packedGroup 3 0xe3cd81a90006003c00385a5001a03343cd80b7001216440d4801f0026157c3b0856700f202d442c87dd1176029c036815b011e01c4011800b024a112472f40038a5e003406681a90f361d3c00a801f00261d84ab680b510b2029c001810d01b204d408240158e9e06a431b875f072a0004389873102260664064881f1e9d004e00680cd002601b40309073014d004e00385a5001a03343cd80b7001203ec02e8769000602d406c88bb023e1c32006c00d049608fc291801309e6007a009c1a90f36003e1ca8104801b0034004800703521e6c0078159020e0854039810517360e5410d400f801a001c10680fd011a))) (q (ReplayFast.packedGroup 2 0x146406485850e620ec4427810f0135002600380cb0ade0e0a003c0070006030c06b820b07021952003cf69000b46cc05980d8800700143cd8009001a02dc06680030002160c1ef905110de18bc06781f50192001c337871711a61c4c0b98112800f0f7c82881b51176009422f86210021000e0018a130001) (q (ReplayFast.packedGroup 1 0x455407340038f361da400380cb0ade000c04692ed070213ba001c007019654740668009062a164c017856f000a033c00180c30f36067c0b18749241a) (ReplayFast.packedGroup 0 0x4002800321c602f2002c003017a0654065808d076a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35121 : (runProg 6 (evenMask 217) (s35121,get4 s35121 0) p35121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h29 h30 h32 h38 h64 h78 h87 h91 h92 h93 h96 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z773,(R Z5176 u78 78),Z773,Z773⟩,⟨Z1864,Z6974,Z1864,Z1864⟩,⟨(R u113 Z2556 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z166,Z3715,Z166,Z166⟩,⟨(R u92 Z1023 92),(R (R Z5785 u32 32) u96 96),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2054,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2054,Z2054⟩,Z2769⟩,⟨⟨(R u87 Z342 87),(R Z4124 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1185 87),(R (R Z6700 u64 64) u128 128),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u107 Z2227 107),(R Z7345 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2892 u128 128)⟩,⟨⟨Z499,(R (R Z4828 u32 32) u96 96),Z499,Z499⟩,⟨(R u92 Z1349 92),(R Z6849 u30 30),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2356 109),(R (R Z7485 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5275 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1884,(R Z7007 u30 30),Z1884,Z1884⟩,⟨Z2628,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z190,Z3764,Z190,Z190⟩,⟨(R u87 Z1071 87),(R Z6066 u30 30),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2081,(R Z7263 u30 30),Z2081,Z2081⟩,(R Z2809 u23 23)⟩,⟨⟨(R Z375 u16 16),(R (R Z4216 u32 32) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1213,(R Z6739 u30 30),Z1213,Z1213⟩,⟨(R u43 Z2249 43),(R Z7384 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z2972 u60 60)⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z6880 u64 64) u128 128),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7541,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3579,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R (R Z5466 u32 32) u96 96),Z926,Z926⟩,⟨(R u38 Z1953 38),(R Z7056 u16 16),(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨(R u124 Z2669 124),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1124,(R Z6316 u30 30),Z1124,Z1124⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7299 u16 16),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u87 Z2832 87)⟩,⟨⟨Z393,(R (R Z4566 u32 32) u96 96),Z393,Z393⟩,⟨Z1239,(R Z6771 u16 16),Z1239,Z1239⟩,⟨(R u45 Z2307 45),(R Z7414 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z2992⟩,⟨⟨(R u92 Z605 92),(R Z5057 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6911,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3658,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,(R (R Z5757 u32 32) u96 96),Z992,Z992⟩,⟨Z2021,(R Z7138 u30 30),Z2021,Z2021⟩,⟨(R u113 Z2714 113),Z7833,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3878,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1142,Z6510,Z1142,Z1142⟩,⟨Z2203,(R Z7325 u16 16),Z2203,Z2203⟩,(R Z2864 u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z4741 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,Z6801,Z1316,Z1316⟩,⟨(R u109 Z2324 109),(R Z7457 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3105⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5098 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),Z6938,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),Z7664,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,(R Z5186 u78 78),Z808,Z808⟩,⟨Z1870,Z6979,Z1870,Z1870⟩,⟨(R u49 Z2579 49),(R Z7703 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z174,Z3733,Z174,Z174⟩,⟨Z1027,Z5807,Z1027,Z1027⟩,⟨Z2059,Z7210,Z2059,Z2059⟩,Z2778⟩,⟨⟨Z348,(R (R (R Z4149 u32 32) u78 78) u96 96),Z348,Z348⟩,⟨(R u87 Z1189 87),(R Z6715 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2233 107),(R (R Z7363 u16 16) u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z506 u78 78),(R (R Z4863 u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1353,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1353,Z1353⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7504,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5373 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1888,Z7014,Z1888,Z1888⟩,⟨Z2651,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨Z194,Z3794,Z194,Z194⟩,⟨Z1096,(R Z6234 u16 16),Z1096,Z1096⟩,⟨Z2085,Z7270,Z2085,Z2085⟩,Z2816⟩,⟨⟨Z381,(R (R Z4276 u32 32) u96 96),Z381,Z381⟩,⟨(R (R Z1222 u23 23) u32 32),Z6750,(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z2978⟩,⟨⟨Z565,(R (R Z4942 u32 32) u96 96),Z565,Z565⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),Z6887,(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨(R Z2482 u128 128),(R (R Z7556 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z930,(R (R Z5471 u32 32) u96 96),Z930,Z930⟩,⟨(R u38 Z1962 38),Z7068,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z2673,Z7801,Z2673,Z2673⟩⟩,⟨⟨Z261,Z3843,Z261,Z261⟩,⟨Z1128,(R (R Z6346 u64 64) u128 128),Z1128,Z1128⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7303 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2841⟩,⟨⟨Z397,(R (R Z4572 u32 32) u96 96),Z397,Z397⟩,⟨(R Z1253 u96 96),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u45 Z2311 45),Z7428,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R u92 Z610 92),(R Z5067 u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6919 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),Z7635,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3359⟩⟩,⟨⟨⟨Z139,Z3675,Z139,Z139⟩,⟨Z999,(R (R Z5769 u32 32) u96 96),Z999,Z999⟩,⟨Z2032,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2032,Z2032⟩,⟨(R u113 Z2725 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3882,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1146,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1146,Z1146⟩,⟨(R u43 Z2210 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2870⟩,⟨⟨Z459,(R Z4753 u78 78),Z459,Z459⟩,⟨(R u92 Z1334 92),Z6821,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u109 Z2328 109),Z7461,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z724,(R (R (R Z5150 u32 32) u78 78) u96 96),Z724,Z724⟩,⟨(R u107 Z1827 107),Z6942,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),Z7668,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z5198 u32 32) u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1876,Z6984,Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z180,Z3741,Z180,Z180⟩,⟨Z1031,Z5972,Z1031,Z1031⟩,⟨(R u38 Z2063 38),Z7230,(R u38 Z2063 38),(R u38 Z2063 38)⟩,(R Z2784 u102 102)⟩,⟨⟨Z357,(R Z4156 u78 78),Z357,Z357⟩,⟨(R u87 Z1193 87),Z6723,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2238 107),(R (R Z7368 u16 16) u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2942⟩,⟨⟨(R Z510 u78 78),Z4869,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u27 Z1385 27) u28 28),Z6861,(R (R u27 Z1385 27) u28 28),(R (R u27 Z1385 27) u28 28)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7511 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z904,(R (R Z5378 u32 32) u96 96),Z904,Z904⟩,⟨(R u45 (R u38 Z1899 38) 45),Z7023,(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨(R u124 Z2659 124),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u1 Z211 1),Z3811,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1102,(R Z6272 u16 16),Z1102,Z1102⟩,⟨Z2095,(R (R Z7286 u64 64) u128 128),Z2095,Z2095⟩,Z2821⟩,⟨⟨Z385,(R (R Z4432 u32 32) u96 96),Z385,Z385⟩,⟨(R (R Z1226 u23 23) u32 32),Z6759,(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨(R u107 Z2275 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u124 Z2984 124)⟩,⟨⟨(R Z589 u28 28),(R (R Z5012 u32 32) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R Z1571 u78 78) u96 96),Z6895,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R Z2486 u128 128),(R Z7597 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,(R (R Z5611 u32 32) u96 96),Z934,Z934⟩,⟨(R u38 Z1967 38),Z7079,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u49 Z2682 49),(R (R Z7807 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z268,Z3861,Z268,Z268⟩,⟨Z1134,Z6401,Z1134,Z1134⟩,⟨Z2176,(R Z7308 u16 16),Z2176,Z2176⟩,Z2847⟩,⟨⟨Z401,(R (R Z4582 u32 32) u96 96),Z401,Z401⟩,⟨Z1290,Z6785,Z1290,Z1290⟩,⟨(R u109 Z2315 109),(R (R Z7433 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u45 Z622 45),(R Z5072 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1771,(R Z6925 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2516 113),(R Z7655 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3378⟩⟩,⟨⟨⟨Z158,Z3683,Z158,Z158⟩,⟨Z1008,(R (R Z5774 u32 32) u96 96),Z1008,Z1008⟩,⟨Z2046,Z7164,Z2046,Z2046⟩,⟨(R u38 Z2742 38),(R (R Z7845 u64 64) u128 128),(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨(R u87 Z329 87),Z3886,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1177 87),Z6610,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2216 43),(R Z7336 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2879⟩,⟨⟨Z472,(R Z4764 u78 78),Z472,Z472⟩,⟨Z1338,Z6826,Z1338,Z1338⟩,⟨(R u45 Z2332 45),Z7466,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5155 u32 32) u78 78) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1849,Z6951,Z1849,Z1849⟩,⟨(R u49 Z2532 49),Z7675,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z828 u96 96),(R (R Z5270 u32 32) u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1880,(R Z7003 u30 30),Z1880,Z1880⟩,⟨(R u113 Z2614 113),(R Z7769 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z186,Z3760,Z186,Z186⟩,⟨(R u92 Z1035 92),Z6012,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2067,(R (R Z7247 u64 64) u128 128),Z2067,Z2067⟩,Z2792⟩,⟨⟨Z365,(R Z4176 u78 78),Z365,Z365⟩,⟨(R u87 Z1197 87),(R Z6732 u16 16),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2243 43),(R Z7378 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2963⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4884,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u124 (R u92 Z1459 92) 124),Z6869,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨Z2435,(R Z7534 u30 30),Z2435,Z2435⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z920,Z5386,Z920,Z920⟩,⟨(R u38 Z1946 38),(R (R Z7033 u64 64) u128 128),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2664,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z226 65),Z3825,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1111,Z6301,Z1111,Z1111⟩,⟨(R Z2099 u102 102),(R Z7293 u16 16),(R Z2099 u102 102),(R Z2099 u102 102)⟩,(R u87 Z2828 87)⟩,⟨⟨Z389,(R (R Z4554 u32 32) u96 96),Z389,Z389⟩,⟨(R u87 Z1231 87),(R Z6765 u16 16),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u45 Z2299 45),Z7403,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z2988 124)⟩,⟨⟨Z596,(R (R Z5017 u32 32) u96 96),Z596,Z596⟩,⟨(R u29 Z1588 29),Z6905,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2496 49),(R Z7601 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3652,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z969 87),(R (R Z5616 u32 32) u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2006,(R Z7109 u30 30),Z2006,Z2006⟩,⟨(R u49 Z2700 49),Z7819,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3874,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1138,Z6476,Z1138,Z1138⟩,⟨Z2199,(R Z7316 u16 16),Z2199,Z2199⟩,Z2856⟩,⟨⟨Z405,Z4596,Z405,Z405⟩,⟨(R Z1305 u93 93),(R (R Z6792 u64 64) u128 128),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 Z2320 109),(R Z7453 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨(R u109 Z659 109),(R Z5086 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1780 u102 102),(R Z6930 u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2520 113),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3388⟩⟩,⟨⟨⟨Z162,Z3708,Z162,Z162⟩,⟨Z1019,(R (R Z5779 u32 32) u96 96),Z1019,Z1019⟩,⟨(R u38 Z2050 38),(R (R Z7179 u16 16) u30 30),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R u38 Z2754 38),(R (R Z7851 u64 64) u128 128),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4010 u32 32) u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1181 87),Z6666,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2223 43),(R Z7340 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2888 u128 128)⟩,⟨⟨Z484,(R (R Z4789 u32 32) u96 96),Z484,Z484⟩,⟨(R u92 Z1345 92),Z6834,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 Z2336 45),Z7474,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3163⟩,⟨⟨Z756,(R Z5161 u78 78),Z756,Z756⟩,⟨Z1858,Z6963,Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z774,(R Z5181 u78 78),Z774,Z774⟩,⟨Z1866,Z6975,Z1866,Z1866⟩,⟨(R u113 Z2557 113),(R Z7697 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z167,Z3716,Z167,Z167⟩,⟨(R u92 Z1024 92),(R (R Z5788 u32 32) u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2055,(R Z7193 u30 30),Z2055,Z2055⟩,Z2771⟩,⟨⟨(R u87 Z343 87),(R Z4128 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1186 87),(R (R Z6708 u64 64) u128 128),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2228 107),(R Z7347 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u49 Z2902 49)⟩,⟨⟨Z500,(R (R Z4859 u32 32) u96 96),Z500,Z500⟩,⟨Z1350,(R Z6850 u30 30),Z1350,Z1350⟩,⟨(R u109 Z2358 109),(R (R Z7488 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5276 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1885,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1885,Z1885⟩,⟨Z2647,(R Z7776 u30 30),Z2647,Z2647⟩⟩,⟨⟨Z191,Z3767,Z191,Z191⟩,⟨(R u87 Z1072 87),Z6070,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2082,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2082,Z2082⟩,(R Z2810 u23 23)⟩,⟨⟨(R Z377 u16 16),Z4232,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1214,Z6740,Z1214,Z1214⟩,⟨(R u43 Z2251 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u124 Z2973 124)⟩,⟨⟨(R u107 Z551 107),(R Z4912 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R Z6883 u64 64) u128 128),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7542,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,(R (R Z5467 u32 32) u96 96),Z927,Z927⟩,⟨(R u38 Z1955 38),(R Z7062 u16 16),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨Z2670,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨Z244,Z3831,Z244,Z244⟩,⟨Z1125,Z6326,Z1125,Z1125⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7300 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u87 Z2833 87)⟩,⟨⟨Z394,(R (R Z4567 u32 32) u96 96),Z394,Z394⟩,⟨Z1240,(R Z6773 u16 16),Z1240,Z1240⟩,⟨(R u45 Z2308 45),Z7415,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z2997⟩,⟨⟨(R u92 Z607 92),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6916 u64 64) u128 128),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3660,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z993,(R (R Z5759 u32 32) u96 96),Z993,Z993⟩,⟨Z2023,(R Z7139 u30 30),Z2023,Z2023⟩,⟨(R u113 Z2718 113),Z7834,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨Z1143,(R (R Z6530 u64 64) u128 128),Z1143,Z1143⟩,⟨Z2204,(R Z7327 u16 16),Z2204,Z2204⟩,(R Z2866 u64 64)⟩,⟨⟨(R u65 Z446 65),Z4745,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1317,(R (R Z6805 u64 64) u128 128),Z1317,Z1317⟩,⟨(R u109 Z2325 109),(R Z7458 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z5117 u32 32) u78 78) u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1815 107),Z6939,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),Z7665,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z810,(R Z5188 u78 78),Z810,Z810⟩,⟨Z1873,Z6980,Z1873,Z1873⟩,⟨(R u49 Z2588 49),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z176,Z3735,Z176,Z176⟩,⟨Z1028,Z5838,Z1028,Z1028⟩,⟨(R u38 Z2060 38),(R Z7218 u30 30),(R u38 Z2060 38),(R u38 Z2060 38)⟩,(R Z2781 u102 102)⟩,⟨⟨Z353,(R (R (R Z4150 u32 32) u78 78) u96 96),Z353,Z353⟩,⟨(R u87 Z1190 87),Z6716,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2234 107),(R (R Z7364 u16 16) u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z507 u78 78),(R (R Z4864 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1358,Z6856,Z1358,Z1358⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7506,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5375 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1889,(R (R Z7015 u64 64) u128 128),Z1889,Z1889⟩,⟨(R Z2652 u60 60),(R Z7782 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3795,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1098,(R (R Z6257 u16 16) u30 30),Z1098,Z1098⟩,⟨Z2092,(R (R Z7271 u64 64) u128 128),Z2092,Z2092⟩,(R u87 Z2817 87)⟩,⟨⟨Z382,(R (R Z4330 u32 32) u96 96),Z382,Z382⟩,⟨(R (R Z1223 u23 23) u32 32),(R Z6755 u30 30),(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,⟨(R u107 Z2272 107),(R Z7392 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2979⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4946,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),Z6889,(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨Z2483,(R (R Z7563 u64 64) u128 128),Z2483,Z2483⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z931,(R (R Z5472 u32 32) u96 96),Z931,Z931⟩,⟨(R u38 Z1964 38),(R Z7073 u30 30),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u124 Z2674 124),(R (R Z7802 u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u38 Z262 38),Z3847,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1131,(R Z6368 u30 30),Z1131,Z1131⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7304 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2843⟩,⟨⟨Z398,(R (R Z4573 u32 32) u96 96),Z398,Z398⟩,⟨Z1254,Z6779,Z1254,Z1254⟩,⟨(R u45 Z2312 45),Z7429,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u92 Z611 92),(R Z5068 u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1731,(R Z6920 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3372⟩⟩,⟨⟨⟨Z141,Z3677,Z141,Z141⟩,⟨Z1001,(R (R Z5770 u32 32) u96 96),Z1001,Z1001⟩,⟨Z2041,(R (R Z7151 u64 64) u128 128),Z2041,Z2041⟩,⟨(R u113 Z2726 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3883,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1147,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1147,Z1147⟩,⟨(R u43 Z2212 43),(R Z7332 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2872⟩,⟨⟨Z460,(R (R (R Z4758 u32 32) u78 78) u96 96),Z460,Z460⟩,⟨(R u92 Z1335 92),Z6822,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2329,Z7462,Z2329,Z2329⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5151 u32 32) u78 78) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1828 107),Z6943,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),(R (R Z7672 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z825 u78 78),(R (R Z5212 u32 32) u96 96),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1877,(R (R Z6991 u64 64) u128 128),Z1877,Z1877⟩,⟨(R u113 Z2605 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z182,Z3756,Z182,Z182⟩,⟨(R u92 Z1032 92),Z5984,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u38 Z2064 38),(R (R Z7237 u64 64) u128 128),(R u38 Z2064 38),(R u38 Z2064 38)⟩,(R Z2785 u102 102)⟩,⟨⟨Z359,(R Z4166 u78 78),Z359,Z359⟩,⟨(R u87 Z1194 87),Z6724,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2239 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2946⟩,⟨⟨(R Z511 u78 78),Z4870,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1453 92),(R (R Z6862 u64 64) u128 128),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7517,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z906,(R (R Z5380 u32 32) u96 96),Z906,Z906⟩,⟨(R u109 Z1930 109),(R (R Z7026 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2660,(R Z7787 u30 30),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z213 1),Z3818,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1105,(R Z6274 u16 16),Z1105,Z1105⟩,⟨(R Z2096 u102 102),(R (R Z7289 u64 64) u128 128),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u87 Z2822 87)⟩,⟨⟨Z386,Z4436,Z386,Z386⟩,⟨(R Z1227 u32 32),Z6760,(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u124 Z2985 124)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5014 u32 32) u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1572,Z6898,Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R Z7598 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,(R (R Z5612 u32 32) u96 96),Z936,Z936⟩,⟨(R u38 Z1969 38),(R Z7086 u30 30),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u49 Z2688 49),Z7810,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z276,Z3866,Z276,Z276⟩,⟨Z1135,(R Z6416 u30 30),Z1135,Z1135⟩,⟨Z2177,(R (R Z7311 u16 16) u30 30),Z2177,Z2177⟩,Z2850⟩,⟨⟨Z402,(R (R Z4584 u32 32) u96 96),Z402,Z402⟩,⟨(R (R Z1301 u91 91) u93 93),Z6786,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u109 Z2316 109),(R Z7435 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5078 u32 32) u78 78) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1772,(R Z6926 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2517 113),(R Z7656 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3382⟩⟩,⟨⟨⟨Z159,Z3684,Z159,Z159⟩,⟨Z1016,(R (R Z5775 u32 32) u96 96),Z1016,Z1016⟩,⟨Z2047,(R (R Z7169 u64 64) u128 128),Z2047,Z2047⟩,⟨(R u38 Z2748 38),(R (R Z7847 u64 64) u128 128),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨Z330,(R Z3979 u78 78),Z330,Z330⟩,⟨(R u87 Z1178 87),Z6612,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2217 43),(R Z7337 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2882⟩,⟨⟨Z475,(R Z4766 u78 78),Z475,Z475⟩,⟨Z1341,(R (R Z6828 u64 64) u128 128),Z1341,Z1341⟩,⟨(R u45 Z2333 45),(R (R Z7467 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z751,(R (R (R Z5156 u32 32) u78 78) u96 96),Z751,Z751⟩,⟨Z1850,Z6955,Z1850,Z1850⟩,⟨(R u113 Z2549 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z5271 u32 32) u96 96),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1881,(R Z7004 u30 30),Z1881,Z1881⟩,⟨(R u113 Z2616 113),(R Z7770 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z187,Z3761,Z187,Z187⟩,⟨Z1038,(R (R Z6025 u64 64) u128 128),Z1038,Z1038⟩,⟨Z2068,(R Z7259 u30 30),Z2068,Z2068⟩,Z2795⟩,⟨⟨Z366,(R Z4184 u78 78),Z366,Z366⟩,⟨(R u87 Z1198 87),Z6733,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u43 Z2244 43),(R Z7379 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2965⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4885,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R u92 (R Z1460 u91 91) 92) u96 96),(R (R Z6873 u64 64) u128 128),(R (R u92 (R Z1460 u91 91) 92) u96 96),(R (R u92 (R Z1460 u91 91) 92) u96 96)⟩,⟨(R Z2456 u64 64),(R Z7537 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z921,Z5408,Z921,Z921⟩,⟨(R u38 Z1947 38),(R (R Z7036 u64 64) u128 128),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u124 Z2665 124),(R Z7791 u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3826,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,Z6304,Z1114,Z1114⟩,⟨Z2100,(R Z7294 u16 16),Z2100,Z2100⟩,(R u87 Z2829 87)⟩,⟨⟨Z390,(R (R Z4556 u32 32) u96 96),Z390,Z390⟩,⟨(R u87 Z1233 87),(R Z6766 u16 16),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u45 Z2300 45),Z7405,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2989⟩,⟨⟨(R u92 Z597 92),(R (R Z5019 u32 32) u96 96),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u27 Z1591 27),Z6906,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2505 49),(R Z7603 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z986 u91 91),(R (R Z5754 u32 32) u96 96),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2017,Z7110,Z2017,Z2017⟩,⟨(R u113 Z2708 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3875,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1139,(R (R Z6490 u64 64) u128 128),Z1139,Z1139⟩,⟨Z2200,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2200,Z2200⟩,Z2859⟩,⟨⟨(R u1 Z414 1),Z4676,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1306 u91 91) u93 93),Z6794,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u109 Z2321 109),(R Z7454 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 (R u92 Z3094 92) 124)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5087 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1781,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2521 113),Z7660,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3390⟩⟩,⟨⟨⟨Z163,Z3710,Z163,Z163⟩,⟨(R u92 Z1020 92),(R (R Z5781 u32 32) u96 96),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u38 Z2051 38),(R Z7180 u16 16),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2756,(R (R Z7852 u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨Z335,(R (R Z4012 u32 32) u96 96),Z335,Z335⟩,⟨(R u87 Z1182 87),(R (R Z6672 u64 64) u128 128),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2224 43),(R Z7341 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2889⟩,⟨⟨Z488,Z4793,Z488,Z488⟩,⟨(R u92 Z1346 92),Z6835,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 (R u38 Z2337 38) 45),Z7476,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z758,(R Z5163 u78 78),Z758,Z758⟩,⟨Z1859,(R (R Z6970 u64 64) u128 128),Z1859,Z1859⟩,⟨(R u113 Z2553 113),Z7682,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z775,(R Z5183 u78 78),Z775,Z775⟩,⟨Z1867,Z6976,Z1867,Z1867⟩,⟨(R u113 Z2558 113),(R Z7699 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z172,Z3719,Z172,Z172⟩,⟨Z1025,Z5797,Z1025,Z1025⟩,⟨Z2057,Z7194,Z2057,Z2057⟩,Z2773⟩,⟨⟨(R u87 Z345 87),(R Z4138 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1187 87),(R (R Z6710 u64 64) u128 128),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2229 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2916⟩,⟨⟨Z501,(R (R Z4861 u32 32) u96 96),Z501,Z501⟩,⟨Z1351,(R Z6851 u30 30),Z1351,Z1351⟩,⟨(R u109 Z2361 109),Z7490,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3189⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5317 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1886,Z7009,Z1886,Z1886⟩,⟨(R Z2649 u60 60),(R Z7777 u30 30),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z192,Z3769,Z192,Z192⟩,⟨(R Z1093 u93 93),Z6072,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2083,Z7266,Z2083,Z2083⟩,(R Z2813 u23 23)⟩,⟨⟨(R Z379 u16 16),Z4264,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1217,Z6745,Z1217,Z1217⟩,⟨(R u107 Z2269 107),(R Z7388 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u107 Z556 107),(R Z4916 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z6885 u16 16),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨Z2476,(R (R Z7545 u64 64) u128 128),Z2476,Z2476⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z928,(R (R Z5468 u32 32) u96 96),Z928,Z928⟩,⟨(R u38 Z1956 38),(R Z7065 u16 16),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u124 Z2671 124),Z7797,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z247,Z3833,Z247,Z247⟩,⟨Z1126,Z6328,Z1126,Z1126⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7301 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2834⟩,⟨⟨Z395,(R (R Z4568 u32 32) u96 96),Z395,Z395⟩,⟨Z1243,(R Z6774 u16 16),Z1243,Z1243⟩,⟨(R u45 Z2309 45),(R Z7425 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z2999⟩,⟨⟨(R u92 Z608 92),(R Z5064 u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6917 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z995,(R (R Z5760 u32 32) u96 96),Z995,Z995⟩,⟨Z2025,(R Z7140 u30 30),Z2025,Z2025⟩,⟨(R u113 Z2719 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z309,Z3880,Z309,Z309⟩,⟨Z1144,(R Z6577 u30 30),Z1144,Z1144⟩,⟨Z2205,(R Z7328 u16 16),Z2205,Z2205⟩,Z2867⟩,⟨⟨(R u65 Z449 65),(R Z4751 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1327,(R Z6809 u30 30),Z1327,Z1327⟩,⟨(R u109 Z2326 109),(R Z7459 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z696 u30 30),(R Z5122 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u107 Z1818 107),Z6940,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),(R (R Z7666 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z812,(R Z5189 u78 78),Z812,Z812⟩,⟨Z1874,(R (R Z6981 u64 64) u128 128),Z1874,Z1874⟩,⟨(R u113 Z2602 113),Z7707,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z178,Z3738,Z178,Z178⟩,⟨(R u92 Z1029 92),Z5843,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u38 Z2061 38),(R (R Z7226 u64 64) u128 128),(R u38 Z2061 38),(R u38 Z2061 38)⟩,Z2782⟩,⟨⟨Z354,(R (R (R Z4151 u32 32) u78 78) u96 96),Z354,Z354⟩,⟨(R u87 Z1191 87),Z6719,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2235 107),(R (R Z7365 u16 16) u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z508 u78 78),(R (R Z4866 u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1371 27),Z6857,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7507,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3204⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,(R (R Z5376 u32 32) u96 96),Z883,Z883⟩,⟨Z1890,Z7018,Z1890,Z1890⟩,⟨(R Z2653 u60 60),(R Z7783 u30 30),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1099,(R (R Z6260 u16 16) u30 30),Z1099,Z1099⟩,⟨Z2093,Z7279,Z2093,Z2093⟩,Z2818⟩,⟨⟨Z383,(R (R Z4332 u32 32) u96 96),Z383,Z383⟩,⟨(R Z1224 u23 23),Z6756,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2273 107),(R Z7393 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2982⟩,⟨⟨(R Z587 u16 16),(R (R Z4956 u32 32) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R Z6892 u30 30),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R Z2484 u128 128),(R Z7569 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z932,(R (R Z5608 u32 32) u96 96),Z932,Z932⟩,⟨(R u38 Z1965 38),Z7075,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨Z2677,Z7803,Z2677,Z2677⟩⟩,⟨⟨(R u38 Z263 38),Z3848,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1132,Z6372,Z1132,Z1132⟩,⟨Z2155,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2155,Z2155⟩,Z2844⟩,⟨⟨Z399,(R (R Z4574 u32 32) u96 96),Z399,Z399⟩,⟨(R u29 (R u27 Z1255 27) 29),Z6781,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u109 Z2313 109),Z7430,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z613,(R Z5069 u78 78),Z613,Z613⟩,⟨(R u38 Z1742 38),(R (R Z6923 u16 16) u30 30),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2514 113),(R Z7653 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3373⟩⟩,⟨⟨⟨Z149,Z3680,Z149,Z149⟩,⟨Z1002,(R (R Z5772 u32 32) u96 96),Z1002,Z1002⟩,⟨Z2043,Z7155,Z2043,Z2043⟩,⟨Z2731,(R (R Z7842 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R Z326 u23 23),Z3884,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1175 87),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u43 Z2213 43),(R (R Z7334 u16 16) u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2876⟩,⟨⟨Z470,(R Z4759 u78 78),Z470,Z470⟩,⟨(R u92 Z1336 92),Z6823,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 Z2330 45),Z7463,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5152 u32 32) u78 78) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1833,(R (R Z6945 u64 64) u128 128),Z1833,Z1833⟩,⟨(R u49 Z2530 49),Z7673,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R Z5237 u32 32) u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1878,(R Z7001 u30 30),Z1878,Z1878⟩,⟨(R u113 Z2612 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z183,Z3758,Z183,Z183⟩,⟨(R u92 Z1033 92),(R Z5993 u30 30),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u38 Z2065 38),(R Z7239 u30 30),(R u38 Z2065 38),(R u38 Z2065 38)⟩,(R Z2786 u102 102)⟩,⟨⟨Z360,(R Z4168 u78 78),Z360,Z360⟩,⟨(R u87 Z1195 87),Z6725,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2240 107),(R Z7375 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2952⟩,⟨⟨Z512,Z4871,Z512,Z512⟩,⟨(R u124 (R u92 Z1454 92) 124),Z6863,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7531 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3548,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z907,(R (R Z5381 u32 32) u96 96),Z907,Z907⟩,⟨(R u109 Z1931 109),(R (R Z7030 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2662 124),(R Z7788 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3821,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1107,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1107,Z1107⟩,⟨(R Z2097 u102 102),(R (R Z7291 u64 64) u128 128),(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R u87 Z2823 87)⟩,⟨⟨Z387,Z4448,Z387,Z387⟩,⟨(R u87 Z1228 87),(R (R Z6763 u64 64) u128 128),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2277 107),Z7399,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u124 Z2986 124)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5015 u32 32) u96 96),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u29 (R u27 Z1584 27) 29),(R (R Z6900 u64 64) u128 128),(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨(R u49 Z2491 49),(R Z7599 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z959 u23 23),(R (R Z5613 u32 32) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1996,Z7088,Z1996,Z1996⟩,⟨(R u49 Z2694 49),(R (R Z7811 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z285,Z3868,Z285,Z285⟩,⟨Z1136,(R Z6458 u30 30),Z1136,Z1136⟩,⟨Z2178,(R Z7314 u16 16),Z2178,Z2178⟩,Z2852⟩,⟨⟨Z403,(R (R Z4586 u32 32) u96 96),Z403,Z403⟩,⟨(R (R Z1302 u91 91) u93 93),Z6788,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u109 Z2317 109),Z7436,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5079 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1778 u102 102),(R Z6927 u16 16),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2518 113),(R Z7657 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3384⟩⟩,⟨⟨⟨Z160,Z3688,Z160,Z160⟩,⟨(R u92 Z1017 92),(R (R Z5777 u32 32) u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2048,(R Z7175 u16 16),Z2048,Z2048⟩,⟨Z2749,(R (R Z7848 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z331,(R Z3980 u78 78),Z331,Z331⟩,⟨(R u87 Z1179 87),(R (R Z6626 u64 64) u128 128),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u43 Z2218 43),(R Z7338 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2885⟩,⟨⟨Z478,(R Z4767 u78 78),Z478,Z478⟩,⟨Z1342,(R Z6830 u30 30),Z1342,Z1342⟩,⟨(R u45 (R u38 Z2334 38) 45),Z7468,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(R Z3153 u93 93)⟩,⟨⟨Z752,(R Z5158 u78 78),Z752,Z752⟩,⟨Z1853,(R (R Z6958 u64 64) u128 128),Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z7678,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3501,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5272 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1882,(R Z7005 u30 30),Z1882,Z1882⟩,⟨(R u113 Z2617 113),(R Z7771 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z188,Z3762,Z188,Z188⟩,⟨Z1042,(R (R Z6026 u64 64) u128 128),Z1042,Z1042⟩,⟨Z2069,(R Z7260 u30 30),Z2069,Z2069⟩,Z2801⟩,⟨⟨Z369,(R Z4188 u78 78),Z369,Z369⟩,⟨(R u87 Z1199 87),Z6734,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2246 43),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u107 Z542 107),Z4894,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1477 29),(R (R Z6877 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2457 u16 16),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,(R (R Z5433 u32 32) u96 96),Z922,Z922⟩,⟨(R u38 Z1949 38),(R Z7053 u16 16),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2666,(R Z7792 u30 30),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z232 65),Z3827,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1121 u30 30),(R Z6313 u30 30),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R Z2101 u102 102),(R Z7295 u16 16),(R Z2101 u102 102),(R Z2101 u102 102)⟩,Z2830⟩,⟨⟨Z391,(R (R Z4562 u32 32) u96 96),Z391,Z391⟩,⟨(R u87 Z1234 87),(R Z6767 u16 16),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u45 Z2301 45),Z7406,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2990⟩,⟨⟨(R u92 Z599 92),(R (R Z5020 u32 32) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u87 Z1618 87),(R Z6908 u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2506 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,(R (R Z5755 u32 32) u96 96),Z989,Z989⟩,⟨Z2018,Z7112,Z2018,Z2018⟩,⟨(R u113 Z2712 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3876,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1140,(R (R Z6492 u64 64) u128 128),Z1140,Z1140⟩,⟨Z2201,(R Z7320 u16 16),Z2201,Z2201⟩,(R Z2861 u64 64)⟩,⟨⟨(R u65 Z434 65),Z4704,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z6795,Z1307,Z1307⟩,⟨(R u109 Z2322 109),(R Z7455 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z5092 u32 32) u78 78) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1782 u102 102),Z6932,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2522,Z7662,Z2522,Z2522⟩,Z3392⟩⟩,⟨⟨⟨Z164,Z3712,Z164,Z164⟩,⟨Z1021,(R (R Z5782 u32 32) u96 96),Z1021,Z1021⟩,⟨(R u38 Z2052 38),(R Z7181 u16 16),(R u38 Z2052 38),(R u38 Z2052 38)⟩,Z2762⟩,⟨⟨(R u87 Z336 87),(R (R Z4082 u32 32) u96 96),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1183 87),(R (R Z6686 u64 64) u128 128),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2225 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2890 u128 128)⟩,⟨⟨Z489,Z4795,Z489,Z489⟩,⟨(R u92 Z1347 92),(R (R Z6838 u64 64) u128 128),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7478 u64 64) u128 128),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z767,(R Z5173 u78 78),Z767,Z767⟩,⟨Z1862,Z6971,Z1862,Z1862⟩,⟨(R u113 Z2554 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z776,(R Z5185 u78 78),Z776,Z776⟩,⟨Z1869,Z6978,Z1869,Z1869⟩,⟨(R u49 Z2576 49),(R Z7700 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z173,Z3722,Z173,Z173⟩,⟨(R u92 Z1026 92),Z5798,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2058,(R (R Z7201 u64 64) u128 128),Z2058,Z2058⟩,Z2775⟩,⟨⟨(R u87 Z346 87),(R Z4140 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1188 87),Z6713,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2230 107),(R (R Z7362 u16 16) u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u113 Z2921 113)⟩,⟨⟨Z505,(R (R Z4862 u32 32) u96 96),Z505,Z505⟩,⟨Z1352,(R Z6854 u30 30),Z1352,Z1352⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z7503 u30 30),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3193⟩⟩,⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5342 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1887,Z7012,Z1887,Z1887⟩,⟨(R Z2650 u60 60),(R Z7778 u30 30),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z193,Z3793,Z193,Z193⟩,⟨Z1095,(R Z6133 u30 30),Z1095,Z1095⟩,⟨Z2084,Z7267,Z2084,Z2084⟩,Z2815⟩,⟨⟨Z380,(R (R Z4274 u32 32) u96 96),Z380,Z380⟩,⟨Z1220,(R (R Z6747 u64 64) u128 128),Z1220,Z1220⟩,⟨(R u107 Z2270 107),(R Z7389 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z559 u91 91),(R (R Z4927 u32 32) u96 96),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1563,Z6886,Z1563,Z1563⟩,⟨Z2479,Z7552,Z2479,Z2479⟩,Z3248⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z929,(R (R Z5469 u32 32) u96 96),Z929,Z929⟩,⟨(R u38 Z1959 38),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u124 Z2672 124),Z7798,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u38 Z256 38),Z3842,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1127,Z6332,Z1127,Z1127⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7302 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2840⟩,⟨⟨Z396,(R (R Z4570 u32 32) u96 96),Z396,Z396⟩,⟨Z1246,(R Z6775 u16 16),Z1246,Z1246⟩,⟨(R u45 Z2310 45),Z7426,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u43 Z3011 43)⟩,⟨⟨Z609,(R Z5066 u78 78),Z609,Z609⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6918 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7634 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z996,(R (R Z5768 u32 32) u96 96),Z996,Z996⟩,⟨Z2029,(R Z7141 u30 30),Z2029,Z2029⟩,⟨(R u113 Z2720 113),Z7837,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3881,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1145,(R Z6585 u30 30),Z1145,Z1145⟩,⟨Z2206,(R Z7330 u16 16),Z2206,Z2206⟩,Z2869⟩,⟨⟨Z455,(R Z4752 u78 78),Z455,Z455⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z6820 u30 30),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u109 Z2327 109),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z5148 u32 32) u78 78) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1819 107),Z6941,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),Z7667,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z821,(R Z5192 u78 78),Z821,Z821⟩,⟨Z1875,(R Z6983 u30 30),Z1875,Z1875⟩,⟨(R u113 Z2603 113),Z7710,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z179,Z3739,Z179,Z179⟩,⟨(R u92 Z1030 92),(R Z5966 u16 16),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u38 Z2062 38),(R Z7229 u30 30),(R u38 Z2062 38),(R u38 Z2062 38)⟩,(R Z2783 u102 102)⟩,⟨⟨Z356,(R (R (R Z4152 u32 32) u78 78) u96 96),Z356,Z356⟩,⟨(R u87 Z1192 87),(R Z6722 u30 30),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2237 107),(R (R Z7366 u16 16) u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u113 Z2937 113)⟩,⟨⟨Z509,(R (R Z4867 u32 32) u96 96),Z509,Z509⟩,⟨(R (R u27 Z1383 27) u28 28),Z6858,(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7508,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z894,(R (R Z5377 u32 32) u96 96),Z894,Z894⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R Z7021 u64 64) u128 128),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R Z2654 u60 60),(R Z7784 u30 30),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3800,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1101,(R Z6270 u16 16),Z1101,Z1101⟩,⟨Z2094,(R (R Z7282 u64 64) u128 128),Z2094,Z2094⟩,(R u87 Z2820 87)⟩,⟨⟨Z384,(R (R Z4430 u32 32) u96 96),Z384,Z384⟩,⟨(R (R Z1225 u23 23) u32 32),Z6757,(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u124 Z2983 124)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4981 u32 32) u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1570 u78 78) u93 93),Z6893,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R Z2485 u128 128),(R (R Z7587 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z933,(R (R Z5610 u32 32) u96 96),Z933,Z933⟩,⟨(R u38 Z1966 38),Z7076,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨Z2681,Z7806,Z2681,Z2681⟩⟩,⟨⟨(R u38 Z267 38),Z3854,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1133,(R (R Z6398 u64 64) u128 128),Z1133,Z1133⟩,⟨Z2175,(R Z7307 u16 16),Z2175,Z2175⟩,Z2846⟩,⟨⟨Z400,(R (R Z4576 u32 32) u96 96),Z400,Z400⟩,⟨(R u29 (R u27 Z1267 27) 29),(R Z6784 u30 30),(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u109 Z2314 109),Z7431,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z618,(R Z5071 u78 78),Z618,Z618⟩,⟨Z1755,(R Z6924 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R Z7654 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3375⟩⟩,⟨⟨⟨Z152,Z3682,Z152,Z152⟩,⟨Z1005,(R (R Z5773 u32 32) u96 96),Z1005,Z1005⟩,⟨Z2044,(R (R Z7162 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2734,Z7843,Z2734,Z2734⟩⟩,⟨⟨Z328,Z3885,Z328,Z328⟩,⟨(R u87 Z1176 87),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u43 Z2214 43),(R Z7335 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2878⟩,⟨⟨Z471,(R Z4761 u78 78),Z471,Z471⟩,⟨(R u92 Z1337 92),Z6824,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7464,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5153 u32 32) u78 78) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1837,(R Z6950 u30 30),Z1837,Z1837⟩,⟨(R u49 Z2531 49),Z7674,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R Z5268 u32 32) u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1879,(R Z7002 u30 30),Z1879,Z1879⟩,⟨(R u113 Z2613 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z185,Z3759,Z185,Z185⟩,⟨Z1034,Z6000,Z1034,Z1034⟩,⟨Z2066,Z7240,Z2066,Z2066⟩,Z2787⟩,⟨⟨Z363,(R Z4172 u78 78),Z363,Z363⟩,⟨(R u87 Z1196 87),(R (R Z6730 u64 64) u128 128),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2241 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2956⟩,⟨⟨(R u43 Z519 43),Z4872,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z6868 u64 64) u128 128),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7532 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,Z5384,Z908,Z908⟩,⟨(R Z1939 u102 102),Z7031,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u124 Z2663 124),(R Z7789 u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1108,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1108,Z1108⟩,⟨(R Z2098 u102 102),(R (R Z7292 u64 64) u128 128),(R Z2098 u102 102),(R Z2098 u102 102)⟩,Z2827⟩,⟨⟨Z388,Z4456,Z388,Z388⟩,⟨(R u87 Z1230 87),(R Z6764 u16 16),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7402 u30 30),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u92 Z594 92),(R (R Z5016 u32 32) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u29 (R u27 Z1585 27) 29),(R Z6901 u16 16),(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R u49 Z2495 49),(R Z7600 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z968 87),(R (R Z5615 u32 32) u96 96),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1999,(R Z7098 u30 30),Z1999,Z1999⟩,⟨(R u49 Z2699 49),(R (R Z7817 u64 64) u128 128),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3873,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1137,(R Z6460 u30 30),Z1137,Z1137⟩,⟨Z2195,(R Z7315 u16 16),Z2195,Z2195⟩,Z2853⟩,⟨⟨Z404,(R (R Z4588 u32 32) u96 96),Z404,Z404⟩,⟨(R Z1304 u91 91),Z6790,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2319 109),(R (R Z7443 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R u109 Z657 109),(R Z5081 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1779 u102 102),(R Z6928 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2519 113),(R Z7658 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3385⟩⟩,⟨⟨⟨Z161,Z3707,Z161,Z161⟩,⟨Z1018,(R (R Z5778 u32 32) u96 96),Z1018,Z1018⟩,⟨Z2049,(R Z7176 u16 16),Z2049,Z2049⟩,⟨(R u38 Z2750 38),(R (R Z7850 u64 64) u128 128),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨(R u87 Z332 87),Z4000,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1180 87),(R (R Z6628 u64 64) u128 128),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2222 43),(R Z7339 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2887 u128 128)⟩,⟨⟨Z483,(R (R Z4774 u32 32) u96 96),Z483,Z483⟩,⟨(R u92 Z1344 92),Z6831,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2335 45),Z7471,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3158⟩,⟨⟨Z753,(R Z5159 u78 78),Z753,Z753⟩,⟨Z1856,(R Z6962 u30 30),Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z7679,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3505,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5273 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1883,(R Z7006 u30 30),Z1883,Z1883⟩,⟨Z2626,(R Z7772 u30 30),Z2626,Z2626⟩⟩,⟨⟨Z189,Z3763,Z189,Z189⟩,⟨(R Z1065 u23 23),(R Z6037 u16 16),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2080,(R Z7261 u30 30),Z2080,Z2080⟩,Z2804⟩,⟨⟨Z372,(R (R Z4214 u32 32) u96 96),Z372,Z372⟩,⟨Z1201,Z6736,Z1201,Z1201⟩,⟨(R u43 Z2247 43),(R Z7383 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2971⟩,⟨⟨(R u107 Z545 107),(R Z4905 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1480 29),Z6879,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7539,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z925,(R (R Z5464 u32 32) u96 96),Z925,Z925⟩,⟨(R u38 Z1950 38),(R Z7054 u16 16),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u124 Z2668 124),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1122,(R Z6314 u30 30),Z1122,Z1122⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7298 u16 16) u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u87 Z2831 87)⟩,⟨⟨Z392,(R (R Z4564 u32 32) u96 96),Z392,Z392⟩,⟨(R u87 Z1237 87),(R (R Z6770 u16 16) u30 30),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u45 Z2306 45),(R (R Z7410 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2991⟩,⟨⟨(R u92 Z603 92),Z5023,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R (R (R Z1621 u91 91) u93 93) u96 96),Z6909,(R (R (R Z1621 u91 91) u93 93) u96 96),(R (R (R Z1621 u91 91) u93 93) u96 96)⟩,⟨(R u113 Z2507 113),Z7608,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z990,(R (R Z5756 u32 32) u96 96),Z990,Z990⟩,⟨Z2020,(R (R Z7117 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u113 Z2713 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3877,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1141,(R Z6497 u30 30),Z1141,Z1141⟩,⟨Z2202,(R (R Z7323 u16 16) u30 30),Z2202,Z2202⟩,Z2863⟩,⟨⟨(R u65 Z437 65),(R Z4733 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1315,(R Z6797 u30 30),Z1315,Z1315⟩,⟨(R u109 Z2323 109),(R Z7456 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R Z693 u16 16),(R Z5095 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1784,(R Z6937 u30 30),Z1784,Z1784⟩,⟨(R u49 Z2523 49),Z7663,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3393⟩⟩,⟨⟨⟨Z165,Z3713,Z165,Z165⟩,⟨Z1022,(R (R Z5784 u32 32) u96 96),Z1022,Z1022⟩,⟨(R u38 Z2053 38),(R Z7184 u16 16),(R u38 Z2053 38),(R u38 Z2053 38)⟩,Z2764⟩,⟨⟨(R u87 Z340 87),(R (R Z4084 u32 32) u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1184 87),(R (R Z6688 u64 64) u128 128),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u107 Z2226 107),(R (R Z7344 u16 16) u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2891 u128 128)⟩,⟨⟨Z495,(R (R Z4803 u32 32) u96 96),Z495,Z495⟩,⟨(R u92 Z1348 92),(R Z6848 u30 30),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2339 45),(R (R Z7482 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z772,(R Z5174 u78 78),Z772,Z772⟩,⟨Z1863,(R Z6973 u30 30),Z1863,Z1863⟩,⟨(R u113 Z2555 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35121 ok35121)
