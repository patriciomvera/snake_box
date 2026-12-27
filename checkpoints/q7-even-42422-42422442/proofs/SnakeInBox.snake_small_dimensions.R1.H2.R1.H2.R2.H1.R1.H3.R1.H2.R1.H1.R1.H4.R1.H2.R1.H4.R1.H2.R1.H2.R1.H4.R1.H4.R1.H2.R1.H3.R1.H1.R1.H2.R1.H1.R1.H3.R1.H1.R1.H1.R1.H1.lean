import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s37641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389615723) (lf 7674674271766769500168) (lf 57349)) (node (lf 1035927981128999074) (lf 107213927677976) (lf 1153029269094957112) (lf 1035927981128999074)) (node (lf 35738356228145) (lf 7822176175558769311768) (lf 35738356228145) (lf 35738356228145)) (node (lf 1007691) (lf 109963645616186) (lf 1007691) (lf 1007691))) (node (node (lf 110511187370119) (lf 3252619) (lf 1098992666072973324) (lf 110511187370119)) (node (lf 1053944578863022218) (lf 16912449571) (lf 1071984262045859944) (lf 1053944578863022218)) (node (lf 57729259987013) (lf 8855392002071987912728) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 8855355989767643299894) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013707411) (lf 3195187) (lf 1153012775078117412) (lf 12013707411)) (node (lf 1089973376620322978) (lf 1134990678645768216) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 100949364644900102929465414) (lf 9298113863140357341214) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742795) (lf 9298086864632337252424) (lf 7315742795) (lf 7315742795))) (node (node (lf 12550660251) (lf 3342691) (lf 9002893906963499352106) (lf 12550660251)) (node (lf 105016045559987) (lf 918834389206007862) (lf 105016045559987) (lf 105016045559987)) (node (lf 1990867) (lf 12214255662) (lf 1990867) (lf 1990867)) (node (lf 141303419363505) (lf 122608163848252) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1597575) (lf 14020088513050675216444) (lf 7674728314962298044424) (lf 1597575)) (node (lf 26940786647049) (lf 107213927727134) (lf 855787290541670460) (lf 26940786647049)) (node (lf 106115557171377) (lf 1008889885857529880) (lf 106115557171377) (lf 106115557171377)) (node (lf 8389402717) (lf 138551351017536) (lf 8389402717) (lf 8389402717))) (node (node (lf 2885804043) (lf 3293453) (lf 6789194530728616263694) (lf 2885804043)) (node (lf 26941189316623) (lf 105561169854499) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614601) (lf 8855193846986918133790) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 9298077849736501100602) (lf 7449944167) (lf 7449944167))) (node (node (lf 14295408773) (lf 3350935) (lf 7674728330355460833316) (lf 14295408773)) (node (lf 105015777091751) (lf 1144001176435408926) (lf 105015777091751) (lf 105015777091751)) (node (lf 8781650092566125265038) (lf 105564391079976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314408036) (lf 9371954909019137376334) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12819095695) (lf 3342703) (lf 9002839867066505691184) (lf 12819095695)) (node (lf 68723839311931) (lf 954868683783176256) (lf 68723839311931) (lf 68723839311931)) (node (lf 729159) (lf 1135007169977434158) (lf 729159) (lf 729159)) (node (lf 16846332147) (lf 140753863868499) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 4630814725) (lf 141304358985919) (lf 855761998686830604) (lf 4630814725)) (node (lf 128105521160359) (lf 1144021518340046878) (lf 1153055657642852412) (lf 128105521160359)) (node (lf 46734412161093) (lf 7527091320773662916632) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 123159127523406) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 25840603750407) (lf 3293467) (lf 1153029266276384782) (lf 25840603750407)) (node (lf 1450033) (lf 112163273244748) (lf 1450033) (lf 1450033)) (node (lf 7181295691) (lf 109961766567966) (lf 7181295691) (lf 7181295691)) (node (lf 9076870068535266164902) (lf 7600959383852160712768) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12282224791) (lf 3457353) (lf 792724801130463270) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 109962706681928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12396716473473078755400) (lf 9371873823335123632168) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735787) (lf 140751649439752) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1008911880251703440) (lf 3539321) (lf 8560226095687728234544) (lf 1008911880251703440)) (node (lf 35738356244511) (lf 1008918476381487180) (lf 35738356244511) (lf 35738356244511)) (node (lf 2023635) (lf 1080969471201902638) (lf 2023635) (lf 2023635)) (node (lf 139104664576213) (lf 6936714436824497684488) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13355786375) (lf 141304358904001) (lf 1071953475719790604) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 13087719478) (lf 1153035866970128452) (lf 8560118009301034123400)) (node (lf 7822338331541218279556) (lf 9298023787849274884120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 139654083887216) (lf 1925349) (lf 1925349))) (node (node (lf 11879456911) (lf 3309863) (lf 1153022669609173012) (lf 11879456911)) (node (lf 864788446778294416) (lf 138551552344184) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 59928820162573) (lf 837756400163045406) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404873) (lf 8855392024062220468288) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 101715094446217) (lf 3359067) (lf 8560226090190170095654) (lf 101715094446217)) (node (lf 864792845495894168) (lf 9664659502) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 132505178579089) (lf 17047060606) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946225) (lf 950363986388828202) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 774711505958748292) (lf 107212988088350) (lf 9002947954557074407474) (lf 774711505958748292)) (node (lf 69823216607263) (lf 1135039057157390448) (lf 69823216607263) (lf 69823216607263)) (node (lf 8120901705) (lf 1135030259721961518) (lf 8120901705) (lf 8120901705)) (node (lf 17114783987) (lf 9002776794681489833992) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 155655) (lf 16980599027) (lf 9002839845076273135624) (lf 155655)) (node (lf 1384489) (lf 13087473688) (lf 9002947957855609290808) (lf 1384489)) (node (lf 1441187619047702584) (lf 94568200912920) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827019) (lf 123157785346106) (lf 1827019) (lf 1827019))) (node (node (lf 110512261177481) (lf 3350935) (lf 17180753932) (lf 110512261177481)) (node (lf 103915728511141) (lf 17046986878) (lf 1153055660595642472) (lf 103915728511141)) (node (lf 57729796874309) (lf 1008889887468552216) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 7379562422871689527354) (lf 7315693605) (lf 7315693605))) (node (node (lf 1220629) (lf 3359031) (lf 8560081973902582349860) (lf 1220629)) (node (lf 1499191) (lf 86871082647582) (lf 1499191) (lf 1499191)) (node (lf 100949364644899552838074382) (lf 1134993975838441502) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846282987) (lf 1080973869785677896) (lf 16846282987) (lf 16846282987))) (node (node (lf 1548443) (lf 3260777) (lf 1098971775352274986) (lf 1548443)) (node (lf 105015911276715) (lf 1135007171320184886) (lf 105015911276715) (lf 105015911276715)) (node (lf 102762974726248130400632900) (lf 13690830894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132506789224625) (lf 140752455172156) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1597587) (lf 141304224719037) (lf 936823496532164616) (lf 1597587)) (node (lf 57727112224777) (lf 10603749406) (lf 1153029269363392572) (lf 57727112224777)) (node (lf 12953526449) (lf 100065759117336) (lf 12953526449) (lf 12953526449)) (node (lf 794719) (lf 131954818023496) (lf 794719) (lf 794719))) (node (node (lf 13624270987) (lf 3293455) (lf 9002803819577788989454) (lf 13624270987)) (node (lf 61026184060943) (lf 918844280247222307) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502109321) (lf 11544018974) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927719) (lf 9371873833230728282170) (lf 7449927719) (lf 7449927719))) (node (node (lf 1677910023) (lf 3473729) (lf 1153035864822644772) (lf 1677910023)) (node (lf 135802102669479) (lf 864783497096069160) (lf 135802102669479) (lf 135802102669479)) (node (lf 53331750412365) (lf 123156577386536) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 9372081013107238862932) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 3178869) (lf 846773494217146416) (lf 1302673)) (node (lf 106115557187757) (lf 1135012668878323776) (lf 106115557187757) (lf 106115557187757)) (node (lf 679959) (lf 927843783054671918) (lf 679959) (lf 679959)) (node (lf 16846315699) (lf 936823494652559368) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11074183301) (lf 140204578889919) (lf 1098959680723648524) (lf 11074183301)) (node (lf 128104984289445) (lf 1597486) (lf 936853183346114622) (lf 128104984289445)) (node (lf 97926681115941660810297348) (lf 7600896311467144855576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821457) (lf 139651802185806) (lf 17248821457) (lf 17248821457))) (node (node (lf 9961593105863866925062) (lf 3473695) (lf 1153035863346249742) (lf 9961593105863866925062)) (node (lf 62126769446953) (lf 1008922877850550356) (lf 62126769446953) (lf 62126769446953)) (node (lf 15772262603) (lf 123155906297886) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642341) (lf 900825486644019264) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 31337759285257) (lf 3457359) (lf 7010591501604692099110) (lf 31337759285257)) (node (lf 66524816023607) (lf 11543904376) (lf 66524816023607) (lf 66524816023607)) (node (lf 114912858316945) (lf 9372026945722454507560) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735759) (lf 14160855052) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 417827) (lf 3391869) (lf 1044931877821808688) (lf 417827)) (node (lf 69823350956087) (lf 1144026465202847820) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826967) (lf 1144024264971190318) (lf 1826967) (lf 1826967)) (node (lf 138554908754132) (lf 738665112927502344) (lf 138554908754132) (lf 138554908754132)))) (node (node (node (lf 11208417415) (lf 141303419248833) (lf 1044936275599491084) (lf 11208417415)) (node (lf 58827831861259) (lf 12886237248) (lf 140750642577476) (lf 58827831861259)) (node (lf 1630279) (lf 8855337958876459368472) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 7084387493895012302902) (lf 1925351) (lf 1925351))) (node (node (lf 14026940553) (lf 3244331) (lf 1153035863748902932) (lf 14026940553)) (node (lf 1080969475564830864) (lf 756688309945958424) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 100344827939109294114947140) (lf 7527136360068471586846) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388457) (lf 1008911877701107776) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7969822186296669536392) (lf 3375457) (lf 1153049059096592422) (lf 7969822186296669536392)) (node (lf 864792845495894168) (lf 12483428410) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8855446076609906966728) (lf 927851485944463432) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129722695761) (lf 116009886122026) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1026915284114751620) (lf 1335440) (lf 7010609525898806263864) (lf 1026915284114751620)) (node (lf 105015911309471) (lf 1144052853481914492) (lf 105015911309471) (lf 105015911309471)) (node (lf 14564368585) (lf 102266795671606) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 6936768480020026228744) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1106053) (lf 17114816747) (lf 8560136001704948105224) (lf 1106053)) (node (lf 57727112241189) (lf 1080953530968047640) (lf 9003056044246666379320) (lf 57727112241189)) (node (lf 12953575613) (lf 954857689203769368) (lf 12953575613) (lf 12953575613)) (node (lf 2056403) (lf 139650460008506) (lf 2056403) (lf 2056403))) (node (node (lf 7379454313395251101828) (lf 3211529) (lf 6125057700878335901710) (lf 7379454313395251101828)) (node (lf 103365905588394) (lf 1135014320695902262) (lf 1153055660998295662) (lf 103365905588394)) (node (lf 57729796874249) (lf 9372080980121890029592) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 8855301948771138011194) (lf 16443580645) (lf 16443580645))) (node (node (lf 10182981044251920580612) (lf 3211577) (lf 9002839860469435924516) (lf 10182981044251920580612)) (node (lf 34638307680295) (lf 864777999537930270) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858267791) (lf 864783491727212584) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772246187) (lf 8855365009061525962828) (lf 15772246187) (lf 15772246187))) (node (node (lf 34636696870927) (lf 3178861) (lf 8560090987698906873904) (lf 34636696870927)) (node (lf 102816351084699) (lf 1008908580776837178) (lf 102816351084699) (lf 102816351084699)) (node (lf 134704738771141) (lf 16107044910) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367650955440) (lf 116011630952516) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1409359877) (lf 139105000128700) (lf 1044909887589253128) (lf 1409359877)) (node (lf 57728185999369) (lf 837759151492251678) (lf 1153035866433257532) (lf 57728185999369)) (node (lf 9445602264933595545776) (lf 112160387203096) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843423) (lf 113263388508236) (lf 1843423) (lf 1843423))) (node (node (lf 147335430619140) (lf 3277077) (lf 8781478919489890746382) (lf 147335430619140)) (node (lf 34637770743823) (lf 1080973874818842696) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443769540) (lf 819741997224280094) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 1008908579166224442) (lf 16577798375) (lf 16577798375))) (node (node (lf 3691241495) (lf 3178821) (lf 140748495093796) (lf 3691241495)) (node (lf 135801968418983) (lf 954855489643642920) (lf 135801968418983) (lf 135801968418983)) (node (lf 62128917192783) (lf 139649252048936) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 1135039055815180400) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1253521) (lf 3309941) (lf 8560145030894435418160) (lf 1253521)) (node (lf 16980091067) (lf 954873081829687368) (lf 16980091067) (lf 16980091067)) (node (lf 974871) (lf 102262634922030) (lf 974871) (lf 974871)) (node (lf 66528306159701) (lf 6789041405042750504968) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 1105927) (lf 9445881521099733975230) (lf 792724797103849484) (lf 1105927)) (node (lf 101716705222793) (lf 116561319460910) (lf 1044939574403203134) (lf 101716705222793)) (node (lf 112713432342661) (lf 9297996766251510611992) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 138552693194836) (lf 876647) (lf 876647))) (node (node (lf 711647915559436422) (lf 3195173) (lf 1153052356020912142) (lf 711647915559436422)) (node (lf 1369155863667154984) (lf 1144030866671910996) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 15772246155) (lf 139648580960286) (lf 15772246155) (lf 15772246155)) (node (lf 62129453998121) (lf 8265060184905422045248) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10330573028832560988168) (lf 3293521) (lf 828753598149492774) (lf 10330573028832560988168)) (node (lf 66524816023577) (lf 100065222246446) (lf 66524816023577) (lf 66524816023577)) (node (lf 132506252353743) (lf 12483657786) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262788374758) (lf 140752454844436) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1466531) (lf 3359103) (lf 140749300400176) (lf 1466531)) (node (lf 34638576148527) (lf 113259362320462) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076798002143725928598) (lf 1135019264605519918) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023543) (lf 6789149491433807593480) (lf 2023543) (lf 2023543)))) (node (node (node (lf 40134926082057) (lf 9482770506746634698944) (lf 936852081955274764) (lf 40134926082057)) (node (lf 10994736881380117200906) (lf 13826023502) (lf 1044949470007853136) (lf 10994736881380117200906)) (node (lf 13893181639) (lf 918817894920978456) (lf 13893181639) (lf 13893181639)) (node (lf 1925315) (lf 7527136373262611120182) (lf 1925315) (lf 1925315))) (node (node (lf 1204243) (lf 3506479) (lf 1153055654958497812) (lf 1204243)) (node (lf 11289920815357227327522) (lf 837753103238774808) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114362968260804) (lf 9298023791147809767454) (lf 114362968260804) (lf 114362968260804)) (node (lf 1080992019110461608) (lf 9372081002112122585152) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3959676955) (lf 3490145) (lf 1153052357631524902) (lf 3959676955)) (node (lf 34638710399019) (lf 13825605710) (lf 34638710399019) (lf 34638710399019)) (node (lf 8855446076609906933904) (lf 954875282731991116) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510992464) (lf 950373882396278832) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88859811120685952419553314) (lf 109964250185800) (lf 7231979461982978293816) (lf 88859811120685952419553314)) (node (lf 864796144299327646) (lf 7379409281792660979736) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14564270233) (lf 113261912113206) (lf 14564270233) (lf 14564270233)) (node (lf 13872496543863466164312) (lf 8560081958509419560968) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1597573) (lf 9372081034555501134010) (lf 7674701293364533772296) (lf 1597573)) (node (lf 31338833174537) (lf 1135014318682636312) (lf 1153052358839484472) (lf 31338833174537)) (node (lf 141300197744825) (lf 10200924184) (lf 141300197744825) (lf 141300197744825)) (node (lf 2056347) (lf 116561118134336) (lf 2056347) (lf 2056347))) (node (node (lf 1138699) (lf 3178765) (lf 8781388847497343172622) (lf 1138699)) (node (lf 34637904994347) (lf 954868685058244672) (lf 34637904994347) (lf 34637904994347)) (node (lf 99135754527527676485877768) (lf 7084306415907579953182) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 7600959380553625829434) (lf 16443547813) (lf 16443547813))) (node (node (lf 14295408787) (lf 3178813) (lf 846766897147379748) (lf 14295408787)) (node (lf 93696104703966975552176150) (lf 1008893187614048286) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 131405532684431) (lf 1080956277062221864) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930661) (lf 8855392031758801862734) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10551960982613777367054) (lf 3342701) (lf 7674674293757002055728) (lf 10551960982613777367054)) (node (lf 9224227824150619963546) (lf 1144016569598197818) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1098997070630109380) (lf 864791188308672558) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1990771) (lf 140752455336016) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2483134469) (lf 14093884496544902398014) (lf 140746616045576) (lf 2483134469)) (node (lf 128104447402149) (lf 1008913529518686238) (lf 1071960072790048828) (lf 128104447402149)) (node (lf 1614019) (lf 131951596797976) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 13691191372) (lf 1843297) (lf 1843297))) (node (node (lf 1207006482449645572) (lf 3424537) (lf 7674701296663068655630) (lf 1207006482449645572)) (node (lf 61027123585063) (lf 954875282128011340) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443769480) (lf 1144001175226794014) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 1135009369001230394) (lf 16040911047) (lf 16040911047))) (node (node (lf 12282175639) (lf 3293509) (lf 6789194543922755797030) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 1134999474738790440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 62128917192777) (lf 8265060171711282511912) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438094895) (lf 936823494854443016) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1843345) (lf 3424633) (lf 8560172052492199690288) (lf 1843345)) (node (lf 1135012671898730668) (lf 1135017066924834888) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1777863) (lf 918839882200645678) (lf 1777863) (lf 1777863)) (node (lf 66528306045013) (lf 1153002877594271752) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 2617368583) (lf 141304359002353) (lf 1098971775351734284) (lf 2617368583)) (node (lf 6789194545579406164104) (lf 139651063988270) (lf 1153055657777070142) (lf 6789194545579406164104)) (node (lf 117111747289221) (lf 7600923333064909127704) (lf 117111747289221) (lf 117111747289221)) (node (lf 942147) (lf 138553498501216) (lf 942147) (lf 942147))) (node (node (lf 927828394254614662) (lf 3326245) (lf 8560081965106489327636) (lf 927828394254614662)) (node (lf 132503030833297) (lf 1144037463741677664) (lf 132503030833297) (lf 132503030833297)) (node (lf 42336231399437) (lf 7527109338470707314718) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807456308923179341512744) (lf 7822347334334842257472) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 101715094462601) (lf 3539285) (lf 846767996659007526) (lf 101715094462601)) (node (lf 106115288719529) (lf 112159850332206) (lf 106115288719529) (lf 106115288719529)) (node (lf 132505178579145) (lf 15033794656) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144045712696983758) (lf 950356289807319082) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10773348921001831055364) (lf 3473791) (lf 8781478939281100046386) (lf 10773348921001831055364)) (node (lf 69823216705583) (lf 1080987065535823968) (lf 69823216705583) (lf 69823216705583)) (node (lf 5973385241) (lf 1135023662652096558) (lf 5973385241) (lf 5973385241)) (node (lf 8121147447) (lf 8781397851398063046664) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 9740205152083657170950) (lf 3187075) (lf 936856480001851404) (lf 9740205152083657170950)) (node (lf 837764100167843978) (lf 15033983072) (lf 1098992666073202768) (lf 837764100167843978)) (node (lf 13893165191) (lf 8855364980474223640600) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 7822320307239519846454) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1812127763) (lf 3244337) (lf 7674593222366639472676) (lf 1812127763)) (node (lf 133603213631667) (lf 927825095786348568) (lf 133603213631667) (lf 133603213631667)) (node (lf 13960323268) (lf 8855337962174994251806) (lf 13960323268) (lf 13960323268)) (node (lf 1080992018976014504) (lf 8855355999663247949896) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1269899) (lf 3195235) (lf 1153022671085568042) (lf 1269899)) (node (lf 67624059232307) (lf 1179768) (lf 67624059232307) (lf 67624059232307)) (node (lf 942163) (lf 1144030865128407124) (lf 942163) (lf 942163)) (node (lf 141303419363561) (lf 950373882933149752) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 127005875314855) (lf 13087408248) (lf 8781505964177399201848) (lf 127005875314855)) (node (lf 1144019871287656606) (lf 9371657641756916432920) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1007709) (lf 12214796342) (lf 1007709) (lf 1007709)) (node (lf 13872496542763149099064) (lf 7674647250169005228040) (lf 13872496542763149099064) (lf 13872496542763149099064)))))) (node (node (node (node (node (lf 90117) (lf 8389615675) (lf 8560117987306438590472) (lf 90117)) (node (lf 1035920284480454790) (lf 10200834072) (lf 8560226100085774745656) (lf 1035920284480454790)) (node (lf 35738222010417) (lf 8264898033328603856920) (lf 35738222010417) (lf 35738222010417)) (node (lf 614427) (lf 112162668904506) (lf 614427) (lf 614427))) (node (node (lf 110512261111943) (lf 3285391) (lf 140751447654412) (lf 110512261111943)) (node (lf 97318390292645) (lf 16912449603) (lf 1099005860212736104) (lf 97318390292645)) (node (lf 40136939708425) (lf 9298113859841822457880) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 9298086854736732602422) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403111059) (lf 3227955) (lf 6567833613938326896676) (lf 10403111059)) (node (lf 1089971177395601554) (lf 1143997877900525592) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 100948774286038799349235726) (lf 8855446048566051340318) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742763) (lf 8265096218100487585864) (lf 7315742763) (lf 7315742763))) (node (node (lf 12550627475) (lf 3178857) (lf 8781587021274110623786) (lf 12550627475)) (node (lf 105016045559979) (lf 927841588460765238) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728659) (lf 12482723886) (lf 1728659) (lf 1728659)) (node (lf 132507191877809) (lf 140750105501756) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1204363) (lf 14020088513050138345532) (lf 9002893888271801679880) (lf 1204363)) (node (lf 57727649128485) (lf 107212987285534) (lf 1153025970828460092) (lf 57727649128485)) (node (lf 141300197728441) (lf 1080947480969199640) (lf 141300197728441) (lf 141300197728441)) (node (lf 6241820749) (lf 139650862661696) (lf 6241820749) (lf 6241820749))) (node (node (lf 5033517067) (lf 3326221) (lf 6936768483318561112078) (lf 5033517067)) (node (lf 61026184060967) (lf 105561169879104) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035269) (lf 9297915704756752678942) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986815079) (lf 9371864826031473524794) (lf 7986815079) (lf 7986815079))) (node (node (lf 954846693886673028) (lf 3375425) (lf 1153029267752779812) (lf 954846693886673028)) (node (lf 105015777091735) (lf 92368640786472) (lf 105015777091735) (lf 105015777091735)) (node (lf 8781650092016033906830) (lf 109962437656616) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429734148749317144652) (lf 9372081009808703979598) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 105014032031887) (lf 3457393) (lf 1153022671488221232) (lf 105014032031887)) (node (lf 173727132655674) (lf 1008911879311720512) (lf 173727132655674) (lf 173727132655674)) (node (lf 974937) (lf 864793387331960878) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 140753864646772) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10000343173) (lf 141304358953199) (lf 140747017928716) (lf 10000343173)) (node (lf 128104447402121) (lf 1409187) (lf 7674728344649111994430) (lf 128104447402121)) (node (lf 55531042086981) (lf 7822239225953552613400) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315920) (lf 131955220676686) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 43433863667727) (lf 3359007) (lf 8560226076996030562318) (lf 43433863667727)) (node (lf 35737416622121) (lf 1144026468625399884) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302214667) (lf 112160789856286) (lf 5302214667) (lf 5302214667)) (node (lf 1908841) (lf 7822320312737077985344) (lf 1908841) (lf 1908841))) (node (node (lf 12282159239) (lf 3391821) (lf 8781442903887011250214) (lf 12282159239)) (node (lf 1515577) (lf 112161729937484) (lf 1515577) (lf 1515577)) (node (lf 114912858317001) (lf 954855488033030184) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090831) (lf 116009885581324) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 303139) (lf 3187075) (lf 936845486764720176) (lf 303139)) (node (lf 69823350956091) (lf 1080976070419546188) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728663) (lf 105561169854510) (lf 1728663) (lf 1728663)) (node (lf 139104664461525) (lf 7010501413119470108680) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10134610055) (lf 141304224686305) (lf 140749299908620) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 12483584058) (lf 1044942872938086468) (lf 8560118009301034107016)) (node (lf 8412634141899923931268) (lf 9371810764144247308312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 16912449656) (lf 1990885) (lf 1990885))) (node (node (lf 14026940559) (lf 3326247) (lf 846758101054357524) (lf 14026940559)) (node (lf 1080969475564863656) (lf 139651063988344) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 51132458639373) (lf 9297996769550045495326) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404841) (lf 9298113881832055013440) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12416393353) (lf 3391835) (lf 8781587019075087368230) (lf 12416393353)) (node (lf 105565532897448) (lf 138548129792046) (lf 105565532897448) (lf 105565532897448)) (node (lf 132506252353737) (lf 900819992575541302) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 950367284923760682) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1026915284316102818) (lf 13087637648) (lf 1153035865762168882) (lf 1026915284316102818)) (node (lf 106115691405495) (lf 1144046256412147824) (lf 106115691405495) (lf 106115691405495)) (node (lf 5973286937) (lf 1144037459110920238) (lf 5973286937) (lf 5973286937)) (node (lf 16577880247) (lf 1153014972222357512) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 548871) (lf 16980599019) (lf 1153022668803866632) (lf 548871)) (node (lf 26940786663461) (lf 878301993096364056) (lf 1153035866164822072) (lf 26940786663461)) (node (lf 1441187619047702576) (lf 11543969816) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2056415) (lf 131953878499386) (lf 2056415) (lf 2056415))) (node (node (lf 110512261243017) (lf 3514795) (lf 1099009158747635724) (lf 110512261243017)) (node (lf 846773498580123812) (lf 17047249022) (lf 1099009158747635820) (lf 846773498580123812)) (node (lf 44535120437257) (lf 9298167903037351002136) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 7527136375461634375738) (lf 7852564549) (lf 7852564549))) (node (node (lf 46730922074131) (lf 3424567) (lf 6936804524210208047140) (lf 46730922074131)) (node (lf 34638441930803) (lf 10604380190) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858300615) (lf 1144001175227400222) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943819) (lf 9372026963314640552008) (lf 16040943819) (lf 16040943819))) (node (node (lf 1548437) (lf 3309929) (lf 140748897746986) (lf 1548437)) (node (lf 138001528610995) (lf 864793392700719162) (lf 138001528610995) (lf 138001528610995)) (node (lf 102762089264516544363790356) (lf 13825065006) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419117745) (lf 950373883335802942) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 7158066364012550996100) (lf 140754468946164) (lf 8781587002582412951560) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 13087522846) (lf 8560226102284798001212) (lf 31339370061833)) (node (lf 141300197695665) (lf 102264782405656) (lf 141300197695665) (lf 141300197695665)) (node (lf 778319) (lf 13422755912) (lf 778319) (lf 778319))) (node (node (lf 11476885643) (lf 3326223) (lf 7674674275065304383502) (lf 11476885643)) (node (lf 34637770743847) (lf 918844288233209928) (lf 34637770743847) (lf 34637770743847)) (node (lf 128106595131529) (lf 1008900885134966814) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 8855392020763685584954) (lf 7986798631) (lf 7986798631))) (node (node (lf 3691192343) (lf 3506497) (lf 1044925280752042020) (lf 3691192343)) (node (lf 105015642841255) (lf 900812294115098664) (lf 105015642841255) (lf 105015642841255)) (node (lf 62127843434573) (lf 131952670539816) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929871) (lf 1135030259722158176) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1581215) (lf 3195253) (lf 8781496952580097933360) (lf 1581215)) (node (lf 12953559227) (lf 1144019868133081152) (lf 12953559227) (lf 12953559227)) (node (lf 778263) (lf 954865381221548078) (lf 778263) (lf 778263)) (node (lf 9224480056519836713138) (lf 1098953083653816328) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221666949) (lf 140204578824383) (lf 747687700647411724) (lf 13221666949)) (node (lf 101716168319113) (lf 107215269134382) (lf 8781587032269226901566) (lf 101716168319113)) (node (lf 97926681115943859833552900) (lf 7822257240352062128152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564909264) (lf 123159530176596) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 113809185431691) (lf 3490079) (lf 1153049057485979662) (lf 113809185431691)) (node (lf 1369129474381430824) (lf 1080980471888609364) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 13758980235) (lf 131951999451166) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227529) (lf 9298059838636526469184) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10330428896601853558792) (lf 3490127) (lf 7231952430489609371686) (lf 10330428896601853558792)) (node (lf 66524279136281) (lf 138550009004156) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709085573321) (lf 1134999473396580392) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485263) (lf 17181597708) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1351843) (lf 3416479) (lf 8781695110963702595632) (lf 1351843)) (node (lf 35738356146207) (lf 954876380364570702) (lf 35738356146207) (lf 35738356146207)) (node (lf 2023623) (lf 927853678659469358) (lf 2023623) (lf 2023623)) (node (lf 134706416615636) (lf 8781388844198808289288) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13356032135) (lf 1157564759124345056) (lf 101162317971468) (lf 13356032135)) (node (lf 10994520702000933650442) (lf 13087801408) (lf 9003083072441500418116) (lf 10994520702000933650442)) (node (lf 5302198343) (lf 9298059816646293913624) (lf 5302198343) (lf 5302198343)) (node (lf 1990887) (lf 7379535399074901999670) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559497) (lf 3309867) (lf 8781695095570539806740) (lf 114910844559497)) (node (lf 8855301943827363070096) (lf 94568201715736) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 100344237589254090412032012) (lf 7822284265248361283614) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 9298239982621621616704) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1269787) (lf 3408225) (lf 1071947978162143270) (lf 1269787)) (node (lf 105565532782744) (lf 12886081600) (lf 105565532782744) (lf 105565532782744)) (node (lf 8265082710607389065360) (lf 1008916279237279816) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129722695729) (lf 1071972721200316458) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1368103) (lf 1179715) (lf 8560136028093227171896) (lf 1368103)) (node (lf 140200551866551) (lf 6198817661073102192664) (lf 140200551866551) (lf 140200551866551)) (node (lf 14564368537) (lf 105565330604086) (lf 14564368537) (lf 14564368537)) (node (lf 1144050111280365750) (lf 7010555456314998652936) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1138821) (lf 17114816699) (lf 846751503984590856) (lf 1138821)) (node (lf 31339370061863) (lf 1080971123154092056) (lf 1153049060304551992) (lf 31339370061863)) (node (lf 141300197744829) (lf 1080958478770372632) (lf 141300197744829) (lf 141300197744829)) (node (lf 1728667) (lf 109964048269376) (lf 1728667) (lf 1728667))) (node (node (lf 7379454317793297612932) (lf 3227913) (lf 7674584203072756809742) (lf 7379454317793297612932)) (node (lf 103365704237220) (lf 1144021519950659638) (lf 103365704237220) (lf 103365704237220)) (node (lf 99135754527527676485877828) (lf 756691601904173086) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241477) (lf 864793391090106426) (lf 15638241477) (lf 15638241477))) (node (node (lf 1243039678052057092) (lf 3277113) (lf 1153022670682914852) (lf 1243039678052057092)) (node (lf 93694038668630720082395158) (lf 900806796556959774) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 131405666967695) (lf 918826688060964904) (lf 131405666967695) (lf 131405666967695)) (node (lf 1126030764498567338) (lf 8855446073854818779212) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10551960965571011592206) (lf 3195245) (lf 8781451916583824146480) (lf 10551960965571011592206)) (node (lf 7010609527555859234970) (lf 1080966174814896186) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 119311307415701) (lf 983086) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731607728) (lf 140751649931332) (lf 1153054011731607728) (lf 1153054011731607728)))) (node (node (node (lf 2483101701) (lf 140754468896956) (lf 8781695088973470040072) (lf 2483101701)) (node (lf 97318121824421) (lf 900827138461597726) (lf 1044938474891575356) (lf 97318121824421)) (node (lf 1597507) (lf 113259898847256) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 116561923440716) (lf 1827023) (lf 1827023))) (node (node (lf 1207006482449645572) (lf 3293461) (lf 1153022669206519822) (lf 1207006482449645572)) (node (lf 61027123585067) (lf 109964249989192) (lf 61027123585067) (lf 61027123585067)) (node (lf 7969930299079227113608) (lf 837756396002197534) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 9298167921729048674362) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268893331) (lf 3195205) (lf 9003083054849314373668) (lf 10268893331)) (node (lf 105015642742935) (lf 1008898685172187176) (lf 105015642742935) (lf 105015642742935)) (node (lf 53331750395977) (lf 7527136365566029725736) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574767) (lf 9372081028500401651824) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1581209) (lf 3252619) (lf 855780693471903792) (lf 1581209)) (node (lf 12953559213) (lf 1008916277358231624) (lf 12953559213) (lf 12953559213)) (node (lf 103367511432038938879508502) (lf 1135009369000722478) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329415253) (lf 7674485120582419595272) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1006706695) (lf 9445881521099197104318) (lf 828753594659684364) (lf 1006706695)) (node (lf 128105521225897) (lf 13087211566) (lf 8781695118660283990078) (lf 128105521225897)) (node (lf 125908377215173) (lf 9371783742546483036184) (lf 125908377215173) (lf 125908377215173)) (node (lf 942183) (lf 139652204838996) (lf 942183) (lf 942183))) (node (node (lf 927820697673220230) (lf 3227941) (lf 1153055654555844622) (lf 927820697673220230)) (node (lf 97318390276241) (lf 1080987068958376032) (lf 97318390276241) (lf 97318390276241)) (node (lf 8634004080183119200394) (lf 6863008537417445982238) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 8855355995265201438784) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10330573028832560971784) (lf 3391829) (lf 8781478932684030279718) (lf 10330573028832560971784)) (node (lf 66524279021593) (lf 102264245534766) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709085573265) (lf 12886310976) (lf 123709085573265) (lf 123709085573265)) (node (lf 1080995317913796814) (lf 950352990869733412) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1351717) (lf 3383707) (lf 9003083061446384140336) (lf 1351717)) (node (lf 34638576148511) (lf 1135020365459718222) (lf 34638576148511) (lf 34638576148511)) (node (lf 1777753) (lf 954876376337989678) (lf 1777753) (lf 1777753)) (node (lf 8121147507) (lf 6936723444023752441864) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 9740061028098481635332) (lf 1157564758318907584) (lf 103361341259788) (lf 9740061028098481635332)) (node (lf 102815948431499) (lf 14228676692) (lf 8781695128555888640080) (lf 102815948431499)) (node (lf 15503794375) (lf 9298077831044803428376) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 7822284278442500816950) (lf 1925283) (lf 1925283))) (node (node (lf 1543675923) (lf 3522863) (lf 6494001601647080685604) (lf 1543675923)) (node (lf 11289920813158002606098) (lf 864774701003046936) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114362968260804) (lf 9371810767442782191646) (lf 114362968260804) (lf 114362968260804)) (node (lf 8855486620552901755048) (lf 7600977402648716738632) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10404224882845061103626) (lf 3514795) (lf 1153055656166457382) (lf 10404224882845061103626)) (node (lf 34638710399003) (lf 14228258900) (lf 34638710399003) (lf 34638710399003)) (node (lf 8855446076609772716176) (lf 1008918478260535372) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510795824) (lf 140751649767472) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 88859811084653856798556166) (lf 112163273441356) (lf 7674701319752812838968) (lf 88859811084653856798556166)) (node (lf 1144019871287689398) (lf 7526983234382605828120) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1008925627771322520) (lf 116560447045686) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 13872496543863466164280) (lf 792708308456046600) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 1138823) (lf 2072701) (lf 8560145008904202862600) (lf 1138823)) (node (lf 57728185999399) (lf 1144021517937393688) (lf 1153055657374416952) (lf 57728185999399)) (node (lf 12953575601) (lf 837753097467314200) (lf 12953575601) (lf 12953575601)) (node (lf 1126021966727823514) (lf 123158187999296) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 1006739467) (lf 3195149) (lf 6936723447322287325198) (lf 1006739467)) (node (lf 26941189349391) (lf 954870336271843392) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455614661) (lf 7600815249972386922526) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 8855337977568157040698) (lf 15369543845) (lf 15369543845))) (node (node (lf 10268876933) (lf 3244349) (lf 1153024869706203172) (lf 10268876933)) (node (lf 93696104730989123407757334) (lf 1080950781652107294) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8781650092566125297862) (lf 92367030173736) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 9371900865823608832078) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86441664369572064459407374) (lf 3162479) (lf 8560118009296671146032) (lf 86441664369572064459407374)) (node (lf 9224218816401005428890) (lf 900825488254632000) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 972894631594852500) (lf 918834384642424878) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8255348851) (lf 140753059340392) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 4630618117) (lf 14093884496544365527102) (lf 1153052355618258952) (lf 4630618117)) (node (lf 101716705222823) (lf 1080971123556745246) (lf 1098981670956924988) (lf 101716705222823)) (node (lf 1630403) (lf 10201530392) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 138552156323916) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 147339658502148) (lf 3473689) (lf 855762001774231566) (lf 147339658502148)) (node (lf 61026049777679) (lf 954875284275494988) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443753096) (lf 100066161770526) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 1144016568390189114) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671546515) (lf 3342661) (lf 6936768496512700645414) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 1144006673993547816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12396644407632502292552) (lf 8265069178910537269288) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 110621361578709332567834702) (lf 950373879711924232) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1843393) (lf 3449251) (lf 882802291236175920) (lf 1843393)) (node (lf 1564735) (lf 1144024266179592264) (lf 1564735) (lf 1564735)) (node (lf 2023641) (lf 927847081589604398) (lf 2023641) (lf 2023641)) (node (lf 13724918087124272316500) (lf 6125057697579801018376) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 9597689991) (lf 141304359002337) (lf 828759092217905164) (lf 9597689991)) (node (lf 8560118009301034123428) (lf 12214255651) (lf 8560226106682844512324) (lf 8560118009301034123428)) (node (lf 125907840311429) (lf 7822284261949826400280) (lf 125907840311429) (lf 125907840311429)) (node (lf 942115) (lf 139653010145376) (lf 942115) (lf 942115))) (node (node (lf 9731956873) (lf 3162407) (lf 8781442893991406600212) (lf 9731956873)) (node (lf 106114751733905) (lf 131954482544752) (lf 106114751733905) (lf 106114751733905)) (node (lf 59928551710733) (lf 7600896314765679738910) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807751456828358694338600) (lf 8855365002464456196160) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10268876937) (lf 3359063) (lf 1153024869840420902) (lf 10268876937)) (node (lf 106115288719513) (lf 116557896908846) (lf 106115288719513) (lf 106115288719513)) (node (lf 114912724066449) (lf 16107536496) (lf 114912724066449) (lf 114912724066449)) (node (lf 1974385) (lf 950357389318963242) (lf 1974385) (lf 1974385))) (node (node (lf 1315106069256880132) (lf 3506559) (lf 846774593728774194) (lf 1315106069256880132)) (node (lf 69823216705567) (lf 123154966970464) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510288969) (lf 1144030862041055278) (lf 6510288969) (lf 6510288969)) (node (lf 8523800691) (lf 1153012773199069192) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 9740205152083657170948) (lf 3195139) (lf 1098986069003108364) (lf 9740205152083657170948)) (node (lf 1053944578930204834) (lf 16107724912) (lf 140751447883856) (lf 1053944578930204834)) (node (lf 15503777927) (lf 9298086838244058185752) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 9298059833138968330294) (lf 1876069) (lf 1876069))) (node (node (lf 3422740499) (lf 3309873) (lf 8560036937906308562980) (lf 3422740499)) (node (lf 133602945163411) (lf 954846693550620696) (lf 133602945163411) (lf 133602945163411)) (node (lf 1695823) (lf 8265060166213724373022) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 918844283200045128) (lf 1925227) (lf 1925227))) (node (node (lf 1532059) (lf 3228003) (lf 846770195682263082) (lf 1532059)) (node (lf 34638576115755) (lf 16912613500) (lf 34638576115755) (lf 34638576115755)) (node (lf 679955) (lf 123156846018656) (lf 679955) (lf 679955)) (node (lf 132507192074449) (lf 140751649833016) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 127004935774343) (lf 138551552508028) (lf 7674728341350577111096) (lf 127004935774343)) (node (lf 1581121) (lf 756688303369289752) (lf 1581121) (lf 1581121)) (node (lf 761883) (lf 138550679928886) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 6936804508817045258248) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 155653) (lf 8523833403) (lf 828737105475076104) (lf 155653)) (node (lf 8486322021408760414342) (lf 10939990040) (lf 936849884811231288) (lf 8486322021408760414342)) (node (lf 11806208975238779568176) (lf 756688308335345688) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1007643) (lf 113262180548666) (lf 1007643) (lf 1007643))) (node (node (lf 92919001325701) (lf 3293443) (lf 1099005860212703244) (lf 92919001325701)) (node (lf 103915728511147) (lf 16913031292) (lf 140753058496616) (lf 103915728511147)) (node (lf 57729796874311) (lf 9371900836136794882072) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852630117) (lf 9298113876334496874550) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013756563) (lf 3277107) (lf 6936768495413189017636) (lf 12013756563)) (node (lf 1089973376418857106) (lf 756691608480841758) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 100949364644900102929465358) (lf 9298167906335885885470) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960491) (lf 9371900862525073948744) (lf 7449960491) (lf 7449960491))) (node (node (lf 12550627467) (lf 3211625) (lf 9002947950159027896362) (lf 12550627467)) (node (lf 138001528627387) (lf 954863186225037366) (lf 138001528627387) (lf 138001528627387)) (node (lf 1744981) (lf 12885426222) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 140751649865788) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1335435) (lf 141304224768245) (lf 1153029265873731592) (lf 1335435)) (node (lf 31338833158153) (lf 10603487262) (lf 7674728343549600366652) (lf 31338833158153)) (node (lf 12953559217) (lf 1134990677302951960) (lf 12953559217) (lf 12953559217)) (node (lf 8389369941) (lf 113263120072776) (lf 8389369941) (lf 8389369941))) (node (node (lf 10403045515) (lf 3162383) (lf 7231916388498450808846) (lf 10403045515)) (node (lf 34637904994319) (lf 1135012670153392192) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912455598217) (lf 9371702681051725103134) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 8855364999165921312826) (lf 7047274567) (lf 7047274567))) (node (node (lf 1237015) (lf 3408193) (lf 8560226089090658467876) (lf 1237015)) (node (lf 135802505339063) (lf 11275468840) (lf 135802505339063) (lf 135802505339063)) (node (lf 1712209) (lf 112161460944936) (lf 1712209) (lf 1712209)) (node (lf 13429788191944845590604) (lf 9372026969911710318676) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 8191210140077751713934) (lf 3482023) (lf 7010609521500759752752) (lf 8191210140077751713934)) (node (lf 173731159187514) (lf 1080969473349779520) (lf 173731159187514) (lf 173731159187514)) (node (lf 729111) (lf 900822184887795758) (lf 729111) (lf 729111)) (node (lf 16846348531) (lf 738665108095467528) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 11074084997) (lf 141304358953151) (lf 738671705165299724) (lf 11074084997)) (node (lf 101716705222821) (lf 112161730093132) (lf 8560172060188781084734) (lf 101716705222821)) (node (lf 46734412128261) (lf 9371765728147973521432) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101272273) (lf 13825409102) (lf 15101272273) (lf 15101272273))) (node (node (lf 9961448981879698046982) (lf 3408159) (lf 936826795067047950) (lf 9961448981879698046982)) (node (lf 62125695688745) (lf 1008919579315667022) (lf 62125695688745) (lf 62125695688745)) (node (lf 7181262859) (lf 113260301500446) (lf 7181262859) (lf 7181262859)) (node (lf 66528037642343) (lf 8265042170506912530496) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6715326495144419672198) (lf 3359055) (lf 9002803832771928522790) (lf 6715326495144419672198)) (node (lf 35737953558569) (lf 113261241565262) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709085573325) (lf 8855446054063609479208) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735783) (lf 116011630624780) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 319523) (lf 3219847) (lf 8781587024572645507120) (lf 319523)) (node (lf 35738356211759) (lf 112159850692684) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827015) (lf 1144019866924613678) (lf 1827015) (lf 1827015)) (node (lf 1135041812513980628) (lf 7674584199774221926408) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11208351879) (lf 141304224686273) (lf 882806686598234124) (lf 11208351879)) (node (lf 1400875) (lf 13087752250) (lf 1153049061109858372) (lf 1400875)) (node (lf 8412670170696942895236) (lf 7600959361861928157208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 17046683768) (lf 1876163) (lf 1876163))) (node (node (lf 114910844559503) (lf 3162411) (lf 1153024868632461332) (lf 114910844559503)) (node (lf 1080961228892078224) (lf 1144052854756982908) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 59928551661581) (lf 9371783745845017919518) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108608430249) (lf 9371900858127027437632) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14563877001) (lf 3539291) (lf 1044926380263669798) (lf 14563877001)) (node (lf 105565532897432) (lf 139647641436206) (lf 105565532897432) (lf 105565532897432)) (node (lf 123709085524113) (lf 100067101835318) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913457) (lf 950373881993625642) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8412490009117514285188) (lf 13087408174) (lf 8781695112063214223410) (lf 8412490009117514285188)) (node (lf 140200686117051) (lf 138548129792120) (lf 140200686117051) (lf 140200686117051)) (node (lf 8120901657) (lf 1144046255204073518) (lf 8120901657) (lf 8120901657)) (node (lf 17114783975) (lf 6567833598545164107784) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 155659) (lf 16980598971) (lf 7010609499510527197192) (lf 155659)) (node (lf 31338833174565) (lf 900827138058944536) (lf 1044936275868319800) (lf 31338833174565)) (node (lf 1441187619047669808) (lf 819749700382408728) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826971) (lf 12483231802) (lf 1826971) (lf 1826971))) (node (node (lf 6198790635083801870468) (lf 3547567) (lf 140753461166092) (lf 6198790635083801870468)) (node (lf 846773498580123812) (lf 954870335600754742) (lf 140753461166188) (lf 846773498580123812)) (node (lf 57729259970569) (lf 9298239960631389061144) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 7600923351756606799930) (lf 7852564517) (lf 7852564517))) (node (node (lf 46730922074117) (lf 3506487) (lf 7674674287159932289060) (lf 46730922074117)) (node (lf 31339772796967) (lf 819742003264143390) (lf 31339772796967) (lf 31339772796967)) (node (lf 131405666967755) (lf 11544100904) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 9372081006510169096264) (lf 16040943787) (lf 16040943787))) (node (node (lf 12617728148) (lf 3342697) (lf 9003083058147849257002) (lf 12617728148)) (node (lf 105015911211163) (lf 900822189719748666) (lf 105015911211163) (lf 105015911211163)) (node (lf 102762974726248130400632852) (lf 14227767342) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731804368) (lf 140752455188542) (lf 1153054011731804368) (lf 1153054011731804368)))) (node (node (node (lf 1089541) (lf 1153060609606975676) (lf 9002947931467330224136) (lf 1089541)) (node (lf 57728186064937) (lf 819744752982736926) (lf 936852083834486844) (lf 57728186064937)) (node (lf 17248559289) (lf 105563317338136) (lf 17248559289) (lf 17248559289)) (node (lf 1040479) (lf 138551887888456) (lf 1040479) (lf 1040479))) (node (node (lf 13624500363) (lf 3178773) (lf 8560117990604973473806) (lf 13624500363)) (node (lf 25841409253391) (lf 954873085252239432) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668971721) (lf 1144008873956327454) (lf 128107668971721) (lf 128107668971721)) (node (lf 6912794663) (lf 954865383637680186) (lf 6912794663) (lf 6912794663))) (node (node (lf 2080563219) (lf 3522881) (lf 8781695104366632828964) (lf 2080563219)) (node (lf 105015642841239) (lf 918826692624613416) (lf 105015642841239) (lf 105015642841239)) (node (lf 53331750412361) (lf 11275272232) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856929839) (lf 1144037459111116896) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1843359) (lf 3228021) (lf 1153024870511509552) (lf 1843359)) (node (lf 12685107373) (lf 918844284810657864) (lf 12685107373) (lf 12685107373)) (node (lf 974919) (lf 1008908577555300398) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 140746615259144) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221798021) (lf 140204310388927) (lf 855774093314916364) (lf 13221798021)) (node (lf 128105521160357) (lf 109964249595950) (lf 9002947961154144174142) (lf 128105521160357)) (node (lf 117111747322053) (lf 8264979098121896673304) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 131955623329876) (lf 843877) (lf 843877))) (node (node (lf 113809185431687) (lf 3522847) (lf 1071934784022609934) (lf 113809185431687)) (node (lf 11216124835161333678120) (lf 116561319755860) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 15772278987) (lf 10604183582) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642313) (lf 9371846814931498893376) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10330573011789929414664) (lf 3539279) (lf 7674674288259443916838) (lf 10330573011789929414664)) (node (lf 35737953443865) (lf 139649520631934) (lf 35737953443865) (lf 35737953443865)) (node (lf 132505178595529) (lf 1409070) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773452495) (lf 950352989393338382) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1368227) (lf 3506557) (lf 1153049059767681072) (lf 1368227)) (node (lf 69823350956079) (lf 1008919575893114958) (lf 69823350956079) (lf 69823350956079)) (node (lf 1630359) (lf 1008918473160097838) (lf 1630359) (lf 1630359)) (node (lf 1135041812513980628) (lf 1153011673687425032) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 7305658333200028598407) (lf 1157564759124345024) (lf 1071957873766367244) (lf 7305658333200028598407)) (node (lf 10994736881380318601250) (lf 13423370312) (lf 1153052359644790852) (lf 10994736881380318601250)) (node (lf 5302181895) (lf 9371846792941266337816) (lf 5302181895) (lf 5302181895)) (node (lf 1892547) (lf 7822257256844736544822) (lf 1892547) (lf 1892547))) (node (node (lf 14027202705) (lf 3326251) (lf 140747421351956) (lf 14027202705)) (node (lf 1466419) (lf 83572547764248) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 8265006123018195828766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789159081) (lf 9372026958916594040896) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2080595987) (lf 3440993) (lf 1098969576329019430) (lf 2080595987)) (node (lf 1531963) (lf 13422952520) (lf 1531963) (lf 1531963)) (node (lf 8855378520966094717072) (lf 1144024268058640456) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129722499121) (lf 1098994318964588586) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 56628540137479) (lf 1597584) (lf 846777892263657528) (lf 56628540137479)) (node (lf 140200551866527) (lf 86871619387416) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101272265) (lf 109963377180726) (lf 15101272265) (lf 15101272265)) (node (lf 66528440393785) (lf 7231916385199915925512) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 1204357) (lf 16846315707) (lf 1153024867827154952) (lf 1204357)) (node (lf 26940786663433) (lf 107212585238552) (lf 1071957873766793272) (lf 26940786663433)) (node (lf 106115691389105) (lf 94568201519128) (lf 106115691389105) (lf 106115691389105)) (node (lf 2056395) (lf 112163071557696) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793767399558) (lf 3293449) (lf 8560027918612425900046) (lf 7379454317793767399558)) (node (lf 103365905588388) (lf 900825489529700416) (lf 103365905588388) (lf 103365905588388)) (node (lf 99135164195684672269221896) (lf 92369580261406) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 9298023806540972556346) (lf 15638241445) (lf 15638241445))) (node (node (lf 1243039678253408260) (lf 3359035) (lf 7674692301558441803812) (lf 1243039678253408260)) (node (lf 93696104730989123407855654) (lf 918821195066474526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 113813078204559) (lf 927833887449923624) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930667) (lf 9298167931624653324364) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10551960982613777399830) (lf 3244397) (lf 7010591507102250238000) (lf 10551960982613777399830)) (node (lf 9224227824150620029098) (lf 102264246042682) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134704738771093) (lf 16912449582) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445818464106941382832) (lf 116012436258896) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 4630585349) (lf 2089087) (lf 1153049057083326472) (lf 4630585349)) (node (lf 101716168335525) (lf 918841536971112478) (lf 8781695117560772362300) (lf 101716168335525)) (node (lf 565315) (lf 116558433779736) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 123158993305676) (lf 2089183) (lf 2089183))) (node (node (lf 1207006482449645572) (lf 3375385) (lf 846754802519474190) (lf 1207006482449645572)) (node (lf 61026049810447) (lf 1135017070347386952) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560226109437932765320) (lf 864777994169073694) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 9371954898024021098554) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671562903) (lf 3227973) (lf 1153052357497307172) (lf 10671562903)) (node (lf 135802505322663) (lf 1080956279210246184) (lf 135802505322663) (lf 135802505322663)) (node (lf 62127843418185) (lf 8265006128515753967656) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856700463) (lf 116009886015530) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1843353) (lf 3375481) (lf 8781505959779352690736) (lf 1843353)) (node (lf 16980123837) (lf 1080973871396290632) (lf 16980123837) (lf 16980123837)) (node (lf 1777875) (lf 1144016568389681198) (lf 1777875) (lf 1777875)) (node (lf 68727597867109) (lf 1152999579059339272) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 2617319431) (lf 9445881518900173848766) (lf 1098969576328445964) (lf 2617319431)) (node (lf 128104984289417) (lf 138549404860462) (lf 1071961172301676606) (lf 128104984289417)) (node (lf 117111478853765) (lf 7379562404179991855128) (lf 117111478853765) (lf 117111478853765)) (node (lf 843843) (lf 131956428636256) (lf 843843) (lf 843843))) (node (node (lf 927828394321764490) (lf 3260709) (lf 7231862348601457147924) (lf 927828394321764490)) (node (lf 132503030833321) (lf 123158389522528) (lf 132503030833321) (lf 132503030833321)) (node (lf 1679437) (lf 7084369466302363254814) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820872) (lf 9298077853035035983936) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10268893333) (lf 3473749) (lf 9002839861568947552294) (lf 10268893333)) (node (lf 11511308769138242404392) (lf 105562780467246) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 132505178595473) (lf 13691617356) (lf 132505178595473) (lf 132505178595473)) (node (lf 1144046262788374734) (lf 140752454975524) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1315073083908046852) (lf 3408255) (lf 1153052358302613552) (lf 1315073083908046852)) (node (lf 69823216705591) (lf 1080980468466057300) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288981) (lf 1008919572671741998) (lf 6510288981) (lf 6510288981)) (node (lf 8523817079) (lf 7674593206973476683784) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 9740205152082650513412) (lf 1157563658807279808) (lf 140750105313292) (lf 9740205152082650513412)) (node (lf 129205167038635) (lf 15033172003) (lf 1153049061915164752) (lf 129205167038635)) (node (lf 13490512007) (lf 7822347312344609701912) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 864791192066850870) (lf 1990851) (lf 1990851))) (node (node (lf 1812111379) (lf 3178801) (lf 6789149506826970382372) (lf 1812111379)) (node (lf 11289920815357025861650) (lf 900803498022076440) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 13960323274) (lf 7527172388865490616350) (lf 13960323274) (lf 13960323274)) (node (lf 1049465172316979368) (lf 7822338331533634011208) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1302683) (lf 3539297) (lf 6936768498711723900970) (lf 1302683)) (node (lf 33539064487979) (lf 15033565280) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728595) (lf 1080976072298594380) (lf 1728595) (lf 1728595)) (node (lf 13577312605488242360368) (lf 140752455090226) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 88859811120682653817520134) (lf 123158389719136) (lf 8560145035292481929272) (lf 88859811120682653817520134)) (node (lf 9371810785588751548574) (lf 8264852997332330070040) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 761939) (lf 123157516910646) (lf 761939) (lf 761939)) (node (lf 13872496543863466033208) (lf 8781442887394336833544) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1204359) (lf 68727329366077) (lf 855758703239348232) (lf 1204359)) (node (lf 57727112241161) (lf 756694358199435294) (lf 7231979464182001549372) (lf 57727112241161)) (node (lf 141300197744817) (lf 864774695634190360) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321749) (lf 131954281152576) (lf 6510321749) (lf 6510321749))) (node (node (lf 1812045835) (lf 3244301) (lf 747675610717143054) (lf 1812045835)) (node (lf 61026184060971) (lf 1080969474624847936) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595147973) (lf 7822176178857304195102) (lf 128106595147973) (lf 128106595147973)) (node (lf 1099005867796758692) (lf 9371846811632964010042) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 14295441557) (lf 3277117) (lf 7674701308757696561188) (lf 14295441557)) (node (lf 105015777091763) (lf 86871083253790) (lf 105015777091763) (lf 105015777091763)) (node (lf 8191291231262545068174) (lf 1144006672784932904) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792429645) (lf 8855446074954330406990) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10671579279) (lf 3211631) (lf 828759095707631664) (lf 10671579279)) (node (lf 9224227823600260169882) (lf 918839886764146752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1098997070630109332) (lf 927841584031383598) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7852679219) (lf 17181597804) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2483200005) (lf 14093884494345342271550) (lf 1153055654153191432) (lf 2483200005)) (node (lf 97318121824393) (lf 107212987891742) (lf 140750105706556) (lf 97318121824393)) (node (lf 1663171) (lf 138548666662936) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 139651667968076) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1171471) (lf 3490073) (lf 1153025967741452302) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 1008918479804039244) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663051) (lf 102265185058846) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 9372080998813587701818) (lf 16577781927) (lf 16577781927))) (node (node (lf 12282159251) (lf 3162439) (lf 7231916401692590342182) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 11543904302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12396716465226540220488) (lf 8855364989270316662824) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 110621361578709332567834670) (lf 936823495659749384) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12953264273) (lf 3473785) (lf 8781532981377116962864) (lf 12953264273)) (node (lf 35738356244535) (lf 927853683088670796) (lf 35738356244535) (lf 35738356244535)) (node (lf 1777815) (lf 954868679756480558) (lf 1777815) (lf 1777815)) (node (lf 13724936101522781798484) (lf 6493992579054663139336) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 10134560903) (lf 141304359002305) (lf 936845484885409804) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 12215148598) (lf 936856481880997956) (lf 8560081976655523119240)) (node (lf 125908377182341) (lf 8855301930079440338968) (lf 125908377182341) (lf 125908377182341)) (node (lf 106994141370981130044981282) (lf 16107110512) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 97316511015049) (lf 3211559) (lf 7010591491709087449108) (lf 97316511015049)) (node (lf 132504104607913) (lf 1135039060579942512) (lf 132504104607913) (lf 132504104607913)) (node (lf 59928820162629) (lf 7822257243650597011486) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487591464) (lf 9298086860234290741312) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12416393365) (lf 3424599) (lf 9002893904764476096550) (lf 12416393365)) (node (lf 101717107875993) (lf 123154966773806) (lf 101717107875993) (lf 101717107875993)) (node (lf 132506252353741) (lf 1409144) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 950360687853895722) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95119098552453) (lf 3539327) (lf 1153024870645727282) (lf 95119098552453)) (node (lf 34638307647519) (lf 1135030261064368224) (lf 34638307647519) (lf 34638307647519)) (node (lf 8120967257) (lf 1080987063388209198) (lf 8120967257) (lf 8120967257)) (node (lf 8523800679) (lf 6789167505832317108232) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 92918464454791) (lf 3219847) (lf 140750642249740) (lf 92918464454791)) (node (lf 1053936882281627786) (lf 1335416) (lf 1153052360450097232) (lf 1053936882281627786)) (node (lf 8486430125394151096454) (lf 9371873814539030609944) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 7600977392753112088630) (lf 7315726437) (lf 7315726437))) (node (node (lf 3422773267) (lf 3326257) (lf 747687705345048612) (lf 3422773267)) (node (lf 133603213598867) (lf 1080947483117223960) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523106831) (lf 8265069173412979130398) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449976939) (lf 8265069196502723313736) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671579283) (lf 3260771) (lf 1153024870108856362) (lf 10671579283)) (node (lf 94905178124558541550665754) (lf 17046831230) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1745107) (lf 1144037462198173792) (lf 1745107) (lf 1745107)) (node (lf 132507192074417) (lf 950373883201585212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 127005875298439) (lf 139651064135806) (lf 882806689282687032) (lf 127005875298439)) (node (lf 35738356260921) (lf 92369177608216) (lf 35738356260921) (lf 35738356260921)) (node (lf 680011) (lf 139650191573046) (lf 680011) (lf 680011)) (node (lf 8523849851) (lf 7010591485112017682440) (lf 8523849851) (lf 8523849851)))))) (node (node (node (node (node (lf 90119) (lf 17114833147) (lf 8781478916191355863048) (lf 90119)) (node (lf 1035927981061849222) (lf 10201096216) (lf 8781587028970692018232) (lf 1035927981061849222)) (node (lf 11806208975238779568176) (lf 9371702677753190219800) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 104576584825608356753915930) (lf 116560715481146) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110511187435657) (lf 3318163) (lf 140753058463756) (lf 110511187435657)) (node (lf 103915460059301) (lf 17046683683) (lf 1153052362060709992) (lf 103915460059301)) (node (lf 57729259986953) (lf 8855446045267516456984) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 1008906380142968886) (lf 7315693637) (lf 7315693637))) (node (node (lf 7748434236364146507923) (lf 3309875) (lf 7010555471708161441828) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 94568604368926) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644900102929432590) (lf 9371954882630858309662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 109412288176133265261412394) (lf 8855446071655795523656) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1269909) (lf 3228009) (lf 1153035865225297962) (lf 1269909)) (node (lf 103916399583387) (lf 1080963975791640630) (lf 103916399583387) (lf 103916399583387)) (node (lf 64327135043605) (lf 13422362670) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314353) (lf 140750105600060) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1597579) (lf 139105067245757) (lf 8560226073697495678984) (lf 1597579)) (node (lf 57728185999397) (lf 10940039198) (lf 882808888305942588) (lf 57728185999397)) (node (lf 17248559293) (lf 1143997876691910680) (lf 17248559293) (lf 17248559293)) (node (lf 8389369933) (lf 123158724870216) (lf 8389369933) (lf 8389369933))) (node (node (lf 11476787339) (lf 3211535) (lf 792711606990929934) (lf 11476787339)) (node (lf 61027123601455) (lf 1135014321366990912) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107668906181) (lf 94568603566110) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 927843785873408058) (lf 7047274535) (lf 7047274535))) (node (node (lf 2080579607) (lf 3440961) (lf 936838889694953508) (lf 2080579607)) (node (lf 101717107859607) (lf 819747500822282280) (lf 101717107859607) (lf 101717107859607)) (node (lf 44535523156041) (lf 116559507521576) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429788193594314358860) (lf 1135023662652391508) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1302681) (lf 3506545) (lf 8560136023695180660784) (lf 1302681)) (node (lf 173731159212093) (lf 105562780926016) (lf 173731159212093) (lf 173731159212093)) (node (lf 974931) (lf 918836583665713198) (lf 974931) (lf 974931)) (node (lf 16577880243) (lf 828737101985054728) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221568645) (lf 141304358887615) (lf 882786895388639244) (lf 13221568645)) (node (lf 97318121808009) (lf 548910) (lf 8560226103384309628990) (lf 97318121808009)) (node (lf 97926681079912863791333380) (lf 7379535382582227583000) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821465) (lf 138552290541646) (lf 17248821465) (lf 17248821465))) (node (node (lf 9961593097067773902854) (lf 3440927) (lf 8781587005880947834894) (lf 9961593097067773902854)) (node (lf 62126769446959) (lf 1144027565989544014) (lf 62126769446959) (lf 62126769446959)) (node (lf 13893214411) (lf 116558836432926) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755017) (lf 8855337980866691924032) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1253401) (lf 3440975) (lf 6936804525309719674918) (lf 1253401)) (node (lf 35737953558553) (lf 131952939237488) (lf 35737953558553) (lf 35737953558553)) (node (lf 132505178595533) (lf 1008898683561574440) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 116012436029452) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 352291) (lf 3375485) (lf 1153035865627951152) (lf 352291)) (node (lf 35738356211743) (lf 1135019265948090444) (lf 35738356211743) (lf 35738356211743)) (node (lf 2023647) (lf 918844280247222318) (lf 2023647) (lf 2023647)) (node (lf 138554908754148) (lf 8560027915313891016712) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 13355835527) (lf 141304224555201) (lf 936849882931986444) (lf 13355835527)) (node (lf 58827831894059) (lf 12885426211) (lf 1098986069003436100) (lf 58827831894059)) (node (lf 8412670172895966150788) (lf 7822320290746845429784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 139654889193596) (lf 1876131) (lf 1876131))) (node (node (lf 11879456905) (lf 3195179) (lf 9002947938064399990804) (lf 11879456905)) (node (lf 1080969475564863632) (lf 711652313672171544) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 59929625468941) (lf 7379562407478526738462) (lf 59929625468941) (lf 59929625468941)) (node (lf 132506789388489) (lf 8855446067257749012544) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14564139161) (lf 3318163) (lf 8781695105466144456742) (lf 14564139161)) (node (lf 101717040758936) (lf 12214992950) (lf 101717040758936) (lf 101717040758936)) (node (lf 132505178546321) (lf 918844286689706056) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856716849) (lf 1044951123436044330) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1026913085091496068) (lf 1179683) (lf 1098976173398786098) (lf 1026913085091496068)) (node (lf 140200686117047) (lf 139647641436280) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101272277) (lf 139646433427502) (lf 15101272277) (lf 15101272277)) (node (lf 17114783927) (lf 6789194527430081380360) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114816755) (lf 7674692286165279014920) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 954870333587488792) (lf 8781695115361749106744) (lf 22542605918217)) (node (lf 1441187618913452080) (lf 900814493675225112) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1728715) (lf 138550948364346) (lf 1728715) (lf 1728715))) (node (node (lf 7379382255801213173892) (lf 3178761) (lf 140753863868428) (lf 7379382255801213173892)) (node (lf 96768634470564) (lf 1135007172595253302) (lf 140753863868524) (lf 96768634470564)) (node (lf 57730333810761) (lf 9372026936926361485336) (lf 57730333810761) (lf 57730333810761)) (node (lf 6778560549) (lf 7822284280641524072506) (lf 6778560549) (lf 6778560549))) (node (node (lf 1243006692703223812) (lf 3178809) (lf 8560118002699601379364) (lf 1243006692703223812)) (node (lf 34638441930791) (lf 837756401773658142) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858300559) (lf 11274666024) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 8265069198701746569292) (lf 16846250155) (lf 16846250155))) (node (node (lf 1302559) (lf 3359083) (lf 1153055656434892842) (lf 1302559)) (node (lf 138001528610987) (lf 918836588229263418) (lf 138001528610987) (lf 138001528610987)) (node (lf 102762974708232082422267924) (lf 15033172014) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153054011731804336) (lf 950373883738456132) (lf 1153054011731804336) (lf 1153054011731804336)))) (node (node (node (lf 872488965) (lf 140754468946108) (lf 1153035862943596552) (lf 872488965)) (node (lf 57727649128457) (lf 878301993499017246) (lf 8781587031169715273788) (lf 57727649128457)) (node (lf 17248559281) (lf 109961363914776) (lf 17248559281) (lf 17248559281)) (node (lf 778271) (lf 139651399532616) (lf 778271) (lf 778271))) (node (node (lf 909820593553129611) (lf 3227925) (lf 828740404009959438) (lf 909820593553129611)) (node (lf 61026049810471) (lf 1008916280780783688) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035209) (lf 10603577374) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 9371900854828492554298) (lf 16040927463) (lf 16040927463))) (node (node (lf 2080563207) (lf 3547567) (lf 1153049058962374692) (lf 2080563207)) (node (lf 135802505322675) (lf 927833891879370792) (lf 135802505322675) (lf 135802505322675)) (node (lf 62127843434569) (lf 138549740404776) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856897071) (lf 9372081019704308629600) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12953313433) (lf 3277173) (lf 7231979457584931782704) (lf 12953313433)) (node (lf 139100906021037) (lf 927851484065415240) (lf 139100906021037) (lf 139100906021037)) (node (lf 581655) (lf 1080966172666970158) (lf 581655) (lf 581655)) (node (lf 68727597867123) (lf 6051171642093026263048) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 882795696851320965) (lf 9445881521099734106334) (lf 882795691481792524) (lf 882795696851320965)) (node (lf 128104447385737) (lf 112163272884270) (lf 1153035866567475262) (lf 128104447385737)) (node (lf 125907840344261) (lf 8855274908481676066840) (lf 125907840344261) (lf 125907840344261)) (node (lf 942181) (lf 14228062292) (lf 942181) (lf 942181))) (node (node (lf 113810124972175) (lf 3178789) (lf 140747018698766) (lf 113810124972175)) (node (lf 1369155862660497448) (lf 1135023667417153620) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 13893197963) (lf 138549069316126) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642281) (lf 7822338327135587500096) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10330573028832560988180) (lf 3211601) (lf 8560118003799113007142) (lf 10330573028832560988180)) (node (lf 66524816023593) (lf 1179694) (lf 66524816023593) (lf 66524816023593)) (node (lf 114912858284177) (lf 12215222326) (lf 114912858284177) (lf 114912858284177)) (node (lf 9372026984762366017742) (lf 950352989795991572) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1400995) (lf 3539325) (lf 1071953475720282160) (lf 1400995)) (node (lf 69823350956063) (lf 1080977169931173966) (lf 69823350956063) (lf 69823350956063)) (node (lf 2023575) (lf 1080976068271767598) (lf 2023575) (lf 2023575)) (node (lf 138554908639444) (lf 6494001586253917896712) (lf 138554908639444) (lf 138554908639444)))) (node (node (node (lf 1122313) (lf 1157564759124213952) (lf 140749836845068) (lf 1122313)) (node (lf 10994736874783047434250) (lf 13691805772) (lf 1153055658179723332) (lf 10994736874783047434250)) (node (lf 98531217785703672605851654) (lf 8265060162915189489688) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 9371783759039157452854) (lf 1990891) (lf 1990891))) (node (node (lf 936845489248256136) (lf 3359023) (lf 1153052356423565332) (lf 936845489248256136)) (node (lf 11289668611578869858322) (lf 10201727000) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912724082885) (lf 864777997927317534) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110461640) (lf 1144019866925072448) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2080595979) (lf 3473761) (lf 140748629311526) (lf 2080595979)) (node (lf 34638710399027) (lf 13691387980) (lf 34638710399027) (lf 34638710399027)) (node (lf 8855446076609906966672) (lf 927853684967718988) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129454063665) (lf 140751649718314) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88858040197222780681601030) (lf 107214598701110) (lf 1153024871048380472) (lf 88858040197222780681601030)) (node (lf 140200551833759) (lf 6862900447727854010392) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101272217) (lf 112162400469046) (lf 15101272217) (lf 15101272217)) (node (lf 66528306077753) (lf 7674638242969750470664) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1335429) (lf 16846250171) (lf 7231979435594699227144) (lf 1335429)) (node (lf 57727649128487) (lf 1134996726496591896) (lf 140749837271096) (lf 57727649128487)) (node (lf 12953575609) (lf 1144008873553674264) (lf 12953575609) (lf 12953575609)) (node (lf 1663131) (lf 113262583201856) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793767399556) (lf 3326217) (lf 738668411462385678) (lf 7379454317793767399556)) (node (lf 26941189349415) (lf 900827140743299136) (lf 26941189349415) (lf 26941189349415)) (node (lf 99135754527523827993837576) (lf 6862945487022662680606) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547845) (lf 9371810782835944980538) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268876947) (lf 3391803) (lf 8560136017098110894116) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 927828394321231902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 131405532717199) (lf 1008898681950552104) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792478797) (lf 9371954907919625748556) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10551960982613777399822) (lf 3309933) (lf 7231952435987167510576) (lf 10551960982613777399822)) (node (lf 9224227824150620029082) (lf 1135009370343440442) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134704470204565) (lf 17046683694) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011328954544) (lf 140751447679056) (lf 1153054011328954544) (lf 1153054011328954544)))) (node (node (node (lf 1409392645) (lf 14093884496544902529118) (lf 1098953083654602760) (lf 1409392645)) (node (lf 92919941079177) (lf 954870333990141982) (lf 1153049060572987452) (lf 92919941079177)) (node (lf 581699) (lf 123155503644696) (lf 581699) (lf 581699)) (node (lf 1826975) (lf 131955086458956) (lf 1826975) (lf 1826975))) (node (node (lf 147339658502154) (lf 3408153) (lf 1153024868229808142) (lf 147339658502154)) (node (lf 34637770711055) (lf 1144024269602144328) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262138234951729288) (lf 1008893184392413214) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 9372026955618059157562) (lf 16577847527) (lf 16577847527))) (node (node (lf 10268893319) (lf 3260741) (lf 6936741474914936373286) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 92368641392680) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 62128917192781) (lf 9371810772940340330536) (lf 62128917192781) (lf 62128917192781)) (node (lf 61029808201775) (lf 950352988990685192) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1581201) (lf 3408249) (lf 7674728336952530599984) (lf 1581201)) (node (lf 16980091053) (lf 109960827437128) (lf 16980091053) (lf 16980091053)) (node (lf 1827033) (lf 900825483422728238) (lf 1827033) (lf 1827033)) (node (lf 68727597867093) (lf 7674512142180183867400) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 4764803079) (lf 9408965512754617893054) (lf 140748628738060) (lf 4764803079)) (node (lf 128105521160329) (lf 138551552344110) (lf 1098982770468552766) (lf 128105521160329)) (node (lf 125908377247941) (lf 7527136356769936703512) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 15033368672) (lf 942187) (lf 942187))) (node (node (lf 927828394321764486) (lf 3309861) (lf 1153014973027663892) (lf 927828394321764486)) (node (lf 132504104607917) (lf 1135030264486920288) (lf 132504104607917) (lf 132504104607917)) (node (lf 59928551710789) (lf 7084387480700872769566) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205487820840) (lf 9371864829330008408128) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12416393367) (lf 3490133) (lf 1153022670817132582) (lf 12416393367)) (node (lf 11511308765289750265880) (lf 109960827043886) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709085556937) (lf 14228488276) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788341966) (lf 950352991003951142) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1315106069458231330) (lf 3441023) (lf 1153055656837546032) (lf 1315106069458231330)) (node (lf 34638576082975) (lf 1135023663994601556) (lf 34638576082975) (lf 34638576082975)) (node (lf 8120901717) (lf 1080980466318344238) (lf 8120901717) (lf 8120901717)) (node (lf 8121147495) (lf 8560036922513145774088) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 79791760605869319544422404) (lf 3162371) (lf 936853181466918924) (lf 79791760605869319544422404)) (node (lf 129204227498123) (lf 15033720928) (lf 1071971067906326608) (lf 129204227498123)) (node (lf 15503843527) (lf 8265069170114444247064) (lf 15503843527) (lf 15503843527)) (node (lf 1990819) (lf 9298023804341949300790) (lf 1990819) (lf 1990819))) (node (node (lf 3422724115) (lf 3211569) (lf 6936723459416915230756) (lf 3422724115)) (node (lf 102816619585683) (lf 918817896531591192) (lf 102816619585683) (lf 102816619585683)) (node (lf 13758972100) (lf 8265042151815214858270) (lf 13758972100) (lf 13758972100)) (node (lf 1080992019110232232) (lf 8265060189303468556360) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1269907) (lf 3162467) (lf 801734199408476202) (lf 1269907)) (node (lf 33539064487963) (lf 16107307120) (lf 33539064487963) (lf 33539064487963)) (node (lf 696403) (lf 1008919577772163150) (lf 696403) (lf 696403)) (node (lf 13577312604388730732592) (lf 936849883133509688) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 100616656707719) (lf 131954482741360) (lf 855785091518414904) (lf 100616656707719)) (node (lf 1144019871287689374) (lf 9297870665461944008728) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 761931) (lf 131953610063926) (lf 761931) (lf 761931)) (node (lf 13872496543862660726840) (lf 1153018270757289992) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1335431) (lf 14020088513050675347548) (lf 8781505937789120135176) (lf 1335431)) (node (lf 31339370061861) (lf 878294296917508126) (lf 8560145037491505184828) (lf 31339370061861)) (node (lf 17248559295) (lf 954846689523777560) (lf 17248559295) (lf 17248559295)) (node (lf 6510321741) (lf 12885884992) (lf 6510321741) (lf 6510321741))) (node (node (lf 2885787659) (lf 3260685) (lf 6936741461720796839950) (lf 2885787659)) (node (lf 34637904994343) (lf 1080971125838446656) (lf 34637904994343) (lf 34637904994343)) (node (lf 110514274869385) (lf 8264898036627138740254) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 8265060181606887161914) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235077) (lf 3309885) (lf 8560145024297365651492) (lf 117108257235077)) (node (lf 101717107957927) (lf 1134993977180651550) (lf 101717107957927) (lf 101717107957927)) (node (lf 8781650092566125297806) (lf 100066832859176) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630988) (lf 9298167932724164952142) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10671546511) (lf 3285391) (lf 8781478938181588418608) (lf 10671546511)) (node (lf 1548349) (lf 927847086018904128) (lf 1548349) (lf 1548349)) (node (lf 1098995421161226388) (lf 954863182198259758) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896691) (lf 17181696108) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630683653) (lf 141304358985967) (lf 792711602964119564) (lf 4630683653)) (node (lf 128104984289447) (lf 1135014319085289502) (lf 1153052359107919932) (lf 128104984289447)) (node (lf 1613893) (lf 139648178307096) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 116562057658446) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 25840603750411) (lf 3522841) (lf 7674728318260832927758) (lf 25840603750411)) (node (lf 91277957943850287122169870) (lf 1080976073842098252) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302231115) (lf 105563719991326) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 7527172407557188288576) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671546503) (lf 3424585) (lf 8560081975002093977638) (lf 10671546503)) (node (lf 9076653869361651826838) (lf 1409168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12396716473473078771784) (lf 9298086847040151207976) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 110620845065368920025317422) (lf 1004417075240370184) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 15100747921) (lf 3506553) (lf 1153029268558086192) (lf 15100747921)) (node (lf 35738356244527) (lf 954875280852942924) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728711) (lf 1008911876090232878) (lf 1728711) (lf 1728711)) (node (lf 13724936103172250566740) (lf 6789140484234552836104) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 11208302727) (lf 141304358904033) (lf 1044931877552914444) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 12214362166) (lf 9002947964452679057476) (lf 8560118005452542083208)) (node (lf 8412670172896167502018) (lf 864774699392434200) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 138554572243056) (lf 1892581) (lf 1892581))) (node (node (lf 114908697059465) (lf 3227943) (lf 8781478922788425629716) (lf 114908697059465)) (node (lf 132503030800529) (lf 1144046259834699888) (lf 132503030800529) (lf 132503030800529)) (node (lf 44535388872717) (lf 8264979101420431556638) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205353373736) (lf 9371873836529263165504) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14563877013) (lf 3490135) (lf 1153029267886997542) (lf 14563877013)) (node (lf 106115288604825) (lf 131951059927086) (lf 106115288604825) (lf 106115288604825)) (node (lf 123709085556881) (lf 16912842876) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946257) (lf 950362886877184042) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 125905692598437) (lf 107212585435160) (lf 855781792983531570) (lf 125905692598437)) (node (lf 69823216672799) (lf 131951059992688) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510288921) (lf 123153356161070) (lf 6510288921) (lf 6510288921)) (node (lf 8523800631) (lf 7674611221371986198536) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 110510650499207) (lf 3227907) (lf 1044949469739221004) (lf 110510650499207)) (node (lf 8633913990596238000266) (lf 1597560) (lf 1153055658985029712) (lf 8633913990596238000266)) (node (lf 1646665) (lf 8265096191712208519192) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 8265060179407863906358) (lf 7852597349) (lf 7852597349))) (node (node (lf 10134659219) (lf 3162419) (lf 8781397866791225835556) (lf 10134659219)) (node (lf 837769598262853778) (lf 83572548370456) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 61028331806735) (lf 8265096195010743402526) (lf 61028331806735) (lf 61028331806735)) (node (lf 8255283307) (lf 8855365006862502707272) (lf 8255283307) (lf 8255283307))) (node (node (lf 10671579275) (lf 3309923) (lf 855777394937020458) (lf 10671579275)) (node (lf 94905178124558541550600218) (lf 837769595913191478) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728707) (lf 1144052855360962684) (lf 1728707) (lf 1728707)) (node (lf 141303419363537) (lf 116011094081596) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 819747502366670982) (lf 878288798956634136) (lf 8781532985775163473976) (lf 819747502366670982)) (node (lf 35738356260913) (lf 7527028270378879615000) (lf 35738356260913) (lf 35738356260913)) (node (lf 679963) (lf 105565599039546) (lf 679963) (lf 679963)) (node (lf 8389615731) (lf 7231952413996934955016) (lf 8389615731) (lf 8389615731)))))))
set_option maxRecDepth 524288 in
private def p37641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d160bd8396a6570e8c13593471231221e98b90292656221c8168699262e4cbe0e581e8a65701349958fa8a64713946aa490f91fe270c48748879faa4cbc7db93170f5a4d34443902704924c7c8108587269122ce9a38898910f4c5c9a28ff906124c8c800830f203222cc8078887269f2074814530f91ba21f4473826e9167072c9874887a62e4c8c80087ef0cfe4cbc7db821b0d4e4d3c36d847f26ae1efc4d88887116626b4440889d0f5a3cec9a9935b0b3e355a9adc439009a1a6c231535389aa4cbc7db8fa9006e4d4c0895359908e21ca9abc5850b0e40849aac439009a1a6c232534fa62e4c8c80087ef0cfe4cbc7db81cb130a21f44d5934f0f7d4d4e00680b2a69f161c96c534da69a3f5296cd021009a4b629a6d34d0492409c98b932320021fbc6ae534da65e3edc98b932320024c7c81084350d1600fc2c3934d204e1fbc353821b269e1efc9a988db10f224c44c1844b0dae1c6c8145353a002086c35381c5097601647d993530eb61b5c4c4888312260d541fd80e105c14d4e07082e4a6a3221c459534f84361a9c4d5887d122226141aa86d707f61d6c171534da62e4d2e0e5869503c54d267d490211e7640a427c84e50b3e35c29a3c9c311c94d160e2932f1f6e4c5c991900101ee1e7418682f311fe21e449889a9268a4c7c81084350d1600fc2c387bb08921fbc23f9027205e1e1c37b5345a62e4c8c800830d038a1e749978fb701ee0bcc480887d11ba23fc43c8983121e082412490270cfe1fbc35384bb06aa1b5c02c83fb0eb63ecc07082e6a65f4cbc814534391ba2714480532fa65e3ea29a0c00905e54cce101801b04f94cbe0249317039607a434d932ba042139427c8d54a62f072c14482832052403c7d48fdf0e06027c9959317204210e434d81e7041208cc12282491faa400481386a7265e3edc9a1934508ca4ccc9a053458cfa10e42c28597205a20743f787bf135626b443e8881130a265436d872508fe1354231534188724d042335343838e03c40808ff906ea0c3413888e91366240c177534180564cf626584f4a667007423a81230be212e2997d0270cfa10e43818fa9201e042401b932f26663fe499e84d508c6119c2f484b908ea4cfe968818ca67b1e8c04f8703038e02e444c887911ca09c41b68305020a0632999d02d103a3edc01b809f0e063cec999933b8e4a4ce605c9337932e4cd64b388a0a66710e426a846308ce4cc62f4859ca65f00dc21c809f038e0dd407b827111ca21e444c88ad0172044c26a858508cd4cb644e9319936624d298bcfa9007640a42728687086a0a2480782831fbe4cac04f8703038e072c98b81e70cc61a64816881d0e4a26444ca88791102239449a827108960db41ba85871ff24c647db53179f5200ec81484e505120a0c7ef809f03960824119824905a63f5481386a7265a21e498b532da0523ea43438435013e1c0c0e3900f11b623944bb930b04de09c432e8fb305560db41ba879920323fe4182801d00460684068532b813e1c0c0e381cb002a00b4026804920423edc21a868709ca02e444c889d10f22204472893504e2112c1b683750b0e3fe481693298f460c12991c24503964c7c810932303c64c9e0248fb71f5200b400984350396198433d8699205240b42728587089624d4440889d04fa3f7c992c09f01714c8e12293218396078298fc1cb009a1a6c0f2531d932a234e4d988d2a6371a2401e81daa63304041824a45814e29140f4866104f94c5e44c80b8a62b0a841518fb32056029c989c70d04f94c4639188e513862642987c38105fe0c0400a866303d14c3616080ef16854c2e0e38059055a07ca06bc9d31185035606a801b01ad4c263d187caa60b4c2498285350a4e2f3a984d305176a14ac5d7530783a205dc0bd8304a60b2ef45e1852f17594c0e02a86a703e54c061248292a5ff05e497ec0ad0c354bee2db85b5014a02a430d52f9881a4bde4dc89bb124d4bd631886470c8a213c30a851aa5e726944a046f99faa3fbc14b8fde8def1be432f86f6a5e31e2c17452ef8c6215f42f385d0a5db085c1058fc6a5d718c42a284c70a394b1e31992c6a5d3129c24e85d0a5cf1c343a952e5a5aa1d3a971c5d10c361e9433c88110fd54b861cd92df902e205433c44bb8d4e07d225ac4bb0b7212d296ec4390b2e1a5c23352db83964b6634d81e8a5af211443952d58e161c2430d52d38be205a2968c17702f200aa967c96b0dbf272c4a946dd8dbe193436e417f82fe02ba966c9cb12d54b2e26785229297072c0e6825e909318d42e888490c35222e445894a8b5716c42d58838a59318cc23884c70a861472963c4710a414b164098852a58718c42ab864aa583203441852bf898e13c295ec8130f520c123abc70d05011d563ab86690ea94aee31785e5024e0d440cc81512573230c4e988b4a56f1f9c1fb52b58c5e05c44028197256720e4958c8cb12e6276a957c5d10fd219e21c3c27904fa05ec38787110c3509fe1c380ab04fd253e24584470a820e5649989c5129d0e4e1ca861907254ab635087050e7d05f609d817d03494aae34886eea55329fc53e8678a54f17941a587f4a54b0f1c94e52a38ec61d7c91952a18c52175430e863ea53f30ec70f83471bf14a760988194a53740ac81487611fdd4a662ef863aa52f01240f4529582020c0a949c1c303b1) (ReplayFast.packedGroup 6 0x7a614380f303c2072c3278fd5047207a413e870d253612ea0f4c1e9050f0e0c80080f303c23fbc143900f080623fc1398277014e3ecc44680ef1faa2d3c5b58239054a0aa49c0901920564d8c5bb8937883e1e5a47fc1e11fde0e0c8008287201e100c81480f311fe3f5411c90270ed624dc7d980ef169e2ddc5b582a50f2e107c80c4937839623fc7ea80f303c23fbc1c19001050e403c20190290472409c3b58f3f1e76077c0ee8f39126e1e4470e902b1b220a9c80c841f205d24de03286bb0e1a1d5c10389370cf20be47144f399f5240a421c902109f213945374e298cea20540158183072d24de03286bb040e1d5c1c7838d07d24da406c48ff83c23fbc1c19001050e403c07981df039607ac13088ff0e1a1d5c49b829f203226ae81789658d5e1de49c449378706400407981df050e403c0f081eb04c223fc38686af1fde100c0e58a491b0a19e449b8ff9061a36041f187e3067124de1c482f920320c3c6c04935838a0c3417848ff838a07847f78403205203cc104902b25361aa415182cd1b22361447a879310f2219446d8d9503e22074186902d26663fe21c1c1cb07060db445f870d11fe0a02480c8db138623d416548ff81e608d47ea80a7111907a600981e890f721ec0074383917e0e0c7fc80f3046a3f54446870d01e6093481382351faa07847f781cb014e09f43ab82870712403c81490190ed60a7c1ff8d911b0a10b43cb438381e608d47ea88bf0706223245fc1e11fde03cc126902720521dac11a8fd520561e441518d90911b07847f78fb301de0a845a7438381e608d47ea838306224064184888d205d22be45789b31235223620c884703420fe2327c1e11fde072c98a8d4c89771e446ad4383870603cc1269027046a3f5435381c5041207847f782f1269a0bbc32786570f3a3edc004902d009207d446d887920523ea44c8876b26d90e0e079824d204e08d47ea86a7038a08240f08fef120221f446e838320320a7c18881f0870703cc10482351faa0934813890110fa237447f8879113207141c183090976000400380b11f510e0e07982351faa23fc43c888d27060e0c8078fa9117e4d947db4919a6b6408245fc919115a03dc01b810f0746051c1fd8364911b03cc104824d204e23fc43c88f503c23fbc814876b059d1e6e40e83a489b31c3c30d43a7935627144c241e7886a1a2c2c3844a83c7072c94b40f3a6fe40b40f1900f26f2079c00a802d009a01247d490211f6e4d3c07940f5938623fa079c5870d1640040f08fef03963cf479c80f3074e0e941ff836d203203d44d880f71ff20c7417f40f583961e643ce8ff9063a0c0a079c5870d1610d448d8881115e24d44d68113022a112422587bd01e603d42f184e309b21e6c30389650f7f054432cc88d117d079e9bf902d03c6403c814881d0d0a38a47db81e11fde072c79d89370cae19649b881e720421a542c3803f204e1dac3908995110224d44d684490f7e1b4c9ca4937a6fe40b40f1900f205220743428e291f6e4dc48108587007e24dc2728fa8a737185427a49b18f7a044c9a889b0a733240c4d988e8a72f072c34a81e69c53078c807937f205a07840e5937103ce1a5481384b5205220747148797272e34bc71686d31cc54e5e9bc900110ca05741b54e29a05207847f7876b1c5234ac3698e5ca72b167c69353938fde34b29c8c1cb03cd4e3e35a86f0a71b019c2e844678872119a9c5c06b0ba14de69b89378a713211c3a8537983c23fbc0f1900f08064dfc8169029103a4de47d481cb20424e247db804903cd26be35786f2926f10d422587bd126e267c4d7538989ca00ec21a881d0d0a161c1d3844b2632246a9bcd02903c23fbc34a90270ed608b46958d211a5e21943cb41e3a6fe40b40f08fef26e2408434581e30d2a409c814876b1f5213e42728d55050e3f7c9bc93118e06071c04f84e52621078e9bf902d26e2408434584350396078c0f38287005a01247ef93791f5240a47db81c7013e1c0c272858704de112c47289c312614dfe9bf8fa920524dc481084f909ca36229c3c06504054e1644d89c511ed4e0e0f08fef03960a8c150902b1f66029c3ab538183c23fbc0e586690d760a0481580a705523eca9bfc6990396079c7d4902903c23fbc026902109f2139469282c316de06dc70a537d8d324dee0e581e2a6234c4413753799fbe07847f786f905364de40328fb2a6f33f7c0f08fef03961be414e82030d7640aa9bbc89901614c3e080932893333f7c10481e1046a09347ea86f9204e1a9c98781f0911322244cc53759386236a9b9c09f09ca4c4413853718396013434d81e6a61b1abc3784a4589aa02e246fc88111bd07a60e581e90d36408481481e11fde3ea427c84e5148a4c329b7c26d0e0623b44c0c65d111226029b6c72326d7135427292dd20414d9620b9364a6d3145c30d53678876019c28c86b908f909b6381826ca6cb05741b253638eb61d44423902ea6c33f7c7f786f905320cac80c535f91b6270c47a41fd8cf200ac0fe867900561fa49aec143067d4d5e47a82cea6a7072c34c87a303d2005418153338f461f1a993cfa9013e09aa443c8dd138a239a0f0c8870466078298bc23303964c5c0f2865f0cc24cca98bc0110026080c334827c83c34c5c98f90210396078c99381e0a69b03dc17753498e0640a2482c8831209)) (q (ReplayFast.packedGroup 6 0x19e2143c75d050d104e21a858708910fd60e8801d06050fce0e886690cde081c00e830686ab074400d8023040e19ac183429983861a340eb42878dfa1c82135c09b016109a63ad86f084cf17a42e841e9a5d21bca0f0c03903861a0c0ed40f380d60812078c04b25b9002e07880f3001608e481381e91fbe071c10481e11fde40a47d487030ed6027c13788e510f24d5a078c0f3001608e48138235200207a47ef820901e20c24135828704d2099c8148fa90cfa0a641aa8911122621f4441899313121c8c36e84d509ca11fc48c429983d23f7c0f080f126c23fe41348375201e0db47f7829d20560a6480c80f3001608e4813823520021fbc816902f1052104c423886f035a0fda134c28703d23f7c0f08fef0532406413580f3001608e41348dff126e382a134c1e903c209a41d68290850f07840f480f126c23fe47ef8fef05324064135830905363ecc14e902b01e609a40ee800b0472409c0e3828706da40a47d487030cfa027c13888e511d221e4440899112061c8c178934d0f3a3edc9b5902c84d307a47ef934901e6002c11a900103c23fbc1f99019080209a480788ff1aa50fce134900f01e6002c11c902703d23f7c0e381e11fde072c6a6829d053609ac8158fb307e60a1c1b690291f5219f49b992d887e710446a943a99366261a078c00b03d23f7c0f08fef039603c2135c00b03c23fbc0798239204e1dac8144183830a060c015426983c23fbc079800b046a4004201839f03d23f7c0e58d5304d23fe41ba8d5107260f8c0788d4c84d307847f781e91fbe09a480c82991a9909a600581e91fbe07847f781cb1a9a0cac078c29d053640ac7d986bb00ca081a005c0f3041207a47ef8fd503c21be4005824d204e1a9c078826910f226444c18fef20523ea43b5867d26221b64391902108fe13549ad40f183d24d247ef400b83d2078437c8fd51fbe071c07982092002002c0788ff9061a07c446e887d11ce07a47ef887707e503c6005900103d2078437c8fd51fbe071c079820901e2406418781f111ba21f44738fa92052027c381826e81e303c425d4269838e236c47281f3000e09ba078c00b200207a40f086f91faa3f7c0e380f304123fbc078902b0e0a09a40f881f326160c240038fb304de2394473887910fa23d44ce88bf07f6100c807838103424a6c1fa88350e7909a60f48fdf20561c140e388dd10fa239c4bd40f181e6002c0f0826103d21be47ea8fdf038e082435780f1061207c446d88dd10f221f447a88e7264e0db4446830901e607740f481e10df208247f781cb04d60a1c6c2801d059a0f9c182875b0c9d03c60f081e90df23f7c0e380f1264e0ea41348998875307a40f086f91fbe071c07883a883db271444d40f181e60784130900103d21be41048fef11ca21e447a80f1201e100c16540f183960e043cc83008017078480081e90df23f547ef81c71fde194432a84bb08320c2418681ed1ff2266447288e711d221e443e888111ea237443f88bf0806403c0058fa901e2040404f800f006e3eda4ccc1e91fbe071c4bdc87704dd22fe07981e903c21be410482cb1fdd10660f48fdf083221de04f8fa8883303cc25d81dd1faa1aa4815865103d2078437c8fdf038e082420c826f1ff22394473887910fa23d446e81ef00a201647d9826b10ee4062135c26b03d2078437c80f304123fbc0e58a491b0200ac17b8287059521de0f481e10df23f7c0e380f30412194413788e510f223d48008fef08020b2a3ccc66f135510660f481e10df23f547ef81c701e6082432886530d4e09bc81388e711d2093443e888120022374481830d268207ba1f9c1e91fbe071c1d4d34904dd0bfe47488df2615002e81480f303d2078437c8fd51fbe08247f781cb05fe0c0c1b683a907021e643d19019205a1a1400586a7204e09348008401061e37aa005c1c703e6002c9b7426b8132008c0f481e10df23f547ef81c701e6072c52388772002093481386a704d640a4381867d04de2664474830911020c0c4bd87990cb909ae7ea80f310ee400412690270d4e12ec0ef8099004e07a40f086f91fbe071c10481cb1ff20fcc80783751b0609ac0c292e111ce23a41cd866b10fa220440688dd120607cc00482f50f3a1f1c81643f381e6093481381e903c21be47ea8fdf038e3fbc81488bf0e061dac4cc8d9106120c443cb90190832211c1d683f290ef03cc04c81e903c21be47ea8fdf038e082443b8ff9061a40a4381826f11ce23a443e888111ba240c0f881ef0ca64d0243bc0f30976077c04c802303d2078437c8fd51fbe071c1048fef039638a479c900f08063cec17f8305061219ac0f888db11ba21e443e88f511ce21dc137870520553cee807809903d2078437c8fdf038e0db49954f3981e6026401181e903c21be47ea8fdf038e08240e590290e0609bc473887d11ba07c4184830f05fe0e0480c4e2981e612ec0ef809903d2078437c8fd51fbe071c7f786510d3e1aa4137902b11ca21e447a8877201e223471483a90702361420090189c5307847f78e2908020a1c80c4e299b0a23fe213902e90ef008c0f48fdf01e608240f08fef03960e7c2018d85059a1d6c43b8d8305fe0c141b8866f20320f9c3a84877804e008c0c292df07320f8c1f283030c9f19bc3a844bb83d2078437c8d4c870721dc007428787f640bc0d0884707ed) (q (ReplayFast.packedGroup 6 0x73448e531785064c5a961c5ed258505f631b817c834b18dc0d2543f88e61742a1ec5370e3649eaa1dc1930c06140aa1cc01d02454a662ef862902a24f0494c47bf8bbe1efc9505437898e13d23dfc7bf12e94ee609393b8a83303a404a53c782560c6a497c57d0f8624ba96ec7e525b94d063e187c12701269640388be82971b4c0a549718c6611c42e84941922e231245ec3e902820cea45cc631278d166634a86f2892f18a49a0897112da25cc4dd89bf117240b20a5c57d00e217941a9814b0b6216b40a888bb117a26944b98941137e125c3fc843f0f5a1662816c5e506a601c436994188c7f18a431f4a47867220824dec1272059052e2be85e506a61b4c52387f70b5e26f44df89a512e6250445e8497029610fc084859a948f17941a980710da6054452387f6a86b18bc0938194a8673fe4206543182124ed2461c5a5118550be7fc8406a85b248c205480b9016202433c542b8c3220c249fc9bb127d50a69e0814aa83350640a853f18c5a4fc2a13c5271ae54fc640293f0a84b1fdc4da89d193a618b44e88838920726cc48152e1a5c2508e2d285a3256550862c185d0a7574eac280541f8c6a1d2442788530fce0fc2a0ec5dd100a0f6c970541b8fb21fda45fc63707de22fa067c6370e92033c42785cb2791162e2bb858aa7df18bc9f748c38c5e1034491892713a626ec46189b9032a50662d887f6a82f058c7f854159186274c4da87f6910b003c4b38884a78b18bc9e25313839e4c4aa09c127029d16762be859ca53b18bc1ef929c949318d4524541184623f327ecc62f07ba4a724abc97312ad2d1e8198fcb04223f624a2c9d31289054e1648b468297054c2d2814aa81f218c9ee540d9212248aa05c14f277e249a9d9c57d27653cfe2be8f3e934726944d1492f88a61662479c92f11e55026496840ca80f1534963502d90061f54a0049c98c5e40b219cc339139150161e08127081240ac9875403a6222492a00c3db256718b495953f98bca4fe29f5d3eb0fe94cce3169332a7ff18dc0a0818103494ff6263861aa7f71b3424953d38c5218843fe93d2a7f3053c52387f48673272c4db4337866e173c19c53f7824e22da959d2b303294f563f3863510ba4f529fac5770f6e16329f9c3a1081129261f58a48a7e31f541e19332a7df0654815840ca7db144c06a53eb8dbe26da96cc6290bba188496c53318afa4cc248bc9cb122d24264e98908a7d326dc3fa53e7a6c626d24adc9d312b616ca9d7c7e10fca19e2995c3c726564eba9f2d36b08194f8e1d88396a7c318149a4459d8bd616729efc7ad0fe94f7631885630bda192a9edc7650fed4cae46183a1265524b6497892ca6d325c41d09368a7b327644a4c9a512914f5e2b084f4a7ab201c42843d58c521f6440283d527a720e49b2863ea7a317849e7c6cd0fed4dfe31683e126fd18ee2ed85390c754f362c0861aa7971ad437953c98aaa14829e3c55d0c954e76491892b13a625cc4618971273a06529e2d341024e25d40ca88cd925e2332485c9bb12154f0e0a793c192da4efe4dd88b8a77b20341d8882ca05b40b40ca5369a6d210229ddc9231256274c4b988c312e206542fd863e9ff33fe44e849ad936626b29b7c62902e218f44b489d3024e0f5c9b75379a6f2230a9dcc5df0c5205c49d28194a76f204440786789197232c9b4840aa76b15f42ce53b3889a16629d8c549257d4ebe098930ea75b1884314892312d2271c20586410eda208a9d5c4bd09ed4ea62be8598a74f25cc4b853a5a572053a9d1c127261d4e862b884f4812f11d42e84095812a004404b539f868e10329cec5a50c7d4e56163840ca707200c1d08820a7031d043a28678a6ff1ccc41d52e18c5a4b829bcc9d312d14dbe4618194a5c318fc4b489d31186274497049538c5a254a45bc5d90aee22da9b6d2a108124dae4b8936992e624aa9b2c96926c7274c4e853618c5a1f7c1e48838a69f25a495053498c5a1f7c1ef8838a683177c31f533390722744995c9d3124610224a9c6211faa254c4e485a3139625ac31f411b8236045c015532788e212e298ad2cd10414c464e589c8a61f18bc1e0817103294bd62bb85d50b1a275696792a092a718b43fe8fd5107227244e589d4916f16340a78953139622da970c1950b6220e296ec6af109d4b66410863f259b4b344e4529b92e6232a94bc97112e626fa816c4092057230c7fcc9d312453f7e09c87e706753f563fe882083b301040ec4fb78bd2166a79fc44d0b353cf61a885e502a13cee03a88db91b6270c4474f398d7e1af42e84e298e1a1d42524c813117f1f9c42840f3839a1afc0794673839a0d8c19485d10d7e22fa082c66f0ce60414182427f839e09fc97e827c948f26fc4d5c9731179267607a88ce93331a5c2cb87ce83b71a44378400583860bbc00281da9313165c3e5489b861e1aa444d40ab8156186a4c3c78705c525ee35a823f0de124e60e8930e926f1c1415a80a104dd247635a823f270d24662dc85bb25e9244e4cf891c92230284156826e91ff1e0420e82e891cf06841f848e59162267c46a48bf80d6080a450c0070161226e0e1820d057207c2446c15d0245220e418881d1abd112e21a84e5089522064b388a1016121f60e887a9060521e64b3893890ef4dd446747998386076a37cc4730971193e1088fd489770f6c65f44198d62) (ReplayFast.packedGroup 6 0x65aa90c17107b62014970551f8faa1fd2a8ec6e50dd619e2a8dc85d100e0ed4416551992ba21e4223551780264cfaa8ac813072d26ae4d58150aa274cb4223551186a61b3c3fc5509aa12354aa87c3e7276e2142a5ec171297954360f280110405542e38d8d54aa1306dc59f55078e9a1d2c33c550588fa1742a81c7350ee554064018606a9ff21fc4df54fd887e13daa7dc691255653e633587c6a9ef132c27b54f5919a2702a79d3a70c7d53c63d087c6a9df204c42b54ed8b9612e2a75c4710a3553a69da859b0f5a10fca1d54e792ce24fca1d54e5939a4e9c32054e38c2e13d2a70c69708c9537e2359372a9bb18742ea8533088251c2a6dc0cd005553660328206a9af52e441852bf8a8e4afaa6ac3eb10ad534e9bc863ca9a30be43d554cf8b7217340b454cd8d36119aa65c94912dd53262949372a98f02f416080eea98b0f4c0b89440a9871cc428385050b5e180c0c949a590b62692a60c615106152fe3578752a7d74fac2c654bd87b650d2977c47b25dd4f6628093d9106d52ee0a087e707de0ceaa5cc61509ed52de0fc87e90d8152d6023808ea9671f9c1f78856a963016c04754af87da52b64098850a9572524464409780c6025aa54c80b0c35529e399883aa94b16c43fa54a3808e13e2a50c4c90cf1527e4a293630a0218063008836a93b181431653e181ae4d8c94ed3e12539526e2f3864aa93313343a1851aa92f1d0c33c54958dfa19f436c872312ef25dc4c2549383020692a48c0a7262551f61ef947d2691523e402948d8faa18b2a18c7ad2861522e96a851709a5506e1a5941aa91311c428e5487888251daa42c4cb09e5520e095834b02a152063ea93d2927b24f44c2547f808e118209ec143027951f64ed947ba5360662a3cc0d712d218faa3bc61d0f6e4a84967d2cf0b1151d69b2863ea8e7162c36f896b0c7d26064c082caa8e3162c36f896b0c79222e44589a6a8df04ec015546d8faa51ae3fe862ca8d3177c32154678d2e118aa32c4c70a351f3e39a85068f931f3c33187c8a7d317643db86250b1a22dc36f85b127d1518e40283d32565518625f8502a8bf1a0c949545d8c7a4b3c2c6545ba5aa1d4aa2cc3790c0d515e442895ca8ab216c5245453890e256aa28c69308c54d760fb935ca87750ec3f853bb92ce4eeca0f843f0f5a167aa27c875149151361c188aca8971edc9534981930223f296dc04d25b550769df941ca893201c4285447a52e190aa1dc5ad0925507e36687f8a83b25b432153e381ae25a432153c9901a4f8a9ddc93f12ce1b3424985ad0fed4eae3a4939d900e213a9b9c4bf0a014dbe0258462a69b131c28e531b8ffa4dfa981c69308bd4c06007889ca5eb235c976d3350175042e018810b00ea21ee43d8890a56b11c425849d38086011c2cd49cb828601842e849c5889a13e209ec13d0055270e31593aa937b4c0437b49bb8c5650ea4dcc68726e5253e21a894e819f033ca0f49b38c524eea4d0c62927390e1e0e78386933f05c44de499b82e250724c9c5df26dd263e30e92f487ab17741ea498d87b64ad24bfc6332791076634781d8850f19f41434911838a2442225c687089525f610a92ec92f307249a64973843a4c0a136c1c704d920e60e1931a832f18bc0cb41ef838a07ba321c6290c850bce0e482f285e3072417842f583920bd2177c1c905dd07ce0e281f283e307140f8426f838e09ba138c1c704e1111e21a8446889310d4224458f8aee163a0ebc1c303ad140e31585028b1b15dc2c645898aee1622320c6290c8118b63168838833718bc0cd41938c5e064a0ccc62f033120ee316883a906f18b441b45098c561422283c62b0a0d140631585008a0b18ac28241d58386075243fc97310fd003e4d9800e912726cc449493d938a24f243dc9c510f524ce4e2893291a327144684977938a264a2d9c9bb0b65259e4dd89b89183272c46049439396250a383c9d30e0d181e4e98606922b274c48a48ef93a623ba490c9211341258e490898c9277248449d417392ce05ca4a8c96712a122a64b388a8912b259c44a48b1933e22c24afc9c312bd11be4e1846e8707270c1c149619386266a452c9c311491c1e4c787068cbb25f432e495f92ee19724aec97f0cb924f64bc865c8c0f258430348c192c6181a2d9c95d0b6521fe4af85b288df24f42374173918205ca007c87f001d51163ea9401900a05c4a0054438d4e07d60e281f48c7718a431d54418262065631781948c7b18a431e53b38bd24eca41ec62d10794a9e3ec92a6a54b18bc95252dd8c6a4b727dbc57d1f6d079e01f81e6926f071c49b5387839a4e1a984c69926114ca60e89328a7ff1aec97352c58c6a4b12965c63325954af60e892bc8eaf073c3ab445f8872117a232c43908c91eae2c087aa820f160c08341e583960792102c1cd0409081e0e6820684f3073c13c464b8c62192a101c1cd040508060e6820083ff07340ff459f8afa167a2cdc57d0b35134e21e84d288c310e423044638872118a28ec6330a3911f621d847c8503073c140427b839e09ea13ec1cf04f9147e319851e8a3718cc28d45218c661482291c6330a45215e31a8856909f18d442748538c6a214a7e2c00b1f890c160e88304860f0744183430383a20c0a180c1d106014a560e8929490a318d442848558c6a21521f4c3e927fd4f561f393d4923b)))) (q (q (ReplayFast.packedGroup 6 0x4efc5408151288e10da1afc2db03761c5c237835906be1e56a268c3e85b70b6c1af8795187206ec38b94310c4211bc1ac87d90bba04341a1863f1e7e25a44b5896d185e035c4a189670bd21fd43d693b318621c6c29b95a50c0613a421f93a88f2b10b4086858503761c5c314846f0bba0d643ec8131068650c4310863f12da4efc0a8896901ae242418c8a81086e0eec16d94c514be16ec2f488511026382c79f8e0085b706ec38b94310c4211bc1ac842d0bba04342c2835f06860b7416d87950c7a55741a1846f03761c5ca1885dd06b218841af810d0b0a10b416e82db0f2a18f44b480d70262531461583e51026214c3a48c1918660f74ab0c0c303311e563ca95a118611e5629281310fb21774314863f12d225b406b890912ce4efc18c87f71502054436184370f2a0f743a48d890a52362a16dc5dd2ac20b6caae863e85b7281450482db186614b46178aef2ae31134ac3556182621f642ee86290c7a25b44b387f50f5a4eccaae8a05141230bc16d8c3308d616cc7cb856115dd55763ec813112d2242418c896d277e035c2ee86290b0a297c5408151298a16ec21b83bb07ba21444098d8285b7151c16d5431a862555e0db8b7aa86350c40dd871708de0d64a26950b836e2df2a26c1310fb217741ef956127c34f8431f544787ba365a21bc031286a06642ff816f02da014c2d98113086e5132a18c807085a0ed4417435986b225729e7c6210c3e38ea52fc967277e297a79fc5dd0a72511c9e74a5b8bd24ecc79f87ad0212296a18cc1c503920c629f3d50b1abd4a76ab8896a98ff37f43ea93d307c23602541c6210c792a062f2814e94bf17949539431029d296e3ec955c8fa71f1c34b859a8f7f1fd49f388368e57202ca784717836e2dd2275c4cf00550f562f48f3e821b06ec0868e4b06b237d472b83d51cb206ac3e48417085a33243db925907ba363a262c80310410436086846f836e2de216dc749098e1e5428d86e30dd2172ca95410d94b60f541a18c7f0e2e0d646fd812b0fb22a04541861d0aee1f4c2ef86290412569c95087bf0f621ee44b4896b12da01bc4a2895b1286259c9df805728364f3c0a786c51c5a04342c38b7b00ea042c16d888f12be11bc262872b0a62141405e809b2aae13ac71d4a5b8e2e31fc1ac87b72b4e25760db8b668faf177c31f47d38fa61c5e0db8b728bfb14cc31085df0c524a640a78031090e12344ad85fd0af613a438b895d26a2044a3e9cc7f0bbe0d641a182090c3a4a844b5896d0dbe4c444b3929d0f6e512c3fa85890b1a1fe452d8a5f0b621f4c3eb810d2b5a12242469298ab5b1a0436c8983130a257c4998801088e1c5c40f529da54225b44b3896926c6035c2bb8c7f0bbe18a41ea8359068637ec72f87d90256506c4ad95b12b5a16ec0d58ccf298a4a747078e672b5f204c1f2886110a156b623486c30c3a56b471684852b5d56c672f861d2b6238b42b38b7aab631494ad7c487253156b625c806f0f7d56ae36c953792c6236263fc3d503760d7c1ac8343187630dc61a8c29187a31fc3ec87b72a6e1fd2ad2cfd91831568629285290a6630cc61787490dda1e521eac35f03760f541ac8c29186e568461581ab17da54a461a5463900a27421eac1bb06be0d641ea95a10356382442e946287ab0d641ea8df91c9e56840d58e0d2a523332a98d53128810f561ac83d51be656943d681ab198e4a9c4da80d72b42531470355a583560f5466383d506b237cc09595a12a36381ca228e5287ab0d6430e95a50f5a0f54ad081ab2a3637a465d899b1bf90f56ad287ad2a360f52ad4c479019a14721ead5a90c3a0f54950896901ae4d8c94e95a1035632f2ad4d5a103563844a948cd0ab4b5694ad3d537254d331666185291989569630e83592b4206ac6f48cbb133621746fe55a38cde1f2aac3c0892b0d56861d5842d2b3f2034417559d8db2566e03a9599912a262a2b7c5130add565e25f8504ab2b1eb49fc5593901a0e5aa37c13f28dd564678d87351bb553fea7f87f6ab1f1c6c4018822aa87030c6c9419baa86066aac6c17107a64e9609893a52881562e3668c38ab13234c44e55878dda159c25a55858f6e392a0a2c0ff0289560e33587caab030044a1c557f80921a64997557d8026008c09153f78c3a4fdaa31ccc902e2518a63fc5dd18fd55ee09393a5286931263988c48aaf317e431f4c7f8bae179463f55778d661ac42e855758c3a1632ab9c6990f9555c64a184ecaadf1a4441954639992396c7048e571bea30dc09387d528c527464e8863c916f16c445b556d8256053aab5c7f5252e18f2ab4c5e512ce4efc3fb85b1029d559e409955510a21e9c94a55658f464a52ab1c01304f955862fd85f92565557e13a8678aabb04ac9fc555b88e2153425c5559878e04c44d98408aaaf156c077555582f65452aa9c45502423edaaa8c8890e45553e2ae939b105d27464e88968aa9b1edc3fa52b187c21ccc9589434aa974c4446255498e6620f2aa3c0a7005555162898570aa8752ac28353e1a7c225a2aa0c5470a3d21761da885d2a7f201c417553d887a186aa9dc6d90752246aa9cc35905ba10c2a9bd297254154d621f84f2aa67187431e5531a6f24a82958d2b1107954be2e781a4aa5b0f64a53552ba76e213aa94d2a12a4f0f4c0b8896901ae5102a92c711015a09f2a91c17107ae) (ReplayFast.packedGroup 6 0x197203cc079000201ea3f9c7f30b461fe2517c1712a0128b65168a2f00555ad608e93b4ab471984ad156b38a9e52229ecc7d5100a1cc49ec56218fce1f8418155e5842e5792ac7c6272b1d553e431954ea90f176ca4355118bca5442a3ec13128f9507e2ed941e9d2f3a5cb104eff9de63bfaaeec5312bb95ac6348930cab77010cadd545d8c3a5172ae0c6832b8151de2ea9476a8371794a0d54838bca520ab39c6972ce55abe3fe9360ab670114ad94279814e09e20ecc1c303b1112e01d844a8f4f1e9c337866b0ea61ea442b54718baa1874a3856ad8bce166a497c5e9125d5aae40283c329194f6e45a93bf0cb24d8c49389c1107a4f6c20652e18ffa0f3c97056a99196065a275c5210a3e11e427556a78c7614e44b789a30eed099e2be8266ad4b14b423585008b53035c3178803261e05c42d48606ad4715f4b50c61b291702a4a45449f80c2127c23e5693887219d43329692ad3f12fc55d569d8742563ab4bc5230ad12a1621c843b0cda19942f4969694e729cc3db8a84ad3710e421e856109e55a662f393a88acb10e421d866d0cca17b42b29697896212cc04486f0a0671edc9444b47a0662d1c10e822921fd5a5621c86750cca17acb49c7c727515a0693891c10ec249ca954c6650cea19c433692a8acfb156c27955bf848e07928b3c619105d40ce8199167041e44b2adec61f2b7d3f5eade8ad29f7b159cb40497d9f7a59f44be90fb04423f5ab48c3db0c5a5a3e2d88194871b0e3430d568d8c6a15fc21d967b8fce59eab45c43d0afe5a260bd880d0c355a1e2a38439087a13c2ae2c5eb2b895a164038635087a15fcb41c1750c354a7630f8529097e4a74a995681887210ec04385f1096559fe21c843d09ed59f67de8ff12212083c89f567b82721742b3cc141067d2b0e5618ab708822b42b3bc351150159d606584cf0a394ad62a692b4ace7165c2324b45968a030c59e4a578bf218149e24a5594aa295c33c550d8d6a08cc34a950cace307440e7839aacdf1eac33c566d8e2619e24b9c1c512e559ae02f808cacd310347fc883caccf26cc20656658c3e548212cc2591a19598e07080d4acc31ad4100565f87f20e5ab2ec6b506420802b2dc1712869596629695d0acaf1a54127804503c9590e1219642acab235c99a826aaca7235c44a8072aca301d4b27c89511ad59362578090ac9700e404d964991021e62b23c03b04d5591659083c11731590e35a805f04095906381826e9d2f18dc6728e9707c20f6466b4e978c6a18dc67983d71d2d2676177899d0f3158fe35d8200ac7301940ff4ce599ca58e2b1ec6fd0e4558e631a86372c7236d4b1dc3cf196558e631a863707820f0c65c52ad89fe4ab2b1bc05f040558d602f81feac67017c35a82029a2b1ccc3988d14ac63346439c8d3cac5f014c03a562d80a601cab15c8d32bed58a623f8568ac4f21dcb02545986ee5162b12c0f505e1220644088d6ac471874a9056218c6a18dc6d18cb507b63712b0fc0552c01587611e961b80be586635d8202ac2f0c3c0f856158562028413756138c6a18dc1fb4ce58c6a18dc1e683cb077e3392b08c05503e9583e24886d8ac1b18cc31a8754ac171c1413756098eca581e35086d8ac0b016415d9600ac07237c0f956018d5207caafec70d2bf957fe0538756aa671754a9954d38c3e534aafec6bb0eb157ee5978529165957e635d9386abef00e40ea4315814e019406c4313862a16c418955f59fe240cc3b09030a65b00ec223932d016557ce0199292abe301ac032851cabdf1a24af5931d0e4557b635086832b5657ae01c9292abd312949ad55e580b25792af3c2cf270a02d2af2c6a705420b3c9af81f2abc719343288722abc301d444bc93b112d577e04f829704dd3c4639c883a957711ac296850295732aec55c802a9dff3bfc77c852d1e213bce29b8ef2abbb14ac2978ef69de714c429c8ef29dff14a42998efeabb71d1c23b851aabb3131c2a395d788ae13c2aeac4ab0d26011c23255d38bb614b431e4a838bb62a0aae8c5db0c85527e2ed846b0a5a1ce4321949f12d154b6402952cab9f01941ac55cd8b4216bc31e93790329539e2f086cd29cd572e29887312b9220dc2d185ad0c7a532c28055c993b2276c4a493a70a02168431e55c7808e1a4c25584628f7f1f543df55c5823a166a7e3d5c5221e43ec10c8fc6ab8b571410682251fad5716801820f229d570e4d1896ea1e711fc3774fcf8d2e20ca695cd2b0d9a348a7decfbd0446085c1178fba9f7b3ef411482111f9d3ef68798fbcab8308440eb55bf8bba14dcab5419d833a029406855bd95aa1b3455755bb82b60232adcc01f00424eba823c03d008200e48234ac5958a56e45588537155556e629c8533157d2b165698aaf0a5e2b12a2ec5d528b956de2a2864aab6b55bc3784367821a0d9a16dc2db06cd56861e995a084f71c3413d50f3843a43caad9c247264156c66c0834b1831536635d94d8ab5b1ac43f555a78bba18fa282c5050bee18f2ad2c10907a956861e88caeaab71bb4aad555d8c3e18f2a23c61f0a6e18f216dc2db035650c60db8b0a8f1f1e5c289878e927b24f436c4a87809201342cd446f8cda19c43a9435f8cc21d4a1acc2070fca1aec42b42db83761c5c314810d0b0a0d0c23785dd06b21f6409894310c420b6c1af944d0c7e2a1c4b4896d01ae)) (q (ReplayFast.packedGroup 6 0x4c49fc471d82120d2c2f2958d1c110eceb82819107661c5a229d66518550ece1d9837287c7032ca6d43b3add625a44b6936312ce0ecc4cd83e31bf65c2c42e87ad08a50f8e2ee81092dd625b49df941306a60eac1f181b72dd625a49b197130faa5bb41f0871d10ca54e4687471dadd61c74b89499b8766177408496eb12da4efca0983530686266c1d585dd1a3e0b74b848c7e933749640db85dd133549660db97128767177408496eb12da4efca098353068625a406b812724b20ecc218d4451bd10ece6f48d1f1bfa596c16e88610776353c1d98430a4b35bac093896926c649643ea96ed288a0f846c152598bba0424b75896d277e504c1a9925910c20f9c0c59539036e2c9292cd6eb12d2035cb8b524fa7f21eb4b854dad8d324e422bcc57907b60f846d645798af23ad22fec5fd1c113e8699896f080f70c5c18d82f50d5a01ea7cbc4790a4506460c887168fa71f54a0046c78c6611c413346298fa64ed22fec3d71b1d15ee0fb802a8af30f5c6f14191a8620644b8283731f4206dc2ee834b2dd625b49df9413290600c44b392a70f5a506c33f87d9026225a406b861f27c218a42fe86c7090e256c2bb85790af626c2363d4c50d8e3a74b858f0c8d8f546c5dc45fdadd625b44b392a7283619fc1a587d9026225a4484831901ae53149df896b1286187c2ee93e128961ebc7cb8a5f0b76493c36389eb0bf9493e70095af1c5d3e86b75896d12ce4a9c3d69331036e1774b75896d12ce4a9c4b480d7298a187c9f08f970f5a3e84733970b1c213e863d6951b16f53e5e4b3944b16e525761f292c49183187c31f44978bba187c31f896901ae53145784191a86206441b9c1b715dd06460db970512ba5bac4b480d712d60dcc30f819111825c541d583e316da125c592925916f523060938fa116d251145be4191aa1e187c31484d507ce21843f3885110aa1fec3a4856b01aa3e5c92790c90322230425f8b70aa1f14cc5b64fa1ae1e17745be899b8faa20de7d093d288a756c46fe4373a86206dc1b943a387b620da1b9c61f16ce0dcc9988fb70872114cb7c83a32a1e187c4cd550f90361f1ca8785dd0c7e25a49b18c3f2a4251b41f08c1a87475bac4b480d72e2a5bac4b480d70f5a11fc40d87c72a1e5c5cb75896b262225a406b861f07455c5e708965b07ae365aa87c7e30cee19ac430950eadf30eac26bc17b03190dce5b384d706e65be4b8b499b95e22c044cd93d516055c5e30f8c3d18564f544cd8c3eadf32c041d588652b3d434e17c87ca86e70dcc61596f918690dceb878c3f06e630d226bd6eb12d2035c5b384d721a65c56b8a94bd16d15c565be93d516f549664329538a1a75bac4b493632e261f54b768fa187c22d3a38ec96926c61f54b7683e11b29135eb75896901ae11fc38e84d70f6e381cb2d83d71b19135e40d87c92dd625ac988896901ae187c26b8b7d074752f41d144d7add625ac4b4861f0c520f9c43087e71f42496442888550ff61d2406a90d32a12064416b84d70c0e475c25f82a51ba51c76b88836d2dd625ac988847f0c3e5c4c1d1c7fd0e3a0e8ab89d70f16f95c463db8b728747177430f83a2ae1f218452455b18bba1f54b7687f507c256c2a9dc7b71be5523e1ec89d08e3b1c7440f4fd58c6a21841f28813258a5bfc30d88af8e821d242694373915e521c1b948378faa5234a3696ed100a3142221c3db291d0dce30f85dd0c7e25ac988896926c618a43db947728da1ff47ea844309ae0dcc1d1c96d12ce25ac988896926c61f543fe8fd50fea1fc441b83a306a61a84a9d53df86864f7a457c7b7115d5c361f294acae1721949de570990c20f942185707ab9a124a457c7fd0bba187c314863f28ee5be496c896b088a1b7c26b93f502da0e8c457810eae0b5b9470e5703847a197602f809089af4c4436f86270bae1edc2c484d70cb94b3e2998441259e18f2b80c6990f8d5bfe31a881325fa0e62b7ec7b71c995be631385dd0c7e15dca3b87b72df15bee2b9851aadf325ac98889690c5e189c0b888030c0e135e26b881eadef0d2ca0956f580be081ab79d4f10f8e0be41cb56f1a6b6167a5dac53317695ad62f596b4addf17940a887f700de1b0c13056ed94ae18b2b75c61f0fad518e1ed9462add3504cb73d3c10fad5b960db8b7686730ce43f956e386a230ba604c2c7181150060939400adc30e84a0256df8e6a5b744458772acd30b1c3ea8733079a59a204bc4cf012e0342b6ec7352b2d5b6ea01840aadb3004400980d0adaf17b42a59326918705c41e088c32da15b56a558502ada70b24686540da81a0c5ab66c0d726c65b329d2c3cf1392181499953498256053c9d288b50c0a4d8c9a456d182e20f049f756cf8232048401556cd879e5b2ea46860528695b2691e864924595b1e1e081272cb64ae479e56c5a42e192490253d981ae4d8c0cb86052919477e2f283510fed476e27291b6a2ff12fc23593d8a2ef1b8c37493b686f738843db8e1886eb0dec8bf91df06ea48821bdc37b22f60dbc8bb437b86f60dc48ed56c3ab8a17aca3396b4ad8311e42b456bfa0b6137c8cc56bd82f2133c05756bb83a2073419e56b98b821604b5bc3050679540690d90e10b0e48028f1c47500d9461e1e783c319792f3625c84b30d26119a482d18723c60dd491847f98a6e14ac5e6465d8aee188c460407b920a) (q (ReplayFast.packedGroup 6 0x1dfcbc1c7e707d653babc0c5eb023a5b0c4e9977e92ab17844aa577f82720d740b4577d876e5c92067c859019d5de640388592ef15dee1f5935d24b15de61f88850a807392c3db8e58880f500c20357778272022c1ae92d2aeeb05ec1d8818caee717f4bb8c1b116e94f6e2f08623088216243f784928bfb0cbc9ed85fcaedf030c576576d91be2272bb5c3b125815da63d687f0a87717b42a5864a92ab16244aa86df25e626dca1d52f9a5f21fd2613c3cf184d5d9e40996ff07325d9638884d2aebf4b7c30d573f81ae4a92b62c3cf28d94f9e4b394a4984f0f2c61353db925246760dc8aee969751b41f08c1c92535cfc9ed96c52e7e5cbc9ed892916960d94baf973103720d440bd8127169e0f2c163840d124e4efcb3b81092ec60d449f382e723392d2eba383eb2ebe5cc40dc835102f6049c1e582c7081a249c9df967702122d2cbb1c3ad03192d2e5a582e723655d7eb989758925324a4b9f93db2d8b216c40983b1105d5616366941aa1671c3492b827d0afa55f40c64929ae5e0d44b9f817b024e42cc49483652d8a0eb40dc8b4f07960b1c2068927277e5612b88d71116f55b161a893e72d8a14d4ac6c1b916d94f9e26a93e6925342ccb9f93db10265cbc1a887e707d6215c39481b9169e0f2c163840d1252268cac68b6c96971c6c5a5575d8f6e3632859d3db2e5e5d741b2975906a2063c42f973b03725d7cba380c321655d862f393b4aebf5cec0dc8b70aebb4f6cbae973eadfb5bf472f575d9492217cbacc1b916ed5cb659887b716714f6ebae973f2e5a0ec4b97835102f6049c2f297590faa0f3c9ed9584969b06e45a6575dae5a5cbcb9f9759293a1eb49de81b910c62ddabadc863105d5cb6b96972eaeb306e45be572d83722dec5be89e72e595d5e1e58d96aeab0d2c6f55751aea2388aba9c27305215d46b65974f87c23612ba6c85f14915d2e405882eae7f5cfc0dc8b68ae931f549d2573fae5e5d24b9f54518f5a5142ba4c12706a25b44163974783722d3ab9fd72f06a2049ca02839f288a5cfc0dc8b7d2e4a2dda859c0d521655d16129836aae8707b4448573fae7e5d060dc8b7aa93b0d442f287d5079e52726dac3cf079636d2b9fd72f03725cf61a896e116d136be1e58daeae535ca4b2d573b90be1d242a897399232192ab9bc7e7109d5cd61eb8dc4ae671cd46de573190be4f72b97c1b916d55caeb938dfeae530f5c6de5727acb65c8e6ff92fd87ae361292bd2fd070d49363ec83490fe9230e16486cf118529d61a88967277e242ca0d92a72cee3cf418b831b0f3a03dc53a4df592e6015479d4ddd912a01d26a2cd451bba0b2468b4d4585860b1c6a24a7585ea4d0c4b94a2f8f6e20822fecc3714ea28bc2fe8df502f649346c787d9065e386c09392572b0b5c9cb3b5257878e22d49df80d71212249c0cc831b05421032926c3ad1ab1410640683b12e4529d661b85fd02f60cbc2f28e1b06a229d41d890412d4639540938d8f07960b1cb95840ca08317f41d8832f1c360d4409385e502f6396c1e796cb116a5ca253ac32f1c3629d409385e502f63964b968e5b07d61f9c524881329de363c1e588750c6a3964313877f0e9239040618199208223143e48e4b2b0a1b7c92b924d09ba1622b96c351024e179431787d5079e1ff431696cb13ae276c4da88b525361fd479e814f0f6e10dab95c927277e5ca60a7972782120632b65c0d726c65b2ab51c859149142ee3e18830a0831354b5190bb2172138482045fd8bfa3822b8ac54f258d563636685350ee917f62fe9715065e05c470d8c3706a2049ca02839f2b1a4fbcb928e55058e363ab92c8072e47216441756dd8a56030cb6e57218eae53d4b8fc1790c355c7604484b8ae2b0cbcb8a571b8c320632b8cc01d03ee050c9948340a9f3197ca7c5717827a536ab8ace1b1cb230dc704971386a25b82b85c60f0a455be6332866d0ddd5bd63db8e52a7d7175c9f556f180b60342b32d3631079533602694ccab930d2c6fd54258faa20141ed9424ab6b4b74ada55b180924e42a4ec7f5136a035c9b1949d286956be0808304ab1b382472d87d3186d559e0ff820100d23ce2aaec5e7276a519cb5655398ec2481aa7ac0ad0501536e23a826683fb074417b81fca8a34a9ca7a94c4a89716ec2de833ca803128ca2841e38d36078a9fcc5d727e94f860bd881307314d268ce92150ece481295cc50f0c354966aaa96ff03a200aa927c0490245483640e92848af716f42dd833d2d7615ea7eac6610cde1f1a3d0c7a110321984a784f2f80b60232517ca2f186d3c0e8ce920d0eca4852131c25b2dea098a197c1bb0e2d0cb6197832d0ba131fe8d192190eca484a2dbc5b70c3528be1a58df48e3b18bc51744978bae178478143df897e14a439c95c910790ece23a84b883230644b8283b307be31fc0c883b307be06dc084871d092d3ad6294955c98ff042438e83091d6a1e5238ec1312dd60d2c9e08a8087bf30dcb82819107661c7409887d9021217941a58c7f1faa0f7c7974fd586123ad2797d24f1e5d3ad61d5886107ca559a63fc3b306961794b8281910e3a042475a83df18fd3ad61a581310fb22a049fc88b50f5a035ca8d94c51d6531fe1a581311d6a531495c8a808e3b30dc08484d50e3a31fc0bd83ab06961794ac2857d1faa396c1efc3df269131fe3ec899b8696) (ReplayFast.packedGroup 6 0x15f4b7f96ce93031f9c409817b2ce21eb43db8b7313da61742be935d2dfe5b3c0c6485d90ba555a400c1b3036e2bbc0db9859130220045c38b93172e2e3c5bf951b0fb20d2cade4b938bba21745c48bc7298a14dca694b87b0b206dc4c0880127aa2e5c5e3861f0a6e264c5b1498197262f849ea951b28a22e1a400c1b71002260442e85dd1772549c5c44981900206dc2ee93d513022ee695086432af22f5c292853117722f4c26397ea93034f540b8896901ae50d41eb8b62900306dc42e8b968d9306445e146c587ce1f9c38d85370bba5ec44b789a312da259c4b5931112d2035c310812707f6544440f86050ff6200452b87ff0326215c39487710ee61b1436482a513016166c2d9858b0bb4efc4b38b2516e640b49d98b6cb0b71774bd8896901ae596c1eb81b7169d61660db8b68b0af131c2a194eab013131c417883309ea150cc045855898e151c27a58538c66576cc2758098c321854c04818caebf5764baf58518a8e131caed863308e25264c27844f257d613e33c92df279961362fd863c8a0b232406b894912d21412c25ce1514d229ac9eb84c9275d518e0db9725076e354a60dc5dd0faa20f4a318733183561263668e1cb07714e4c1d5847a04e44941079160ae671b34b5349c38bc23b8476c86cd08d6124c21f97331385611639c8dc0b08711dc2e843df8c3e0f7aadec7ad2b796106bb4882c9dcb030c60e4dbd9dca3b843ea92b11b793a3676f94451d19033e40380ceb07f5d3c7114e8f9dca5114747583d9d9a51147444db79d120f5c6db4a9fad362a7ac1dc52d1db560e60bd96709d9f504c9df896d140e4a847674eed98ba3bb43e98e90b06f30b41a98d20b06b00ccc19c689252553563f394d4b01313dcb39c04b2ce5314e0fb806c940f5bac2fe4a03b012314a43dc96901ae12669878e10825f0f040b88a03140e082429c95d112d225b406b893f261e065c2d7812f025a12642498c19006a02fc43d807298133024609583192564e9cae8582b8a7260aac17c9a1081555e629c8642937f26d4abc89beb05b38f4a6e8e528f2b5b343ca582b92d25742b73d57b282617ecb73535f859e4d7c0f754679242238a9dac59b28ce4ed269cc5fd1a7153cea79892ab053012499048e591ca1e62c13c34f06a22ff29bcd3792cb5608e2ee9822b04b04c41e38198809f17c408f804eb047248c4959579a6c64e9cabc582183a207341a054578bfa38d2222c44528ad607e70597fd1b056076161840cb0373604bfe8df6b03317eca7958179b06381c70592a126d65ff2c0ad5c30ee9604e1e083cf1d3960463768872b01f1f04a68580d842a587a3cac7951851602e06b930eb01325a49b196ab187d601e0fb91e2b00b1b3c1648774b00707440e78392b0033f3c23357ff809236b2b69d2a52da6231abfec3cb27295fee42c880710555fe621f84f8afef1a4c37857f58fce0faca77834127fe0e725a5cb4b18c5222e297846b01861cd4445534d8a924d32b76c7d507c25bb2bf9c5290186565a752c7e707d63a929c0cfd91b713a969c094ee9d374edc30d4e999d3214e42968ea49d333a642988e9aafe34ebc2e857ef8c2e4f5a3e7c46b0f9d5fb630b92d108b213cabf5c44d09e55cae4b480d72e554f1631093c4afd31e1c43a56e98c425ba2bf3ce8b288a3b5a4a0c94106fd55362eb954c92ab1edc4aa5579aaf25232bf2c4ff18f557065b182c717c126a6ae088772885257e1e3813127dd1ef64af89a8874f1ef41d386d8afc71894bf0c7b727054d0e2b084f8a65739b42ee97b112ea24b44b6896712d2242406b87d906920f1c098890d2f6e4a9418d87f7081a06643d7816d00b21a9c10b82a105ea4d0c0f94e6da65639b2b69c1270fb20f1c53a4e6d8bba5ec44ba892d12d64c444b4891501ae18840b883c107425b4a735ce6d07aa5f6c73557df898e5f762a484f4afb714e49dd57ab821255a2b69c803270616a4987837f032e102c1be88230f5e1c0409680a105365eac179415382a65b4c59a57d984e60e6abebc0bd032d5f563478798afa70b04205445580ca0342027c45513a62a1c02748cb91960652a6fc52729bd5ece2058aed95da0b1c57e56cd8bba0f3c3ea81272d9a295c959c9692f664acabe8c5dd2f615f3e31293f8af9b1134ae257cb8b7e186abe4c44d07aa5214b8b57c78c4a4e0abe2cc3d2f870d44abd57c186a25012bdfc7912baa13e2995c34926555ef60618e30af770b1c5bb57b982f6186abdac4572d315c5eaa997172d9d24363ec8131062e24349d3929b2f694f9e204892727ce26cabdbd24d136a26fc06b93a72f6b4a94bd9c5fb0c7d575e30a95d729e15ec6310863eaad71774ab5578594925e1443a4da187960f1c6d0488b8eea222c28357af84a61bdabd6c3cb058e4fbaa52c5a529495eae9cc826eaf530f04bd3c3cb1b655e963ec8349078e04c418d87f7081a57940cc53e78b4a4f9abd1d3670ba15e861e58d8092ab14d44aa579f8ffa4ccababc3cf2ead5e7661e93a31c1d5e6e1a4979986a230a2b7ad6c52de951862949460af2f17741a49558aee71d24bc145fd8bfa06d4bb9579587820f1c6f4579188825e42bc9c3a116d1255631184410d9a2552bc8c5d70c461622bc7d7670c355e363c082e8af1704740c6555b8116556aa1fc7e9287d5e262f596c32f0f274c0b4578590de))))) (q (q (q (ReplayFast.packedGroup 6 0x164353960312350e9e2ee97b706920f1c486879d026226cc206932b0fb218bc5c9863f2542190c2fd85f5254a231c4b3890b0b661fdc18d84850cfe1a9410b83a6972725a44b680d71212259cbd24a8faaf23b2a52dd51d09690f960c9819116ce06c41f281091bd637dc52d8a8f12da4efc52e8c2895e313e427a85972981296e5b381b1185206440c98b6703620f940848deb1bee5e642ee898514ba5b9c9df83cb12da190c2988ded170a36721f2c19116ce06c41b281930bba18e46f5979914b637dc1f28a8f172625ac4b683b70dbe259c0c6885d1002185c3d6843f09ea507c13e855b1cf10f9657c97990bba0f541f283b7031a185c27a85250c8625b4bed8dec87cb0f542c297990bba2bc41f28dfb12da5c4c7354af982f65d8a52dcdeb2f320d9431c8df715f22a3c52d8b932eea37a25c9c8750f92263490d4af987aa30a41a889851ac52bc6bd895791cf52a3e2ee863f254217ec621812706a25eb46cf4a5d824e59da52dc96901ae0f04b2d8c0c9337200c31097b1259a208a4c6d53b1bf509f630e8588832706442ee8639031e064c13e898d289a5e5cbdb839f0f5a5c944188615101a4f5c0e096b51ca654a4708498d84fa064c0c8818f16ce06c42b093d72d3613e4264898d1336296c1cf8a8f2ff61a5c52e4a8f9cde5f046224a5d831e37f4bbc8a5d275d296eb928dfc93375b34614498da7ae185c30a856109f20ec4bba97251062165c02581230202597a13ec19309aa06440c7827d289a0d4c0d8856127ae13e430a898d1c465fecbbc8697309526363ec83b12eea5c94418810918c61eb44cd41938322064c4c681b1187a30b49958c28931b2dec1a98865a6562d9a1a9c19116d509f60c88dea8327064431c818f028e07041a987d91bf60d4c3ec819304fa5c4c6f44353832615843ad85dd06a657247108dfb078e5e5cb73871d873e04242d34353824e13542ee862f2f620d4c4b4896d12ce4efc38e9713265637a238ed7551bd6386452d898c8b4f5fbc0c6427d8bba5ec44b486210fb2169c734871d097a4f5a0c9d69b0ac2049c2ee817b03261f6413e95c91cee36844d996e708121b1608483b5873e063213ec5612d36064c3ec817b0bba5ec441b8975021224b40c6839f1bd60d44bd0840883271d6c0bd836d0bba064c13e86c52b9237ec084818d073e5564710427d824e1354317827d06a604240c6839f1c325e5c6f9419382f6049c2ee88652b922d6c1da863f0c8617ec2fa8193073e13f4bcb8a8f1cf60dcc2968e8289fb2a9476583730a5a3b720c9c12716b605ec317818d0212504cabd88b50cb20eec06b895b1382600c0c987f706e613f42428f00876b049c0bd88652b922d6c2ee862f12d225b44ba8967277e24b41da8109031a0e7c4c68da1081121960a38365024e177431797b112d225b44b393bf106e04240c683d5073e2634bcb835123be3cf44328dec931b051c1b297551c261fdc0a888658922121c7bb895a906f1774bd8896d277e049cb7496772ea91b162ee83b5116a4efc06b896d0c7e4a842fd8ee31d0a3f64b6943b5824e59dca09834b1ced09f609385dd0c5e0d4cb748351069639ca0c8c639031e0fec0d986c50eb606445c9827d036630c213ecb9304fa1f5436281b3036e20dc1da8865105e20345789855131a5dbc57c4bb98bd212c25c9c1b704fa20dc1da86c510ca20bc4068127288a2da25c3c6ed096120de0db827d0faa177441b95568903131caa043538bba5ec44b6896712d61b7c4b487b70fe21fd41a9848086e715f431984c70a8e576cbaf427d84fa0dca4aec63327f9218622c859a87cb177461e97b112d2035c61594c518510eaead28e9c84fb06dc13e8b7c86cf0f5c1e98d8084fb2e1c36281b3036e09f41da972484fb21845c9817b0756204c1f2970d12ba55541cc85bb0fc21d041819295004618a413e836705ae5c225c9cb7b16d205c49e283d707a62d425c3c6c510c206dcb8787e707ce4f5442a874916d2063c06a8171169e0f5c9e290bd01862f4a362c6c52dc92e1626385432fd51b16362837383660dca362c6c5036e542c5a787d50bba5bb4958981913b52d6e1ea93b3021256524c2c5dd0d9a55e429c896d2f564eea4c0d231103a49ea1d1cc910746314242ed42b0319200630b84f68fdb063408494fd28e1162e2e5806c89070424a9a858a80af1ee42bb81270bba18bca09814d28e20d4c3f6803512b6120c02b95e1088d120631085dd0aee4fd4a3b895b007e1a0435284810db2111c364c93313091b160db81b315de217440081b3036e0fec31c818f0d8a2d6c36481b710ba1b142ee97b112da259c5c281b71002217436281270bba5ec44b6896712d224241d583e52aaa0bb43db898116ce1f641a58a5f27a217a45b64b5b96ee1774bd8896d12ce0eac1f2955505da2d6c5c2d2a716cd2d6e2ee97b112da259c4b489090f5a1edc4c093b316da56145b34981824e2e143ec834b062e0f745ad46c58bba2174bd8896b0dbe25b4310880107ca0eac0d981b707f618e40c78a49085a260436485dd07560f9431097b112da25ac36f898112de268c5c389eb13ce1b145b74b879026535439487e702f659c431a87ad0f6e2dcc4f68b6f0afa14dc38d96ff0ee21b345b69717266126064b3898116ee544440987e702f659c44f68b2526ba135c08493f516e6) (ReplayFast.packedGroup 6 0x25d4496896901ae063c31c81910382158402b83e527ae185c26384f9089a367c6d0839f151e2e4c501812713764c3c60bc52d1d5126ee4ba892d12da4efc4b4894501ae049c1a88f3d261e103c03789bb1d512e4e4b49363154b5b34b558c2a951f5b8cc09840887cb25a40c7863903220704b4d8057151e0f941d1817b153212142968a9d2d9a2b941b98f22953b285c1b98c7a953315844e243e5951e25a49b1818f0c7206440e0969b00ae064c2ee86212d8a2a641f2852d153a280cb898e10953b05ec54483731c912a664b693bf12ce25ac988969b0ac255c41ea93b32fd604240c581870f5a575c3048a5d304e4e0c3fa8c2b2ce21f44be44a8f8c7206444378975125a25b49df8969128a035c0c781c12d36158402b8a8f09fa2a641d1817b153a0e7c54f8ae519220dcc09383511e7a3c8c207806f137711aca6389ba953f5b3461e4a9da77e06340848a5d18790e8e9b180d70746049cb66930f1d792a660c78639032207042b0908312da4efc4b49363128a015c26a86212d8a2a640c590e9006e4f5c25e84c709f249ec22b8459153a16a416c83ad0f263aa439496a4953b4efc4b3932f22521a2405d8c17113a40b446995ea9533158491883a11c222a5e61f8d6114ba2a560848af8951f1584ab8836b304e482a27ec3e5090b3c34b668c6a87cb25a49b196c51c5d015e0c885dd00ae4a8432183e509fa18d42ee80570c86149495097b10326064431c818f038230742428ee315322a6c77088072af214c47618ed92762131cad494eb08a2113c96893cd2a0d12163f38635106a190c29297b10afa2a3c40389c5090a55e4c1d8a9f153a4ec426395a908b24b4430d44858afa149454b8a951d8e14c4760848517252a3e32185252f622a9c5528eeb2f922a3a60ec18f0c7206440e0819309fa177402b864325425ec470c969b0fce18d42929463154a5f24765852d1dba2e8626393d689fb177402b86432542064427e83e58362149427c84f5098e30741f28ba089fb015c0c885dd09fa318462d8c590762315262dc5dd0c7e17ec9508dbd18b531660c8805709fa31842ee86430a4a367462acc552af23bb262ac4fd0bba015c321819118aa2e1462c85311dd93686578818c98c31774bd88e2089fb063c31c81910382177402b864325425ec4b4d8da10316062427e83b127ae131c62c852d18aa0f5462d81271d1d316662c81271d19315662a8127307913f66308ee31de2049c1ea944509fa3a526d0c5251c424f5c30b818d15e238626b1c84f0992317635c87528ae313dc27c84c70ae130762968b9e94d315642784a5b8b021f2a4e1c6bb27fe19e426388310d2e13da1f2c44d1735015e0c88057074f06c45b540578326064431c818f0382358c1f283a71c42296c02b8443ae5630b202bc443100e18d44b693bf127e25ac36f8969128a13540bd83b12eea0facb4596712aaa0424abe958105ee00ac02593b13076270c02b8c2c94b70f940c88193031e18e40e08d63074e3884403863512d225142be946314b637fcb958c5d14d2061c30d84bd098e31647728aba94d314e4366817112da24fc4b3896901ae1774a7485b9183a0f5c0cb80bd01864d3462c4a5b8afa18d40bd94d50c361ca425e84c71c390e9e1f286351ac6063c31c8191038225b49df81930bba388440383a7185a049c534817b07625dd41f594d52d1659c41cc955502121c3417c82f71c26504c0a681230ab660dc037804b14b529a60c8972a921b25a406b92fd2cb5110e4b586df0bba1584bfd96a309f21eb46ff843f04fa24321d3c3e50322358c710880703261f9c31a857d074e061c30d843d0996384c5349716874f25a406b83d52eea0e9c6d043e58322388c6b1818f0c7206440e0896d12ce25a49b185dd08860f9423f8e211bfe0ec4bba880d1cde158427c9673106139bec248c4487cb25a49b184430c7238841f288731bfe36de1d8959e9b430f54bba8e8887cb25a49b1844312d61b7c2ee856127ae13e430a843f07ca37fc1d888310f5a09f470c43e58ac213e422683e51b3f0ec46cecaf12ee9358e0c8896901ae358c1b697271859358e6cf881b0c7206440c98e231ac61d6c43a8d9c9ac7063c31c81910382064c40d8d9f1ac6388c6d08db69cd7204c1f5980329aa0e5c3a2874109f20be422b86789b6f513c7484da18ac236846db87290e9225a44a284f5097a3876b528e169b6f53546ff4da18c2a4f5a6cfc1910bba1f54ba793d29b3b29246ff4d638322063c31c81c11ac6063c0e08e130ab627126b1ce130ab617d470c4c63927e259c2f594e88b1b020496940578bba187402b858c988b20d43ea88733081310e2a484c70a3d24364b480d72e52316a2fad7f928ed121626395a92fd90f964b480d71d120e9e62a8db72cb5064e1f2819306a712141d3419387ca06440c98353036217d49508e19032617740c883e506a606c42fa86430a6255e4bd8944d0afa24340c38b93170a385a5c9cecd1d963b0431a880727f917d62ee896912da035c4b393bf298a17d46218c4506f637fc5c99774988b4a9c6164c438bba24345c9c1092dee30b2486c3d51c2517d6366941b1859064e0c981911c3912161a485dd02620f1c4d9840d2f2e4cac3ec97fd0592121431f86430bf61dbca0a92a4890b1f64098896912da035c4848967298a066418d87f7074a)) (q (ReplayFast.packedGroup 6 0x65cb2d8c230bf2030c2638c788bf305c41e0896901ae065cb2d8c2301865f7463c45f58c7e4a842fd8c4b1d5636ac09383512f5913f62bf953c892b049c1a896d0890b285c31a8c83090a15f426395d92bb63a6a242cc8318f60f542968c6a87571d2424043a3875612141d143e5aa422da21d5c05707ca0e8c0d883ab092a25a424c4495a6c65aac5b443ab874606c41f283ab092a12669508b72892b0ec440688310f5a17744b586df2eea0424aba8b7287570f941d181b100ae17741d5849512d61b7c73384990c42394c9fc810915f2358224cce6d17311256bd892a11e5112160d88b7c88b34a845eb43e5874606c41f295c5087e5ad43d685dd090a1164abc8b7688b325b45bb853929cd0f961d181b100ae064c1f28b7d2d6a1f04ae2843f08721a5c3d697cd023a17ac09c85dd0faa0f3c22c863f0c8617ec2fc85250c5a276c94d8197017a12142968b7113d2131caed949709011216be68b6c88b30f3c3ea85dd12d225b406b936327b2259c49f948d107a02f43fa86050e520d0c0ca848102d216bc0378b6d092a14b45b843e5874606c402b85dd07560f94bd88be887cb015c1d181b12f9a064c1d58bbb08b20f94c2a848487cb571421f811d07c912167548e6d1e45116602b83a303620474be695c50872064c1d58bbb087e17ac0bd86290cee0dcc72483e592da24fc2f585dd0a5a11ac63184950da601bcbbf8b3a875717743ea83cf27a62dea1d1c0570322177431c818f03820f9443983ab074611642428c85254225ac36f8499140512162ee848509fa4a84abc8c8089fb0f3c4b4896b12da4d8c36f8967291a5aac2fc87fb09fa313c29c8c1a89fb177431c83b1093231143668c80890b0f3c3ea85dd090a18fc95086430bf617e46408c670a6218b463a89db098e5acc94d97d6890b0f3c3ea85dd12d225ac9b193d90dbe5aac41e80bd090a12646238c4f2592312224cd775277a04243d69574890b32046338731259231d222cc19100ae063c31c81c107ca0eac1d196cd06a2049c2ee84590c7e4a842fd8f252f5a376a22cc63910e61164b66812710f51166b6683512eea4ef408487ad27ee394a1d1c459187e12644b693bf12ce25a49b180d708b2049c1a88485261e297408484fd07463abc75b87b7283d13f61a88af91cc2507cb7a8d7e89331774bd892a109f91216093845912d2035c98784850bea156c74e448592da4efc52e810912d24d8c22c8af91ada156c5c98e6688b31774b6687d5079e4f4c27e8c8d25421264b3289688757064431c83e510e6121422c8c3f07ca064431c8873090a116402b83510756261473043ab8326015c0c78639032207041f28873090a1c741a8812708b217741d5863f0c8617ec2928a11170a5fac5428b5b1cc218243e88531158e5f22508c351024e3c2cbd68dc88757049c4b4896d01ae4efc98783ab14b91c762ee9775076204246ce8a5d0a4a507222cc57d031e18e40c881c100ae1774b6687d5079e1c7431f86430bf617e4292862d13b64a6c0cb80bd153255e42968a13142231e431993b1098e56a422b84590a3a4b4423b94a89533015c2ee8191031e18e40e0871d0c865b3454c8b85187214c46194a9998d214c46328c0f151f0edcc04471d879e5b342ee863912d225b406b936312ce5234b5586050ff6065438e8c2b076226eeac58c448e3b30ac1d893bd1b3a1eb42ad96e32949121638e8c3f0e3a0f9402b85dd06a226ecbd886431e6614c44c28f23170a12124ddc05706a2049c38e83e50bba25a44b6897501ae4efc496930f14ba04241ea89bb02f62be40c6839f08120f2c6b697db1bc926ee75b89851d391c761f280570bba5b343ea83cf27a6323424c883d13b64e9c32195790a6212145c28c7a89331ccc61243e5831e18e40c881c100ae064c2ee856107ca5ec4950849909fa4f5c30a8617098e13e438e8c851e360d44b2c8f05089e26ec75783c127721b14a0249bbaeea0ec408488312dce0eec86983968e3b177431f85f90bf64a84b6683cf18ea52344ed929b1376065a27ecc832d9a3ca224cc5dd07ca190c0c78639032207042b0805709324f5c30b84c709f2367c6d0844d073e13f438e8c7d0a5a31b238ec5dd0c7e17ec321812706a22724a028c17302513f62ee863f0bf2190cb6687d5079e4cccb71852d186512662ee83e52f62063c31c81910382015c24c83a3116a2a7c6488ebd06a2297438e9404893317741f286432f62063c31c819103825a6c2b08057032605ec24c8ae519220dcc09383511e4614b4242844d07aa554cbf58b5b290a5b3c09e86090fa2536a24cc18f0c7206440e0817b0bba0f9432197b12d36015cb668a9d0a5a2a6424243e5831e18e40c881c100ae25a44b5896d01ae4d8c36f93bf07ca13f49eb8615098e2a3c5528a03024e1262547c5dd2eea0ec4084883114ba1eb4aba8c8518ea0f3c9ec89bb8186307a27ec3e512da4efc4b49363031e18e40c881c10ac2015c2fa8b9309fa399c9b196cd0faa0f3c9ec883d017a1ca42408c7b293e30922fad36307465b142fa89bb2e263aba27ec19100ae063c31c81c10ac213f41f2896d277e25a49b1969b02f62a3c5c98e6726c65b343ea83cf27b2285c41e98512fc92e4eb6285f5137629740848af91af12a3e31c819110de4d8c02b87c924fe5bd454f8e6693775b142fa8c8487cb) (q (ReplayFast.packedGroup 6 0x2f406182c101de155472444379882366c093835107963cf40cc97fd081a01bc05e80c31d020b0473e81518aaa03ba042c1911c4217740c88057010a25a406b848303620544b918c2d2cb637fa0a8c5010bba064402b808512d2251406b896d090606c431c88130bea385437089670bba30b441b815106f64a9c6f541518b0a049c9df975502a218bc5338deb0fb210da2fac501102617740c88057010a25a44a286390bea17e4370ca4929aa21d439487491b0a5fcc70b45f99b0a0f746f545f58322015c70a45018bba064402b808512d24d8c24181b12ea22d2a25ec3d71cd1120e02b81910c72063c0e08b7b16d61774bd88975125a2d3c1e5886507aa2dbc592977716da5e04a438b7287ab0d3cc0e43a387c251b21ced6b527be5e2217bc6e10cf109fe1a483c70819064eae693da810b5ec431f861f1da9015e2ee8057010a06c413f8109032605c41e097c307aa0bdc9508c3485ef0f542ee8057032605c413f810907825f0c1d1839d03165c940c38085036225ac17b86df186a18743f6852509050f562ee8057032605c413f810907825f0c1d1839d03165c940c38807010a06c431a857d0c360bdc321852515e10bde26384bd0bf2140460c87351865064e1d1839d04fe062cb928109010a06c402b81930bba0f5417b871d0be90bde0d895812afa061c0c588070c6a0facb4594d5072e0e64b3882f7216600ac024804b052a03b427c43d587460e7413f818b2e4a061c0848807010a06c431a8057032617742be861b098e0f5438e86430a4a271474c471d92da4efc52e8c2a87ab201c31a857d0c36131c26484cb087a048408c97250fce0faca6a967124b21d4c09e847b0ba21654418427f87460e7440380850362064c3f3863500ae1774bba871d04fe05c41e089c3073e06241db97c10fe224ac4d093a70c3a304c32195790a6230442be83d50c36131c63249c380ae0e8c04281b1073a064cbba87e70e3a09fc0c686171386156c27a49c3831a185c2ee89c30c86149427a49c3878225a44b685f901ae259cb2d930f0b6230bc42e86cd2ed11c7640385dd2e4a5fec42c839f076e1eb442883bb27ce0ee61a88c0a873b02140d881930746015c0c885dd0c720e74084818b030e0ee42d38171078239b4be243b994925e1443a969b0771169e2ee8c2b06a25b9cb7497a68773204cb388a851cd61f2454e439d810a06c402b839d1cda0ee424292a10b4e0f5472845a79cda12142ee8e5f2af238b2242c36d08b725a406b979c877339b4bf7818d073e5f0461e439d810a06c41d18057073a185440993d704ff09fc6158351302d09fe1ea827e873b02140d8819307461f9c02b81910bba18e41ce8875149221441dd8d83077205ac2fd818d0c7e0e7c4ba892d08160b1c70543b99c1e4f14615439d810a06c41d18057032606442ee85612d36169c1cf8189073a5ec431f92a10c8617ec242812706a227241e58db3138637621cec5610c720ee43e4839d09f210fc38e8e06873b5a6c2b087e70c6a29241f594d515f253443c093d709f2183c2659257073a074417b8ea5089e116c2f9813d0056272c2e8936701dd0ee62d3839f2d36158431a857d07aa186c25e84c713860ee416c8c2b12ea24b44b693bf12d225142ee812706a20544204806f079603bc6d28da9017a2aea4e1c57d0c6a0fac57c925709f20e7422b81d105f23a92280c96901ae251498785af186630e429885008fe33024205427f9c1630ac7008351130902161d181910bba18e40c781c104fe201c4e18085023a062c54792a10c861494a1b87f0951f04242ee896b0dbe28465b9957511871eb4418408593860e8c13f8193031e18e40c881c102721f9c2ee80852542190c29288c3031250dc5088bd50a622f2a508c8070c6a15f4b5a85eb0c3620a46b185d09187177404286430a4a21eea71818c8fe338fc2988e4c810b270c02b887b078209fc4ba892d010a0e7c1db840b2f762cf2042c05710f60f040b8896901ae065c05e930f12da259c4e1836d074609fc0c78639032207040c985dd031a185c4618b3f259205dc0bc86170b6204e43f3885d151e20043d69329087252943f88343069e5aec7ef833d1a56211c0fb852300560214a6748c391865ddc9d048c3964a0d3c4618b769387015c43d83c102e20e8c13f88070326063c31c8191038204e43f385dd2e4a5fec42c839f076e1eb4427967f27ce1d241a196bb268212644b480d7168a065a43dc3a304fe064c0c786390322070409c887b1422062c0ae818702be5a345b487e72d76201c1f594d5072e0e6417c833f0e1a270a43dd6a316d1116626580ae84ff015c13f8e6d16f509fe0c78639032207041d181930bba2a64bd88b97149221d4321852502721f9c31c817b07d6608427a84f9087a09fc0c58999153a2a1213fc6430a4a1f9c1f594ef09ea183c3a0881302f65ec431a818d15f209fc1ce82f910f6116254cc6390322064c1d18a9910ea29245b44a9992d61b7c0c9818f0c7206440e0813907461f9c5088109023a062c0ae818702be1f24b5d968d15322a7470397cf1c1d2a763f38a4907d6204cbc294d129de13e475287810d360a5254ccd51150b18d41f588132f0a0e6492b8a178c1e13d2508ca11031a2cfc1d68b68942305ec5b4487b8bd618a238ed4771c1d1b4eb3a802a8bf305c41e0896901ae) (ReplayFast.packedGroup 6 0xd4cbcc8193010a015c2ee83b11bde187c31f8975125a5c94c0d419583220e9c0ca819100ae37fc70a8c2d121a5baa0cac3df0322015c0428193032a177461688651d9d0f7e0c88057010a064c0ca817b076218d4b4585dd20825c141ef861f0c7e25b421883e50bd230b46f5812714bd10c631a817b100e15f430d83b12ce25a2c1f587e729aa5d9cc0790bb2a0d0f960c8808500ae064c0ca90412e0a30b44c28e1287bf18d4403857d0c3659c462b89851d7e24bc1ef8e7107d61f9ca6a9767301e541a1efc9851d7e17a409385dd14be231c4b6863f0bf64e020cac3b1100e0d0cc1b8e15069e5a8c0ca97052eea042470c8537118651721a7d755185906562be817b0762201cb3886352d160fac3f3935d2dfe5b3cbba4193832a06c40c98b7c832b064c0ca848500ae17743ca8e3d0c3e18fc4b4896d12ea280c06b93bf125a2974084834f0bba187c31f896901ae280c093930f1b690d3ea1a840902d60ed20c9c195090a015c1a781b107ca015c2428195069e1f542ee83cf0bf2064c0d883df0fea1eb4b5a845a87bf0f7c1f2c61f07c90f7ea2685011c060474a90861d1c65064e24283cf0bf2608c3ea8195010a015c2ee81930fea10243d6839f069e06c4b5a84430c3e18fc4b49363291a1fec3f8434fad9a114c6184193890a0f3c2fc87d5032a015c2ee834f03620f7c1ce84430c3e543c31f952113a225ac4b68e011c0e181436f893f03250e7608e839c87bf5134092813908610d3eb6684530dcd06561ef81b116fa02141d8880d090a17743ea83cf0bf21c742ee8057010a12141ef81b10b4e1fb45b7861f0c7e25a406b83cf26c652343028195024a25ac36f83b1101a0d0c1a78b2501164b4c0848a108fdb0474bba45f98bba26fa280c34f1bde5ddc69243df810a0ec440681910c7217e424285a700ae17741ef87ed1c790f7e2ee96cd0faa0f3c280861f0c7e25a49b193d9107a02f439494070faa0f7a373c3511861169e042848500ae169c0d883b102f65e2c4068b6f0dce26ec3f8c5dd0c3e18fc4b689670fe11b9e2ee861f0c7e25b449f896b0dbe25a49b1950f13760f3ca4686052b9a2dcc9ed8b6c8bf321cc41745a780ae12142d386e7010a17e441b89bb9c5e60b4432c1092ee920de2ee861f0c7e25b44b383b1101a1fc63ea871d91861fd2373c5dd06a25b8c3ca8c35184e30c429987d50c3a4a8422092cf13a225b43f78605127e5c1a2d3c639032202141d8880d090a1774373861f0c7e25b44b393bf0b4e21cc9de87ad0e3a1fcc3fa87d52eea042452e8c6d0d9a323a38ec3512dc626ec3ca45a7890a1b9c38e85a70bba1fb630f863f12da4efc54b479586a230fa2d3c085101a0ec485d85dd0c3e18fc4b49363031e18e40c881c102f659c4b6687d5079e4f6441e80bd0e521f5450485a707bf30641ef8c328e3b12141a987951bf91b9e02b84850bf338f4280d6cd186112160c883a7032212142808c2c8b4f20342aa897f0a3e172c23b84cd301e19e2280ce2314ae049c2ee87d52d964aca242c191307d120e1e583c11b4d116e5e48443977e1874a908b8e886f1adc3f542f78dce0bda0a8c0890a9e03ba042c151010a042402b81911c4210dc0d88b7a886f30f42ee812706a259dcb7393bf079625b438e4151810a04242ee86212f6225ac36f93f502a210dc73685a7023a381a21bc1510c42177404281092f6225ac36f93f5032210dc2ee84432f61054631085dd010a0424bd8896b0dbe4fd44b693bf12d24d8c0c3818b00ae064431c815126565b1452e845b185230d461f857d0905116e0428151265618842ee81092f6225ac36f93f512d24d8c4a28057032218e408e8df308b6204c52494d510ea1ca43a48e331b1a5fcc71f445bad8a394a0a8c0850322054422d81b11859120e31a881314920faca6a861b10ea1d24bb3445b8322021431085dd02125ec44b586df27ea18e40c781c1086f047470c41518c42177408497b112d61b7c9fa896926c6061c0c58191028e5ba41a18837306e29ac70c857d023204846c296ed1c461f9cbbd408580ae177424181b1010a054421b845b18e6314430f84850c7d116e71d845b140d10de0a88085090606c402b8191187a18e421b88130a022924a6a88750e9217e238ed6eb1ba117e621b88130a0253543948e3b140e25a44a285f88dc30f2c0cc45f99b2a5fcc723450186a637ea21bd6cd1ccd0546042848303621774bd88e6d12d225b44ba80d7277e24b40a88c2b024e0d4479e806f1b060f2cbfe8199081a382c05e80c3058203bc2aa8e0482a31774bd88969128a021499584830362015c0c886390a02204c21b81511852306452494d510ea1ca43a485f5afe630ca0a8c19100ae120c0d880850a0210dc2ee97b112ea24b44b693bf12d2035c9958639024e0d4479e806f0bea0f2cbfe8199081a02f406182c102a25e1407741519bee05446f845f590261774bd88969128a18e46c08a4929aa21d439487490bea1eb4bae93311b16537c6c345f586a21774bd8896d12ce25a44a287f50b5a53246c5443790261774bd88975125a25b49df896901ae4cac31c84371492535443a874918621774bd8896901ae049c6c483cb2f7a0662280c5dd2f6225a49b196c5187e1774bd8896926c65b144ba892d12da4efc06b812706a23cf40378d9707965ff40cc840d1cc2)))) (q (q (ReplayFast.packedGroup 6 0x265a54bc2232bd52a3e04d80b49513016415081f2950b411c5429045007e413a542c03700764352533c5871c65297e79c95049423201c42d882c940f0fecbcd929e8fbf1f7c18d4a05ae3620ba501c57d0b021f324ecc3cd2a9127461e2939485b70b6c1b249cb8fce215a4e1ca490fce0a04387884e937f204c4274971864225c24ddc02f0cfa13944dcc48d088d26ce1c4875692e308d40ff494f877a4fca497c05f047a080a48fc1710782065a281c3cf0a05246e1db8830921b05c440294230c85140e9b180d70a0523c60cc81970b4a6132461c3d71b8521961e58db0906f4f8cb2d48178c2e522a13ec5d504f91fc63f194d0892f177424b47ed99ca3a5a3ebc7792d610fce38894f486ab0cac1c4835507e60a023cac34b14bd1d0e31092e0838f071c4dc471d806a253a370c6272d391b4e0b8936301ae2014b484195898e2034b3881948d8f1aec71441958a8e065495f88310d2e614a362c0a708a917ee1d68b3e825f1d2409745f5847e0ba22d5c0571cc502fe02b80bf0b4f06c45bc4503832e066430285aa890b06cc1d3445b8ab213d2218d3c30c850f7e2c181228757035c9b1883b107a1814b4743738da25a9a15ec101249d07f61c0833e83370be40fe414d8ffa208a08bc5830b020c0a05fc14d031e18e41ef83fb0382015c08b8c3b02f618d440984fd06da135409385df090a066c72e8df90fce0faca6a87291b260f2c163839d1366103420588f106860d341cf818d30060e6413290b304e60af415f81eb017e0e9419f891b123e04f44699335005a01240ea80b32099066e0bd84850bbe049c31a881307f618e440d97b112d2035c0cd8373289e36046f883cb0a92131c0cc861b017a16fc28e43739b26177c09383aa833736441e5819901865f7c7214117829a063c31c83df07f607040bd805708625d5c08b8c3f1412281461e8c3918322034bba819b186618cc2a493b1098e56a4025861b0b7e160c369419b8e66030c298819b13b2276c4a4929b2985066e41d883d0c0a16c42d6819a822f5d5c0bd812714ae0e744ed8e6510761ca41b9937f0e6236546c5880d022d0dce6c88e5f06e6203472181178c6615242638116886305340c7863907be0fec0e086212eae10c461f8c391832116c98d8c3313b64e9c950863b186a2e146174431aeae188409385df0fae25a406b93630a06295c9e281990c0602f42d38d9708625f7c72445a7a6fe20ecae587291886362a281c6210fae25a49b180d7024e39846c883cf0ffa20ec22d81990e52390c05e8c42890b12143628502868b0d1420645038bbe0d1c1e396e687570f2c218414d87be015c0a683ab2082398a1d5c6211876140c09387d712d2035c0cc80bd07561416aa18e448a070f2c6c9450181861b820a6c18f0c720f7c1fd81c10ac2015c0a6880d07625dd46cf88310212393c240c7ad131d05361ef818f0c720fec0e08057029a30fc61e8c271832116c5d08c3288b71ff4788837313b61694229d3a72f610536093814d1cce36541e78a5706e62e84723437388b63c420a6c5df024e05ecbd8896901ae0dcc0a68d97079606640618ba11c9105362ef97b112ea24b44b693bf12d24d8c06b81270ac20f3c0cc80bd08a60e7c0a6818c88a70f3cbe9850086e7177cbd8896901ae049cb4d817b08a62a246cb83730796558472444538bbe5ec44b4936301ae049c1e787fd1076066439480bd0902140a0a6c1092dd205341a6806f01de0b7c22945039b263c4472245018ac20f3c3fe883b03321ca405e97bf01dd12162ef83472ab1116e4ed80c328f5114e0cc80bd01de0b646864443a996140a218c53101861cd4282819887cb188430e8f2687bf015c1a981b71c3d0f561f0873314ae20ec4ed839da74e4a6c3eb85fb28690d4e02b8b78832b205c3a1812e83270084013843b01a214720c8c127033105462ef97b0825f18cc2638547022f5f2ca324057819e06c40ca80850326015c2ee8151025e1f9c09c835316de187c31f896912d625b44ba80d711de1b7c4b3893f125a2da40b883c1261e065c2d785b1017a2d3cbdd80c307aa10344f689e916ee2dc459283430a6e06445b993db16da17c4bbb84710116601c4b8811702365ae4b5e92cb03d6099439482bc86a71f9c4038859109e1ca43a48b6f0c3e18fc4b48945169e5fcc5b841918d8e0e720a8c0cf036206540428193100e015c2ee817b076204bc3f381392d460faca6a83990e5209945b7861f0c7e25a44ba88ef125a2ddc5a783cb2f765ff415e834303d60cfa097c35316cd033e0ca8193010a015c0c88639031e07041ef83e50fce17740678431187230c460c8c2b0a6e187c1e581710c8626844b497fd01ae2514c138c0b032e5b7416980bd186604bc0a88c2e825f1774366812e8863049c1a884312dd625a44ba80d7125a4c3cc0f44319c0638dc6c481712f59033e40385dd10b2033c42788510e520eec2188e0318625f041cf97248863187c31f896901ae251421885f5183110c6093965b033238140618d8287cb0f7c0ca80850326201c31a805702f60ec4b5183eb29aa10c41cc872921662be408485dd07ca187c31f896b12da25d44b786df277e24b44d18a5d1872306461a82c70a6e5ff4aba87ef0ee90f962ee86e7186236241e596e687bf06541a9805707be37a46f78c292f2a4de4b7543df832a) (ReplayFast.packedGroup 6 0x413eb3f8a6ea09b0234259461987de1862823c5e72d252e1e21c843b0bda158c5c35045887210f4b3e502d878640b281dc4392b8940b6402873110753f7e53c8fd9837227b27e9c3bf14453ece0b895309e670fbc013802102823cca648cc9114a13dde318817b09f93cf64068f1a9e6706a40698c229e5355343db89b71e474c44be34f1b8c6e060427e4a9d849e2a7276fc6110c1617426e2c6fd0d121c8498e95f292433b7c39a8dc491db24844764f118fce21ca455c6fd11553c3614182e69e170684b784f058eda0b42780c2831d2d3bc61258dac9ddb1c0caef4eeb900a52349b295a68f4f1e9c18149d1868e274260ac34706923052772c1b9167d3b8e1a896689dc3042452e4edd82561f64a0d945329053a16742934e9db34c04058493d87424fc23dcd6a129dd1ec63dc87b112793b5630d8189105d297e9c58a5e96832d0c2998b409d9f090cb1943018fc20c024dcc03513713b364818fd29d9744ec85182ad22e93b1e190963e9d87010c0914ec18096118275fc54d29d53af603796c6880b10149b595329d6f3adc29694269d6f35ac2948d669d5f4f0461c4eab818a22a4470485390a60fda052c1a3014a2a7c06a49838d421b644c19375055e25ca455c75f0d5213fc064873f124222aa754c5eb2751104e3c58874807f00fc2094c4781ee311a74ec0550d4e08740fa415980ba05640464e9b847e4f2a74cc6310c6a21ca74bc0452b7d3a5601784df13713a4636d959900ed3a3e3f78c3a9d1b137c5d64e898f520c124d8c587007e253e07b879d1361021640d80848baf175c3db894f25ee49323cac12b0f293a161e783aa9d075b0c2304e81a8de174273ed417233539ee0b883a1119539e608e85eb02d12536402883a91e723cc4a64e778c3a3232739d831081939c61a4894e8c03574c39c8969128a4d8c30096a49cdf0d44a5296769cdb0ba4141825e9cd7259caa64e618b4a5ec272fc1712789394e289875493731a044dc4e4d8302204c1f68398801b0034003830d05e6392632981f498871aa438282af1885390e9ba9347261619444884e3fa3060ab48b14e379c6e43e410e98469c6f074c11498469c3b38748614e23a0764a1c246926c907b1f5441e4e1d9f66123485f4e07891a4482700c0570bf937f691f917d055e456a6fdc3a1192137de08b92950f52186a6f8c1170c3537bea14863e9bcb210430d4ddb82e25aa26ecc01f004a034a6e8cccf074232f26e4c70305fd36f62c083049b6b188c9f54dab858e2d820a9c1531aa526364c68df899a736646674a7394e629fa658d7951b56334c1df8cb09b570ef41e28cb29b5346c48da875d2365369e246932c9b4b18d4b3d4da389ca4cb26cfc6892c913676b888b7886f70dec70f4d9b8d1a57ca6ccc7b7198d365eb7e8e5c9b13368c65a83d31b3131762e892d518b904d609c813507e1360e3c582e69b03068c95c4d7f8aa20b9a6bcc17b071e495a6b6c6b125d21bda6b1cd63254648ac3ae922c9ac748bc91a8769247126768f7911b041a456a487d20d2511240e112821921ed1b2640395b488930684b31435786ae243c6254271806219fc246858708921b2436d416782ce055c2e84005800a23a41388003001a2672002c8d312060012695c1611a553586019961110ef21dc9494c65848a3192695c04304a2037479746738ce6559a692c6892bd529d653a91270d0e448253ac68f0d12497243fc5370c81114e22989cc8f7b1ff4a5347b58bba520238ac7bd0f751c1e1d083bf081101ee09385e506a218bc1e387d904fe257c97c8923124e24ac2ff86030c0a05b453a87b50f5e035c484887f00f6066418d872d0e2a0ab43834ce580d6080a620c6210bbe53cc6204c91858e0efc2054c8fa98a200c1d080d7275932362ee94752d5532162ed85390eee269c9d39578921b1f541a893328da7243436989689907055407f812299030d4497c840d0b62502a429c8070c6a4e7442985c10fce5a0c1f84c7d901a0ebc4174c79879e0eaca164c75886a546217fc2ff122131ce423875497631ad49c34b318afe160430786112cd92bee57d8b3100e22ec2636c69308c931ae381961498d31374245844681e716f419380f28ce70c9c3394c67827217c4a1f4c6585124dea631c70304e131861b782059c22461c6ff40f381e6081403485d098b7589c9494c598036004c0484c558036004c0464c518ec258f2627c75f2c7912b625686f698971e741794c0f806a303c03a4c49814224dc06488a911d5311e1868bd6988b083494948e391c623b4621c1f3000e09ba30cc141139618640d24c41868e253a61cc3472ad930ce0988198984b1d249d7952a979b17c45e64c2382ea069260fc0c30796065cae696d4821f03dc0874c1da02a123491447c78d221f1a60dc01d0046034a60cc7650ed64a3260bc81310d5304627295ee981f593c0ec4c09a6e24e4434a84b697af4dd407a96110ca60bca5eac681091a01e444bc897088d2f2e1489320977f2efc8e68763238d2efe3b3876524e922fe4038859117d2e860298b93805e01d25c2c67d0d4e12443b486d896b709445a5c16301192d1640986352f1d0d66b50952e827f0d64ae7813f03492cf6109961695cb2b1c9b296aa958f17743214abb8f6e5272552c5e506a21fd254fc51b0a3e11e40684a9d808a4e5a54cc72325da)) (q (ReplayFast.packedGroup 6 0x4a422bbc58721dd15964098f1a8987177c4e8936b288d1306294861f0b4616b431e94cb26e512661e2939e886757140e0437994ca042e08592a8840f1f542ee8805291d042e103810b14f1081e02b8206821706ec085431b849a56c2103ca2b0356042e085831b2552081c5358379086628e40d489f4886715940d689e086f310e421d85fd06f217b42b289f30aae06d42598ebd13bd0de64fa904515790c660d489e482170c6c954820714d629c42ee83790632130408581a70c8625a421989e088db0d24206443381ae53144f7410b89821774321896901ae042c9d194c51415042e2ee810b0c850c661bc92a90bba29ac18d820714e2015c822849902162b1c75a8531157d042e23f843912d225b49b18967277e5aac08586190bd23edc9d4969302121eb440d8a07294a59dc500410b92d24d8cb55896b262210cc00c8029004e008430e97e11402042c5168a932d0a2a42085c3510c3a15dc4ba892d12da4efc4b389691212177431587d9077a506c09594831872256c9b6840d06320c5c117846d28b2130c0854619951a28dc5078ad12d0a31045674499834e28aa1bcc31b2552081c5358a7106f217c4b4681b109822b944fe43798932277c95485dd14d629c418d84c10c8625a406b8ae506a24e8c1bc44c18a6227da1bcc3790636130451d8adf2d0a2b72260d2a90bba29ac53885310c8625d449684c1144629ac95485dd14e214c43218975125a13047998a5889330de495485dd14d60c6c1038a7100ae12641a89045035228ec51a944712ea24b451184c1877e4e5224cca13140214c45724379a55229ac10380850742200c21c92d90f5a1edc4fc8a3706ef06a45b9431ba552081c5358a710afe10ec18d837709320de42f88da5087257145b98e7713f90de65388a6b040e4aa418d8377093210e4260837913f6200c1d092d90f5a1edc4fc8b7286f310e421e88bf14d20de44fe44c194d64aa41bb8a71040e126431c81c0893310e4b4d8fbd2b0e06a402b89ff146a177475a8fd312ea24b44b480d706a24e8c2068a1f0586288a1bccae50a5229ba1bbc20706ee0de4103431b840e0c6c1bb8379836a3ef44fa437794f206e430c431ba552081c5358a710e9e29843ad847f087210f4463849904120c6c2948a6913e50c6e1de83490fb2177431584330c862b944b4896d12ea035c4848967277e24b4a62924d0fee39c4204867f140204aca418c3906320c6c18b80310d4e0de41bb894f0f6215dc30e84c10c0d28064ff8a192d0a286a4fcc5e9275112664638439003210ec010808d093217a4b4984b30a4a2b9476a8a8a918f0d243ec85dd08720064014843b004e0084b4d8567118e249c4958967274e1fdc9508eb50d862ee455c48c78ace5a6c2ee88c71d6a29ba463c3491ce21f6421c896912da4d8c4b393bf2d561fdc36184b500de520c50c8a012efa286a3a7d2a9040e29ac21c95c51f7a27bc24cc74f12564e9c24c474f96e639c430e846f191a27f44f0968513f5186621c8019087600842f68b870ac6413224bc5f11b4911be1de8fb2840f29ac5388619118e125c103846f0e9e2b5455985db20762854abc896901ae4d8c9d1902d147a5a14571474f840e40ec5358619118e125c103874f0c325be44638fd7141a125cb42967f147217f455e474f94e211bc2ee85310c8629c4237896901ae4d8cb558a0906a24e8c4c28a21146511be5588adb15a61784296903b14262b943218adf12d2035c9d196851475081e30c8a7b118e1864b3f8ac50ad229ac24b89f92df229c43a782070e6a293421c86cd24b6293c2208a50840f2b142b496f9040e1b342379272840f2b142b48aaf155a2aaca998969128a29c4acb836d0ce2009c3368021050229343a983bf2dba38fc9258a3307de081a3a7cac50ad229c421c86710cda1d3c439927d24c21cc45614a21ad0a2ada506c6710cda2b4c5388ad90e9e21cc398928693f329c456a8adb159a14c4a99896901ae4d8c8168ae32d0a28f448f80c314a5125e53f86750cca231c535861910ea27e43e296f9092e3f5c56b90331591125e33a8665118e29c4535861910ea27e450687c52df2125c55a86cd14e64a2224bca7114d6186446389f9141a14c424b83a10c4218f44b58975262224b49c187b7192128365588adb15a62b74565852d2a661edc791896a93f329ec53889f915aa2acc5708531150625ac98886e12cfe2b024fcc9f92d2a28224fcc35114f2261453648c7835a231c30c8a6b13f228ec56d8adf2d56276c94d94bd142606fc4fb49f9918e29ac5388a0d15c628f481689db253652f450a81bf13f1283633886190cda231c3a796f914e228345198a410a5e1b34398917f24e628d42af89e0941b29ac4638a0d0bc21b340dc8a2106a250944fe4a21836a277a506cab72d56276c94d94bd036a2832463ca6d0c3229ac0dc81ad036a29c45108631087a15fc403861b02d6277c23584390bc627841e093a3118e259c49f89f913ee0d44be186cd0a5e042424987f32d5a161c5b946199fb21862510c9df13f227ecb8989e08c3329b453c904f14e2187c25f852d14d627b430c8a21035228f2510c171183e294a30cc1a90bb63ad44b493632d562514a6f87292d3e02f44ba892d1c02290430c8a3f2efa288276ac635087a15fc40388591da918667388a610c3228aa859c1411845) (q (ReplayFast.packedGroup 6 0x5b6475f8e832d86576c0a3891903261d6c42484fb05820eec20c89bd272e0b8462c8293073e0eb40c583f107ee05a41848835276e4af41a189550cf6043c1bd88b1080a500c72b4405aa1e1012458ce4b1c9e015c663410f950a277c51f8a41021e03dc45688b101ea258446a82f30f32195c329873b226529068f384dd23c128fe87384df2091277e933925f09c241ea4dec1a10892106c142878712321f2204bd6d90c6615f4a4d81c12d865ad42f88ebf0f8e025a48ccdb707ee28f4505441983261b8c37487c908320fc41fb97370c2a45dc0128a9e8833064c48c80d1153e007c26684189233009405380a925be1c4c20ccc250cf21fc41fc428581c2106c1738419075a0a12477c4dd20c9212600e802301a11bae42484cf01a10a1620d80e108320ba41298255123a0684b6c844907e20fdc21986eb050a16d42df8a40850b0684070844908365b6448e82e705d20954129841908661bac31c83f7050a08243198189076e062c0da861b1096210448c88492876192cadb80d1276a500404c94fb16f2293c47789bd1f5a40e47dc9025207a139453349bd937a455c51b9218937b0d440a4837b21e123be86b8fe3029245e2375c3f707e218cc0e081890316533c09a97771cf227e4636861b09ee212cb7d44338342106c51e83f707e2038417384490c66183c30a8617099e145428b973701a2018c42485d103820edc4ef441988360384174824904a60b9c48e8449034226f420c83f10526061c31980a705020fcc38789f90c3510664de818708360384174825305ce24740d096d9089218cc37583f911de073c053838f071209d406884fd003a018c2bd833d0b821ac43f184190c36292c287886d0c9610ca477c41b01c20ba4124829305cd1bae20d80e105d209241738293102623bc4de81870836038417481a12db2112405380d100ce1bac37292dd14a615f43078c6d147e146a529c063089218cc20d80e1034255dc424815f03811bae0d080e1014e0344031806708360b9c13a88133072112431989bd030e13f447782e914c2183c28788490382057cbf88433898e198c34986910dd6292c21997e912aa294ca87927f1b2e50f452a92609093018c033891910912986319881309fa146c30d984f0b821a4c37589bf147f13dc324857291df26f40c3841b01c20ba412482e7089218cc16081a1077602f439493ed0a2e1abc0c98a6114ca211c425874b0c3660e427a984f0b6a1bacab78a3f052609942be895514a62c2c9e7805711de17547274a659c520a4a530c0e108360ba412482e72bfe0a4a4dec9bd14b3184c0c64a559ca211047164a5195f20fda4dec1a10836038452881c105d2094c12a82e7137a4b4c57c813492ab330c71d8e35010a38e2477ca532a1e18f44b488ef057e36546c38d931b2225546c64a539caa389c7258e5712aa39624deca53137a068407096d908360ba41298a510382095409a8e7918da063430b80a50ae215ca4dec41b01c20b9caff89bc94a3106c07082e904a60b9c48e81a12db2112452680d100c629442dd85ed14a60fc41fb833d123226cc4de4a5381c2106c57c82e694a3068407096d9149a0344031806708360b9c22486330ba22be451e4a4f98622fb42fe8c3a909318cc2e888451092143c3254a4d80360094013933e9497008400f8615099a19e43488830948318445208a3fa7da28fa520c51b0c925cda51fc8470c9528f695b83f0947718cc28b8887871a57fa136c1ef110e09b251bc705055e28da51cc705055e027c51bd61f110e09ba1c6c38f071922ae02c82bb013622aa20cc7e3083128d60c0951492ef19f4350828712ee1b62519c7830add03ce2e780f2945b0ad46244a2399623622510c0391b3d287e01a8bd48da70f043694a1b805e58b250cc0a71e1526c634589b0942b1a1c6344a1381ce2d6a4fcc58313f127de01389f6941f08946cd403f8d1600fa506c2412cb91f1e3cf87c6941721649d54193887a064a40bc60f102d28260228ef0815b02b4bb24a018e1a5c820cad687032927fe40997f493fb14acb6f49fb830a5bfa4fcc5c32d7127de0129516838f1c0c0e341938326042a4fac5db2af121761db885c93e7609cc1b49f18c7206b42fe8cd093df05c431083a1305d1fc640a87f093cb56ac0ea49e3849a36b24f0c14900ed277e2f7887492b70a6c0509640918f1f14ac48d248f8b00e427080b48f7b443c10e90f48f631d7c90c474fa016083c88946718a522f3a336c2a305424342332c66522d60aa484e466585460a84866462ba0a2418415d903e8c3345048e782bb214d180623f847c8b470f343de4379a4ea49ec3ae927c863325f4686410b863229e40da81b906f2042c82389e3075a05ec00c80290aef048c0c6410b86f220347bb810a8acb20341d7975a8217042c53f83190bfa59fc55e43198216015c53f410b8632042c53c4377a52215dc9364319835a28aa085ca2b035628ac0858a6506ee18dcb4596930bd2159418c81a913f90c6631b968b14fe29c43ea85a30c420c6430081a913e1168e33886750cda199455a949f14a90dde79e86190b460ddc0d489fa86ef0ddc78d87fb0c55168e53f86190cea199479e87c50c7215944378a9b154e1edc2d18a4a8c5729fc3db86210faa177431f87b525b225b41fe8e6a8c33159454545a394e219c433687390eb2) (ReplayFast.packedGroup 6 0xfac4068815070a24bc0ae815b02be0a4cb8085771dbe0cd40b291732512087481e45bd8342106c0708449012e023c1748551038204e42a396d90a9a5b0c3fd86111476143c28893ed1296009431983f7147a214c6d28811101e059c0af96bb0b7a30943608455149a0e7c2bb895513be015c96c8cce8b7b070409c88490cbe4e1cb5b408f83420384424808f048a08cc50f85bb0b7a0cf41c58e88943f023c0e580250342038404b93ed08921444a5b86111296106c50f83f71b4a4edc0e081df1afd287e0478233048a091c0e580250342038404b93ed08921444a5b82090c2228ec287894b0c66106c1c6880d25be077c1738551038204e40b2494b8042009c0684165838239e43e481650aef500c02b8cd282cb423c948918f22e628e481e408f8892025c2888025011e059450f825f06660cd476f4165811e00940d080e1012e4fb42248511296e1fec51d850f0a4a5b6420d82c1077616ec2de864503820d742f885eb02be097c4a58a5308aa0fdc4298027149a4edc1cf816509ee10fc4588577081624944959311274e2b1c72c94031c12189426245779c4251dc70d4165838214941608e830d3a1eb40b28ba300ae4b6467841658816059449593a7158e33dc7008ef682cb102c492892b0dbe4e9c5638bc11c025e4467f408f812e068407096d90836112402d808f02ca0684070844908365b6404b805b011e056c09c8a130c2214446d283f7070a15da047c1c10a96023a51dc0e116f1287e19183251dbd24be0d0841b14a124660d080e110925b6409148d58836038417381a105261b1446a40978836038404b8b6a909b3804768457b99d233aca438cf088333b14764805719cd064e2bd94ea812f009420d844901c2068404b81932e72070420c94eb0be215ee99384cf2de110660d080e10836009404b81932db211242bd85cb147a1064a328db7099e1334b618e8301a256e43e4884d05ce0ba40ef869c909b00940c9878c905714cc5ed457b8342038420d8025012e064c42496d9273a213c4df8615257a0fc409a878d036a0ba41ae833d047a39e45254193812e009420d844901c206843a482e90af607040c985178be2022c99341938342106c070857b0382112404b874905ce14640c9857d023a17ac57c8da507e1064e224851709ea025c415841b01c211243a482e7034215ec0e082e90e96212c3a6851703260094b6c86331d06213246ac41b01c20ba417380250526286412f484d875a60e40bd984f03be36dc3e4869c9057112428b84f5089218cc0d080e12db2145c04b884b08361d24174857b03820fc41ae81350a321d3442695ff05ce0094741882b0b6a27e40b4823303160a4a415c61b038206248b3882b0f922904930484d82ca24bc4fc8da4905720ac4268f9b210e36940b28a1e909b12442448f93204a05946d2482b90563c1c784805719f120ae5d68537176515ee20d80e10892025c3a482e904120b9c42585170342064c01288492db218cc31c949b036a048c32592fb0b6a17b4b7884550c3628ec0c4817b09ea0fc4230884d04be15ec984882b14ca29a451f88d512321b9c50f84891c5529a600590e90292293a532d2172416484c9009157243643843b486a72dfa09c4805484d848a0a4a20cc5cb109a146a04bc0e10342106c1fb83f9012e10640e0949b0c9616f42dd817b10925b640918a5325f6115419e83810319294eb6c838b070a0cf45268454907b20f483e926109c249a250fd03524ca49d426bc48b1d1910660d0841b07f204e40128147012e0fdc07096d9089218cc0bd841903a20cac1c483810716294c73c84d702be4c9c530832d0c1e287c27a8e82943f0db4532820904be4c249de8a3f1f363d0446a8a1e94cb3d2c174875b105e3e7451f81c71edd298631985bf0a2a186a52ac633065a183c28d44d78342106c1fb84190702135a529c0e103265b6402d815b267d10660d0841b07ee05ec1fc8139012e0094224863301c210645298a552de2056c0548af90c360b842e0823d067929560bd81390c6603840b4818b0736029c22a833d0b822574b5083870f1a39b2529c1a108360fdc1fc8097083236dc0da8139004a0384b6c84490c2a0e142bb811d02b64c9c525c4f50f923a0c51f8a4191aa255251fc7c91b3a49ba46ac43f096a246426f920b205e49fc46a9274937b12347154919a0de421c8478fad11ab12343f78e2a907b20f493d84df211120f626e84e5210515deb6c8169149a5bc220cc13903420384b6c85bb02be0cf422a92fb050b0e1452640978342106c1fc83f701c2025c0e0835d02ba2be41704097883603840d081b507ee05eca4d88492db2025c17383ad0aed025e070802506860b041dd878d0e522de45be94331079009607081a108920a143be87890f0e0094b6c841b286e526ca1d8461036a246442483bb017a10644de8123012e30d47278cc71c322bec95d409786d654044f98b78804b0684070844908360a143c487870efa50dc48c96d90382009426785152de2025c5e681a108360a143c3877d004a185408780e108921e2448c9437012e106417083ad12aa22c44ef8a9511a9277e66488ef9c02395a46ad50f28e251744c08a54880b419c477906a821f0fc4b9b83f6804b1124142877d0f12146c2df863301c202940d0841b0382186c54f80a7004a17342dc8787286e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d9caea8f6280133d84187820d001207c414f81971eb100261788f5f1ec20c3c2e083430b8607ac19f820d0ca6045c7ad82f3126a00240f7829f077e3d642128dea822f17041a185c303d60cfc08b419785e23d7c2128f61061e17041a185c303d60cfc10685810b0607c40fa8009032e3d8418785c10686170c0f5833f05de0efc6f542f19ec20c3c2e083430b8607ac19f820d0c2618442c08583073e0e641838f5b06de0bbc17880091c910cb62178f6e864b211c436419786063d6a0cac5b50b6d064e10780330292594c622415f888e0e5429e40d189fe023eb0288e111520322012c6a1006608a424889e4803f112400f8025098e150c27a40258892007c047802503420384b6c841b01a207042a596d70c8e064c02d8a131e5e091c3c0884705ce0fdc1d688d481a3112400f8471011e00940d080e12db218cc20d81b50be2057c287878b1b064bc4068808b096e4b5c1338edf08ce1a5c48d887482bf17c428b88ff032504d63c5857281a3170c09c813507f205ec6f240a589ca3e3a00fc1a101c25b640ca841b003e18e40e096c3011e02941fb886f101a0ec441887ad076205ec31c818d0212263c45840a583420384b6c81950836007c31c81c12d86023c2248633058221144238841032e1e2c50580a50c1e185c267851501a2018c2e885d302be0ed41dd832500ae0cb4205892b274e5f449508d00865b015c31c857b08310c961f2863f12ea24b42058ba6832f023c4208847108a068420d80e1032a007c31c81c1089218cc17388750ae60edc052860f0c2e133c28a80d100c617440af818c814b146c0528a60832b023c0d080e12db21124319841b098e065c0e08195108a210419282e710ea246c27a84f70a221a5cb39846515f215f42f581350ba10c964208847098e1e2c052812e832b0fdc439886f02f60ec40ca41978892052e263854509e9007e20d81a1003e0fe41f8817b0296395c0d0841b01c2007c1fc83f102f6052c0b2cbc11c0233220a5c449011e2104530884701c20684324851b0c1e1baa00fc1650a9a06d4047864702f60fac20d8449032e007c436880d14c2106c07082e7075a068442496d9089218cc57c88d502460c8c192857d0ba1007e0cb81650a9a06d404786470c92068407096d908361124431801f0f5a1f242be955d0212062c0a5832d1c2a380465f432d811e1e041f581a101c2252cb6c841b08920b041dd832d06f61794640437b86f61b9c7008bec86f710344919363291a2c0a196c17b0c660b041dd86050ff6298430d967114aa133c1cd813d070e174416a87d113e64be42d285e10bca4fbc5f8414b87d6387c0a58e630ffa39920a5c17b07d6252cb6c863305820eec5a482d50526073c053838f027a29842e887d115fe052c142c34d1a59052e206892326c618b45f3401f8a9a023c4318781032e05940da86470c9205ec1f5802503420384b6c84490c66106c16083bb003e1184231857d2aba199c0c5814b0a8e0e343fd82931aa62d245a6948d13ba24b41dc840c829715f407081a12db252c44a58025089218cc20d82c10776185426785150aee04f42e887d1064a097c142832d28d6398c6978c3d029638b2196cd311cca38bc0a58c3e850b27744968b7913e610346908e13029630b200fc7f112962124b6c863327521a7409182850c1e133c266851501a2007c03192ae850b05ecb6c851b153e0a14530419782ca15340da808f0c8e19240d080e110925b6420d844926b60cb43c08863032e185440a8385153e5c0452693a92af9065e2a6808f01c2112420d81a12db221240b28647036a0cb443187810eb64d6c0e594b10c9205ec1f5836d1296009431982c1077602f453085772932146c52a860f099e04f42e887d10fd21f8cb808679275219ec0918af905c25494104839b073e20441bd840b1246035c9b1885328d618b4302819719a63422429ce3d13e22de2408c811125e214c93c928322da40dc48c918890a7214c811918114724572497d055210242147d59059123312444c1485389ca071c7f0871d23092046935918d2116071c945432d82f60fac31982e710da3c341d6880d15f229841cd81230afa0cb22dec65f0cc21d422a6c1a101c2043a219c4e11f21059604781a101c2212420d844907ee28f442388410a9a10cc0e0813902ca282c17382e90ae60edc1ae8577067a4ca441841658342106c1fb854d086603840b28bdc8a9b023c420884703420384b6c84490c66106c2be96c3038255740c386eb0a8d05960d0841b01c20b041dd80bd02ca10ce04781a108360fdc42380e110925b642248649036a10cc0918a4d031a185c54f4433811e19240d0841b07ee217c420884708920624219854c8aef03840328455033a02a42a6ca610a35059658c8ba317220e846ed410f97822c6404bce0117b5023e0d0841b011e0fe4070809727da0fc44df85c11026112428786332f71023e04784490c66025c28781650342106c07093ed021e1544173817b0a9a06d41d68919031915362be97b882cb068420d80e1012e4fb4047810f0892143c319817b0a8e36dc0b245478afa186a0b2c1a1147615dc20d80e10342025c9f6808f021e05ec224850f0c66186c3e48fa2811f28ec22480970a1e14440d080e127da0094b6c86330836184404782e105d215442a3854d03825b0c09c85bd071a) (ReplayFast.packedGroup 6 0x3d747b784231aa61a341cf81d7119e4dd410f8f6704ae090479b8f5700aa356412c830901f607bc14f8f6084b315f46ab85810b060c0c6a78f5b06224db210fc68d1eb2090c0eb88d911123dbc10f8f690ed60a1c3938f6b1e8613847b2877f1ab5090e10f800d00123d742be8223041608847b38f571e6e5754b218f63063e3d6c4d882f2843f15f46ae87b71aad00367af8611001a3db44188d5f103a3da2006cf5f1ede15f40048f5d001a3d9c1118d0d021a354c1ff8f61043e3dac423868303ae23644b188890f921eb47b5857d1eba34340868f6f10363b947b488730ed61c84393877f0ca21bfc7b286d90dae123c29987bf1af9087e0068f6704461a0c0eb88d912c622243b286a10dae18442be8d57043e3db43db88311abd087e2be87c910360a1c7b4400d9ebe3dbc0048f5d0b0215f40068f570416343412b810d1e6e354c01983ff1ec2087c7b582a3301a23744689293053219ec3e58f6c843f1de44238ee510e5065e544825881f74dd46868f5d1e6a15d42be830906ba0c74b088c0b1aae35747ad86ad0d5617645eb80fb29fd00367af80091eba184c30882411a1a088479b964306420c7c7b083991eb60dbc6a8400980123d640068f5f0806074c145950880130cb4004800d1ebe074c30785bf032e0ff47b08f6f003e147407682931b05065e00681d3032d00267b780091ed600347af81d30f021d544238f6107fa10bc0cbc2931aa500260048f570c1e16fc3948197031e3dbc1968307043e24749c38f670d3e089c1778f650a361d8c06a80dd04850bbe07292f0843f0c1c1968f6f00123d5c10f8f670d6a1e1cb1b82030bea3cdc0088051006608940ea88d7112a01d4076847f1eca0bbc2458f62843f16fc30787290a463d34183832d1ede0c2c97882e91eca1d6c27f821e86171a841138f6f01ce03b412187631ec9065e7b785bf0c1e1ca40cb85230c221704185801f10ad0c2e217830a832f065c1838f6f06763cdc11283811a82347439b87351a92090c3c38f6687030cec79b8225060e3dbc39480091eae18442e08857083a0e047b387872cc252cc6498c9b0e6a32821c0c33b1e6e08941838f6f0d42090c3ad876305d20dee0768f6486770c1c00680091eae58dc35a8f67044e074c1498d0c860f3dbc0048f57047e3d9c104823d0d42090c3ae8f6884873cdc019945f11b2258c341800d0686074c2e185b50dae1b643f7847f092212347b68f651ec61e2cb398f4f02d20a4c0a48c1283871b643c584911ec9065e394800d1ebe00247ab8835065a065c7b083fd1ede0c2c0e183071ece36ec11386a10e62344411e82428617183c2df851b0f16192443941978e52183c2df8197065a3dbc0048f5703863d9c11386a1060e362c3988243047a343a121c2270d0600341a181d30b8616d479b803328be23644b186d70db21fbc23f8491091a3db47b28f630f1659cc1218dc0860f070c7b386a1044e1a0c00680091eae0d0c0e985c30b6a1ce4399821f047a3cdc019945f11b2258c36b86d90fde11fc248848d1eda3d947b1878b2ce63b6c121c16906a20a4c609421f844e34f468682d9165d070e0048f570d6a08fc3c396371e6e089468a9630832f007c29140f59ec20ff41a185c10b863d6c19d836f061639a2006c0091eae074c0c58f4f01ea3cdc0cb8f59043e070c7b3800d1eda1fbc1478d5c801b065c0e9800c838715f412195d51a4e3d8c2c38f6d001b0a3c006419781ea3cdc0048f570afa08f40c98f67044e065c08bc1170f91065e7b393931ed9064e11e963281eb062c7a780091eae0d0c2e185b500de08940a4816917fa03d40c9823f03a60a3c60541939eda3a3c7b340f59e8608947b4983511ae22540c58f4f0292286c7a680f50d2e280c08bc8291edd03d67b1868f1e8600e4112929311ae21e40048f5703a6183c7b484f709ca26ec6aa8f67123a0a3a006cf691e86183c7b7882914061a5c7b184f726450026106857d022e235c44a80090d1e1a343418f631eda3d9caea8f431e6e00e402a807500e611fc0a496731e9d00267a1820d0012045c467937501ea235c0cb8f630082064c0e1800d073e0bc6309857d0b06063402181f182b6048a006cf5f086a10440c58f4f03e207ac1a185c10b860cf47ad830d001a03dc4bc888506da016412cc8e71e9907c62c0858307020c120c9c117032e3d8c02088d7112a4cd4004820d03d60d0c79b8055032601d47a7818b1e6e122c7b2804103a615f40f880ed003e2dcc7a68441151d07c61458258832f23644b188d7112a4cd410681d30afa3d0c01c82f1032e07c479b805500ea11fc23084d5017507c62be95d51ece1a9c1838f6505de11fc0f842ef8c1e15f417743079ebe18442be84a529c23db47b482931105065e17888d912c60024106857d032e0c1c79b95d5094a3d9ca7084650d4e3db432f86611ed21fbc36b8f6f0eb61d749c48f6a860f01540c982f383163d3a0cbcf43007208340cb82f1808e012c79b8f4f00aa064a0cbcf6511b2258c46b88950c1e15f40cb8f670d4e07c423f82ef89ea11820f8c6d90ed23da20cbc57d2baa31b479b847f00aa01d208bc20d022d0026106800911ba234408bd5f71e8500267b0830f041a15f400480f5119e045ca2181f51ece1934622804100663d8caea8f36822f08342be800100aa3114a2f8f370d1e)) (q (ReplayFast.packedGroup 6 0x2341448f5f1eb61844309839b022e3da47a1860f26e23d8c27b84e51c0604a41b78e15082a3d82094c60f26e213dc3098611074238ec0578830822f00247a9808d1ed20a247af861102523db4418881d1a5e00247a98f5d001a3cdc0e5821904623d5c7b386b50d2a045a094c0091ea602341448613015f5ffc0c6408d80123d4c046937d001a3cdc0048f53011a55fc7a78031041208cc12282491eae3d747b380550d4e02bc7b1848d13c2223c9ba81f506120c349a98f5a815f002496d8f52811b00340048f531eda0234057824504923d747b387ef03c63d9c79b85bf0b6a3d8c25b89bc815f0024c148f52811b00247a98613011a3d740578f670d2a31940c640af9e9e00247a9808d1eba091498f8f630b0e02bc2be81b116e502be2df85b5001a1b0c25b8f371ec61234307857d15f603b47a18f6509e6137c77a408d801a3cdc7a7803100123d4c2be85c30b6a0d0c0a48169011a082411982491eae3d9c02a86a70cfe1fbc1388f6326aa11fc748408d801a3cdc0a480091ea615f498f8f630b0e300410c82311eae54347b3400d80123d4c123800d305200247a98247001a5ffc7b686110c1e15f41448f5f10623da440e808d1ed23d0c3078f6309ee139471d400d80123d4c30980af1e9e00347ae80091ea6091c2be8e972cae4c7c32f86991ece3d8c7b685870fde350c10d96371ead00360048f532b6600247a9800d0c2602be144818c811b53349aa8077894a13d2006c0450afa160c0b08122801315f42c180091eba01dc00682991e9d0036006803d015e3d9c341807700123d740b1812904a2039c214809508fe02347ab82110d4e070c46c89630db2074e3ad82e8811b01dc07380091eba058c1288095085202bc30985bf0b8616d4046804709620ba42b1963503820c840d241cd8d4e2a22006c00d03a6090c14780091eba01dc0b181d3001a073402d80af0b6a09442148c55012a034c95a82e8848700247ae807700b6011c5098128839b037414741158d06084435386d8815f01dc0048f5d0afa095caea8f6300821a3c05781cd1e9e03ec7b685870f32235c43c9351007e11fc04a81470229073603b857d00120bbc7ae40af83a6003403b80e7051d01de30785bf0b6a3cdc12c82871eca01dc05786931ed213c47b184b309ba122c5d640af84b23cdc057820f1eae1ad40e682431eb200247ae8253022f1bc43be8b30815f01dc1438f651e6e045c7a680530b7e183c28e82431eb200247ae825904a602bc01981c3165e2ccc46b852d1bb901de79b81171e9a014c01982e708fe01dcb2881c280ef0964143800d04863d6416c80091eba094c03b42e7801a090c7ac82d900123d74bd78258822f090c7ac80e11e6e09641218f59123a3d5c10781170066070c46c888911ae21e41438f6500123d7412986110c1e16042bf857d0b7e0ba43be8f691ed6146c3898689142a313c6ec82f71ec6135498141178486045c7ac428784863d640048f5d085209641218f590f1200247ae825305d2090c0768f5884b33d9c79b80330452070c46c896311ae225499a868304863d6405780091eba09647b282871ed60b9c03a805300aa3d347ab823b2bf10b9e3c1847f1e860b9c26a80b501363d34072954485cf11fc0768572850f00247ae8f370066090c7ac86830452070c46b889511b2258c12c8f65111202bc00681d305263da421082871036104c7b74259892201d402980551e9a3d5c11d93872bf21a7c7b587630db1090e1608129801a074c14740af815e3cdc7ac825902510906151980c825300cc11081c311b2258c46b8951112a18e479a860f0aea15f47b281291ece090423f848b1ec61a4c27a845e848300247ae80330442070c46b88952c5e01d47a680551eae09045d84129844200cc341876f092258bc36c86dd0a7e01d403c85410d421a9435185e5097e04a42d989470a1102be79b803300123d741218429015e0824129823b03863d9c7ab88d700aa225412c8f6509222e4c7a142598c923dba121c0330eb63da434482431ece08a40e188d912c63dbc3c0878b1ed63d94350960e848716d43c387890c9502be05782e883874a4c34686831eda03ec7b340af80123d740df836a80ef3cdc2df85b50452083c7b38f570dee1ad4bfb84b2801b3dbc12180770d1a00340048f5d015e0c1c79b80330616094c7b38259252623644b181c300123d74006830b04763d5c1298f67060e3cdc03b868d006602bc94988d7112a015412182e700ea12441bd430b815e34320e1c75b03850c1e057800d00123d741288d0c815f02bc1048f6f0486261c00640af9ed201dc0048f5d0c1e15f47b3821104523d5c79b82f31e9e02bc0238f431ec613dc2c384e51ae102be0048f5d00be284c006408d8afe160c0e6805f0056184c307808d01ba02ba179c57d05df160c14cc1611d85096635386a11eae3dac11d878105c5090e0068117801210a47ae40fb8b0215f434887ca80ef3db400680091eba3dbc2158f690d1216042be87cb0d221a5c7728f6701f63d8c0208f67001a00247ae8f6f0856354c2df85b51a1a4a4c128823b119e235c46c8f37096e3d5c9ba8879112a258c24686a712e601546b089b91ad601dc26186d881f700247ae820904520dac0b18f36801b15f47ac800d01f6045c7b6421f8b0e3d3a07dcf5904863434772800d0012) (q (ReplayFast.packedGroup 6 0x4f40c197d88e6f217c45c47278e92501a390cb61163a2f7c42f973b01aa2f4406190b6868b0f1416183448e2b36ac5ef464d8a5e1932352c2d50d491c4e3f3881307d60f92382c7e707de59e2333c7e707de2154333885685cf0b9c85146ff8af23432377d3152f6119be335866e8dd72dfc1df8b508dd31694c0546e781d613e2337c66f0ea51ab6248854a8d5714dc3b9430b858e1c6c18546a58dd21e5a351c7d5079a5e7a33bc55d09e9199e40388748cab199c32a8f190e66374a333d5911e49195639c87311bad194630a8617072d106e32891ad0836488a328c41f0ca105361e183a10299194e1ec8eea8ca310bc8d2464d81861f3a31ed29724990f863ec834b2ddd0eae1f08733075518b61f68813030217342e585bf0f72524a1acc813030218dc1f694af06b24b122f0c733058e31e20a6c7fd121a18842ef89532f624f4c4b4896b0fb61f749b193111076053434286fd0e29174e9b08347286516e61088fd08b6f02b41c6458d86660cd452f457f839e0a2c521457b8a6657422bcd015223608a491b457789c210122bad6bf232d158e2ef8dee850b27cc61d82851c3d13f6085863309f915363cf87ea8a970154353959c8a8716e42dd86c08a8320341cd443d915223ea21dc43b087a146c08541e5aac6079229fc7930d5e1e5a29eceb71aee35bc2998d688a2b14542bc8cb707b2341a296c2a1226d0bee33b87e300560bec3d545158af2337a288c5dd0c79143eabb86f48a1305c44a094c489e71a5437844bd82f60e62258c8951435034e02d80d501a606bc62a448f9e7258da242cb35165a1c6c59c4467872621f41cc4461966a14dc5964449826e1632223c6210dc214dca7244338c4a1ff41a887d50f6e291caa64425a3d6466c1ff91f487a332c4511842507a20f7466b4425897a335212cc259182a35921acc5c106b1108eb5081a4884305c41e089a1081110761f68a348833016c28980df07f910563ae963c88231a1c01d844688171d74a4a43fd814e034a1f2c8570f0221421dcc07311b6587a1dac891072b07b405943858d0608a494943818e0a0abc137437b805e37d21b7c69325d21bba1b3c1cf136659ba19dc69504921bca196d5a106ce32ea18ec769242d059e239816686234b3440f430d802a0242185d6db10450c1e1df8b4e860b0f2c1df8cbc85ef5eec5a742f38bce18a2178d4d922b50bbe024939685cf44ec15d91aa851f00c44a741e38b0636f2052c1e3014a3e52143c163012909c615482ce84b30d4460a8c0c84af1d8437e84e50e45090e307857d299a4d5425184f4839b085c0e641c580b207149ba83830caa2a2210fc2351d8d07f614f8b3c83eb20747d141f18cfa1c8a0f1c4df0865070e3468798837b08dcb1b40fb83420fda006c29d2c1500260048f53001a2a740048f53001a183c2be80fb1ec63d0c0de8f6d03860bcc7a785871ed213dc2728e32838700247a981bd1eda3d9c7ae87ef1e8603ec7b1860f1ed213dc2728e38837b16042be957282bb01141258b4a81f715f40048f5326aa0034046c4a5142e5332006c0091ea602347ae800d0d2a03ec12681971eda4dc4ad8802d1e863d8c7a78f6909ca079c08bc93b114602ea006cf37001a3d647b3822f1e863da433e876b022e3d8c24689bb09ca21e44cb898b2bc61b6208bc0091ea6183c2be94cd26aa13d42ac855b16ed023608b8f671e6e00247a9808d0686062c7a781490b6a170c0b4800d1eb215f42df815d299a4d5425c85590ab63da43b58afc82bb3cdc08b8f67011a0d0c0c58f4f029216d42e181690b7e3d8c25b848d185d045e79b80091ea602341a1818b1e9e05242da85c302d200347ac822b1e86045c11c8f4300123d4c30793711ec613dc7b484e517fd045e7ab8055005e00347ac822b068602340a48073111e045c6238f5a822f16042c185c10b860c140fe8302821b090415182151201023630986110b02160c046839907360c0c18e810c81eb15f42c1804503e1023604685810b060c147af80091ea615f452c8049024606cc0ae80f51eb902360048f530c26023418481bd1eba0c847ab81170092063208bcf43001a00247a98bcb032e092c7b38f37005e045a0dec343021902360468f42832f09349cb408d811a0bc479b408d801a00247a9808d1eae043411a8a59052260a2086c00d1eb23d7c0048f530c263d74201818d0afa160c0248485024502360178f5f0b02160c1828f5b011a0c347ae800d1eb208540048f530afa06f40e1810d02523d9c353800d1eb2085402a8f63091a01d44479375032d070e7b3806f00123d4c2df85b526e23d8c25b848d1a4506f60048f530afa1a540de824d01f656c47b18d27043e3db2046c00d1eb208540048f53022e3d9c68f808d049a3d720dec00d00123d4c094c29125b5045e0068f59042a01540048f530afa510c470889500ea11fc24693551ec502360068f5900123d4c2be85830806353c5b38deb03ba06f40918c2902923d3a006c0091ea616042c1808d022e08cc12282d31eae3d74006830513f23d6c1868b66801b003479b80091ea6045c1198f5700aa09247b3808d04123d0c0178f690512184c30885810afa160c1cd83030612510c46e88e1126622544dd80751ec611fc9aa411780123d4c04682890c2618442c08583022e04a41828303063a0e62094c0091ea6) (ReplayFast.packedGroup 6 0x47bc0da870f1432007c2e990b7061208ec0da8f851f120f649ad841b246e52d480a825f09220cd419992310c8a142c2e8441b8d264dbc0c643d9841248a438b911b0836456c2fa823d07b11c5e123824907b1106e0ec88cf11ae4dd499a841a8e1f5b8c715441b80b2106c0f745d386120824028814303ee11e48ad806d04aa091c91b89a922350cbe06a832f216d13ae14e81b506ca47bc275929e88370aec91f850d246248f43e29074853b107c14e423b84a20914129823b202a446c91b915b0d061a9c4a7429d812e1c5c14e434989c248f214ec29d149233245ba88c303621cc420d8e56853b33245ba829d1186174c8f78347069206c464445d396ea06c41b245158a264b9a241cd451a6a3b9c1628dbe812f025c0d684828a134dd49ab4483812e107e0d48b7487cf57948ad43d9983a48da1e9d229134241d2185d5dd1dfa14d478741b383661ccc20f41b39e421cd46f1410f841e456a04bc0970366043c18583d307ce0f6220dc1270bfa0d44ba48e3c87cf0fdc91189f9079e0f2c2fe8de687b306e40da89cf024e282c5d343d3837206d441183d886170c2c08793dd037206d43ad973b01aa42dc19783e707a5105e5ab807116450f9e4c389f70e410f4e06a90b715ce2c5458b8b1d161e2c4c5848351077e47bc91184090642248c8ad89450576537a197cb1116aa030c5cf410f821e06c466489250e62213472b42f19a72351a14ece7f0bfa3a1a0d9c1bb053a1454664892502e206cc20d873105e2596c7968ddf118a2334402891713ba204214ec1bb012e0a74197977d1af617f46b9432faefa32aa14ec1b30ba61cc449283e7065e3cac743880307a6142420d829d1bbd0f9e1f39223036e0f5c5ae432f8bfa105a04bc0970f220cbc387848310ca285c0dc8b790bfa38f43ea8987024e0d449d24a17939e049c70f8a0b8bfa5f9a432c3d90372208e4328d0b1046282a432c86506a233449f88b0e90cb2fbc5fc83c32d563fe443243d999e6335c1fb8cb507b2488a4fbd7c11c022e3a4e7cc570bfa317a4c3caff0bfa2bda387d53f0e1d249674f85fd1d612136be0884c8e631cc463748cbac3a456a178ce011e2e3a7c3e98c6e853b0a5c14d829d05e102ae05582808f2306d43c84105820a186a3c8c48303661c3a241d53f012d0c2e1e88986812f0c2c04b81b51991025e18581b50362025a185c483061606ec2e9c1b71631120e18581bb036e025e04b8bc0882f39fc1e9834b082d0ce63db833886170c2c49284830372341466f8d0313ee273c4968dfb196d0c2e492848303721e442e98c4d1916321c1e088030c4e0c2c61045d39caa049c4658eb302e2174a465c5fd142e3ac23c8ce9f18de05c41e081270f22232a50bc6e12a964e8a492c483124a06e46764925890606e4461ced10bfa3ba2241c8c30906332c4928b0f077e2c22492cb15124a2c7a43bc68310ed2496432892526221b84587486588122c741a88ae68907120c2fe886517c2285c1e08dae942f382c57e81270e2a39ea432c48310ca5ea45cb81711602049cae088ca90cb285c1e08864942f2e5437089c7139e035c496965b2f65120e5e18483178e2e3c57b81271cf60b1c5ac48c396222e742fe8ba5142e230c7494a19a60a15b49184a1797523a4cac789c701ae596c5794a1587862c3a509cb1117560f6e1ed8b8a93c3025480a89e115e527e64fc8ed707823a8a505c3f7244527e61e783db1d1527de682958f19f513661f984d893e747bc88d899d044a587480a49f180b605724f7cc6f17ea1cc62fe8c888e1f0fdc4f7442d8e1e206220fc7311ba9105e20f84170859107e8f7841f23d125c66ce9240910b132c4b88885005527be28a922293c32ca40388b9a93bf277c39987311b75277ec228eda92e35ed4a50442d885a488a45ed2df12e11f8e3f182f9117927663ca89d6937f2a7480a49bd994e0f3465649b396120b1c58d4849aeae212466844238c6e108a3c8cf13058e3732178d23f05e242da375c2390f210ef61de86ea8e7b07cca33873c936315f4a6d96c10ba111a62348492896312c446b49a189ca48f24c3c3f124451f3e3e78be293071f641a492f892f32c3cbf18b1e92ef0b1c4ec83cd285d25c6aaf839892ab0f044f749538eba25da38ac715174d253e1078d6090fb334c66644eb90fa2daa21dc43b09d518b631a862c8aff072c2bf44158cfa1052215c42b2fd1231e04d88c69297039451948db8ec6236a079c5c301e5251e10e8b84870b00cc1c2441189ca10424a0c0db143100d601a8a14927701944b849358d062a5a420c01b13ed205e2f588408e83182440b410b8e8a1d043a4810b0cf124be07293ec9253179476e407bae2601ea48cc21d130524063198d8091cf051c49447c581361f1246dc2b5255923560378e3688171a8420548b186a22fb2447c1f9066d22163f492ee877b0ef41e28b5291070d2465d487d86922d9a430c18110260fa4b5097828bc3178458e48558c661fa4c21485392ba516a428c14303ee0cf2424c3cd195d210608f88608ba70f0446582c71bc114661e485d282fb306c0be406780ce14641fe46ab8e361aaa411c3c3079e3382408c37f053a20ea3fdc5f12ab51b7636e959900f11fae27c84f5089e52823eec5d10fb73ce467247cf858e2d923dfc29309ee13d42ab93548f733b7c1cd47ab8286)))) (q (q (ReplayFast.packedGroup 6 0x2514b528e3084db1d6c91e8687235a00ec00286390ad609b485b826b1146222412b923f0ef61d1c91b81bd07cd09b6022805b0f1e093c048425981fa48c483a803500c20a54074923d09ca2d0a0ecc0fd246241d491e84e50d0e00d48d6803b00c2001431c857301be02ec85b889d1146234c4448257247e076406392370ed657948ad8207846e586a063c6af018d07663cc911a81fb41d491e84e50d0e00d401d806102e602ec91f889d11a64c642088489246e1abc54e80fc83930a8406440fda35a446c0ec8209041658dc8ad40c7849e1662030c035235a41d480a802f00c2081c91880c724524d6c88d822101c642dcb2a8258818f081c80a8035235a41d491e8435246200bc00286390d0e139405d889d1132228c98c8893268e229444489b90896095c91b9533247e25a43bd80d70ad213ec28990b700a6026c4ad80c7019245f415082a522b6488c506835523de477411581c914360e0c07e9434840f018483a9015005e00d48d68005035206c4103922926b6446c110825911ae4cd444a80bb016214cc0038b9284b357dc88d42078916137c67a80cf1df5027613685371769018683a9015005e00d48d680051f0a3e2491e806124620274914935b22360a54110983511ae4cd40588099013e0e1c8be409d800a4054145802f087e13943438bad01763074451923711121dec12b923e80c341d491e84e116822eb414a848b065500d604e875b006a41d40028639247a081c91880eb0f121e0c2b59237247e1bf4030911b053a48a40238e83012a52c4a5a82d505ba09442e98d5304b247ba030c247008a0254048806100b6148c30b815b03190a7683a8c11044e082414391ee840f48f42928349053a037485b809b040e48dc3c6961d22b6043c914935b22360844463410f8912043a14ec349247a0a7491b8bad091248a40238e83012a0b545a1429d8692081e3be95c7247e48a401d868702e702ec99b8c4e813b00d483a80050c7205cc9188349013905ce0758572813b039c1364035a0ea00d404e923c821f137c340932c813b1d6c80a80050c72043c91887890f0648dc91f809d09f615ac16c82df01ca42dc04d80f924524d6c37f40f98cfa13946d3409d8dfa48dc350867d202a00147c18f87053a48a49ad911b0af260d4af78dc52bda233c46b88d90c3e136c54185db090e25844b1896912da1cec39f86d726c61f543fe8207074616cc30380f9013a05ca14ec6fd0d4219f401784e5091a26ec554893110f231d44b0899713161cec38f86d90daa1f5431082310f5e55aa087c4e1021e2eb416c8d66821f13843ad802f0922122c91b92290efa4d6c91f911b0dfa1a2454c4035a02a41d4002923d051600d40769230806b48f42708035246e1da42488ef8806b48f4270802f017622744699319006a48a49ad869322363a6c344810f2bd50a2e31c857324621384136cbc30a722eb212fc4e109ca48c40e3c4a5245102be91f8419216d025e1879442800b0a740dc829d036a001404b825f27ba025480a80af038e46b41368d0c838f06ec17040af853a06d4002809704be4f7404a901502f6071c8d6826d05ae0a2c057935b2d3248a457d8b2d08822caa16bd3dd036a025480a826d035a06ec5918b29160a0cd41e5922284db088410a822f2236456c91b86b50d2a1bd20e3c2d7036a4f7404a875b02f60db491e826d065e45f40e39015036a446c112836b23dd0cbe91e90150eb60a0c88d85790d121e2420d9231107a1c74914426da47a06d49ee8095202a1d6c1b6826d22fa0a4c0e3d35b20ea071c914426da47a0b5c9ee817b1f0a3e24141911b20ea06343449835035a235c46c8879111209b491b89bb24523b04a4d85510b6e488c1b3832e84db48f43c4877d083648c441e8c4f247d097e12f82e5235a06ec0a9425f84be09b4148425f836a097c19981bb13c10cce0dd943b035a0cba12fcdb7247a09b48d681b515da097c04a9015090a0b0c20b425f82f63e147c4943b035a16dc4d9922304be0f3c3e7426d83760ba2002c29d012e09b4002432ba6b648a2136c26d035a2c1c5a185fd169109b61368565035a06ec1978551066509b613681ad02f63e147c4832b24460d9e424973b04bd0ccea4d8332866b15940da8f851f1216dcb9d855120ea526c918834916e62c5471e8bc515ee2aec5e3432b9f0a3e24195829086671f244b8432b8aca05ec1c7827304ea16dc27e85512936192c35287930a7e16ec3e4836684db0b5416e8d5305aa06b4136922302f60ccc1cc881306550cce9118f851f120e1c4fd832b9a9a0f2c4de426d85aa0db47c28f89003e35e485b917d247a02841048d4d18c60ab4474915b11a608fc119823d246e446c80a867d2be5097e409978e847722c46664005853a06ec00291ad053a06b40da823b05ee46b211dcb110e2a273c4738b9c800b001414e81bb16d5001604b829d037613ac52481ad02f600142f6943b0c961d5406a923f216e08ec184820906da3e147c485b722fa09b449b911b11d2234c46f81d92c0a48a48ad849b06560cd419987b8800b29240d6800504772124911400583760c24104817b06da3e147c4801f216e08ec30d838d071645f48ee826d2236097c914841b246e48f43418703000909b61048247046640548ad923d00a60ab4136425f8d1e076400288cf0cae589211dc3090476) (ReplayFast.packedGroup 6 0x1df4002823f2c7e080c00d86f10cc21a542de87531492131caf887570a920a4c17240af805e02ba0f0c0530191058646997d481bf48fc91e8099000a135406f9237082a26444ca9347263205840f0901503e2456c0f3917d0702027c83a41e7848e3c0414186990d36490491481e7305243920f8c045048e3e147c4931700be45f449b90b701ba4e1c79780912c6a04e42f88f3883c3058491f800509aa10544cb9335132a4c641d4899126ea02647c28f89137248a40f0915b043a251c4b99605246237f415c90b709de0a0c13c922283c3026400284d5262e45f483a809f005e02e20b0c161247d06be01c932482c3001426a8415132a234c88d81e120e9037e91e80df137e026483a923f000a1354017816104920a0c9a540dfa47a48fc04c800509aa446c83a803901be05868be809f017222649a389372c8242dc48e8dfc81bf446c0028099247e48f406f901520ea00e412a84d50326456c0d790b7013622ac05c9231113a03ac25788d3012a34944ce8161107243920d7c25501ba016c05396f107fa615c048809529461e240d782e881bf446c344923f20ea07c406f915a83e3026410795f3119e4dd4b0f9605057242dc00f922281bf446c04c891d216e031604d8a20815f5814bb680b2813303148d6800509aa48f404c81f1246e1dac33e80df246241d40b9923f040e456c10b86a72bca02bc85b917d00b6036ca1b83fc82e719f420a8173132e000c99a80b683df4dc491440dfa47a07c491b867d235a1dac04c80c5000a135406f923f040e456c10b86a7015e45f420c95e5216d037e91e8005018a02640f8907501be46b491b876b09aa10544cb8889266a23f40f7915b042e0a8c16741ef808a001426a823703de42dc04d80b681bf031406f81c683e3026454e80c483df016c12b40c7895e031a057c703052e55444714099a47a46b404c92310eda446c344800509aa41d414a8039017605cc451923f09ea222426587230e064c4c8be4099a47a46b488d800509aa41d414a8039015e456c0f792370ed6088c49a95ef11ae1bf43819335247e45f405c8099262502be01c91ad0d12031400284d5041660cc46788d711b24d1c99a88891dda02ba0f7cecf018902be1358c51015e45f208bc02f01360ed45d040c5866640548d6800509aa48f483a802f0176227444c88a3266a0ea446f931911264d1c44488fb022e45f4062923109f21db4af181ef246e19f4117960e83df41d4017800509aa02ec4518889113222741d488df2632224c99a88fb268e045c8be80c524621db4af1804d03de456c02a82152c223c140398347032e47ba0f7c23926e1045e3818117246e1dac0f840c589aa0cd491f8f851f12031491b876b0cfa08bc4dc95e3059e0b4491486d709de07bc8ad8a89053e42dc443922283df07bc85b8a1b054a0d44911821f23dd07be35d870d0a2657fca6c8a490eb10316452802f0ef61abc28a90b700a6026c1a4915b042a0a840f781c500e60b2c062812b02da0d1c1e389c886931abc34a93ff04724b24379433598a2090420a86870d0a456c91b9229248208e40268dac84f30e3413c4333a02a46b400284d5223600cc1109075065f02ecb15889c865700cc440838485bb0254048805f22b6086c16e43298d0e368a187c4a326b5031e3bd80c685bf01941fe42dd82c647ba16bc8d128bd0a763a48bba8517570ca23426f86521742136c6711785097e3ae9606822b00bc13740fd84d65d0cb1740359742566436c400581fa48a401a847f20ea48f400284a9094a011cae3825f246248dc3b4811504da1e5c5e1808926e109b612393708253027c38190e50e4600dc99c4115a46e48f4918876920ea446c08a915b02520a543cb8d7482533e147c48129216e037411e93872c723cbc09c8f38822b084408a95371a4904a601c867d118e05cc10888cb247d001691e80fd245210e401a847f20ea4054017826d03960134a668005235a0a7485b828b2462128c91b822f0ed619f42a5915b00ca4cfcb6780a702510a2e80a9075006a03f4914923d04da001414e90b70d360134a6681cb005e10e423f84e101762274449939125b608241488b93014e0144b67933e800b03f49149075006a09b480a847f000a18e47c28f89051648c425192370cfa0a7485b894b247e1d7416b917d1232456c119937085af0a0c0538386853b03f4914869b009a41d4017803508fe09ac44e8893174208249c8428b81fa48a483a803504da1a6c0269015005e11fc27080bb113a224c9c8820904662e4c02a915a84db4054017847f223609b48d68221306a235c137d335112a02c4003807484db446c80a802f08fe001431c826d2462128c91b8579070a235c99a826b216e252c91f875d2bd909b688d8689202a00bc2708173017648fc44e88d3252608242bc86930efa4c3206fc47f01bd0966141949083b300ec26f95130175045e04f95df04de456c14d86b504724e1c85b40df8076037a07ed075007600d423f923d01bf139408b841080c3137c9964035a0ea00d48d6806101fa48a49ad947f008e571c88d96c3246e00e449a88d7266a09ac0ec90b72462037ca58425781be02420ecc349017503f683a803b00c200d48d68005247a1a1c27280fd246207643ad825904da037c2aa80bb216e2274451809b26322224996844b04ae1c8ca99870112d2)) (q (ReplayFast.packedGroup 6 0x8dc0e340f38b9203ca2d2c4272a9d167e2138a1086730ce43df45078c6e218217dc67505f50dee10e837a8977030c356445d88ba167a15fc2bf11e6141a147ca8129064a8414743c3878612ea1abc37d0b4a04b41ab8452898b188437744538c42114c262459b87de42ca275c4eb16dd16260da919c89d713ac5bc453f8cbe560a285d0630a164742296c1b515dd149e8128fad09ca40e2285c4e5237d13f61088fda884f06e42138b78886718e42854427835a0ce431c81b90a150ce60da81b903762dac577852d035a10cc21392c3073e13f429386a316e62de42ec86710f6e0d443128b13161e25e440185b1139a0ce44ab848d0b11149e29f8be489fb109c52486a50f9236743474433835a14b41cf85270daa166c1cf852716e613f45bc97c108662e6227ec4fd16391b561cf86a516e62de42198b7c8a4f149c5f246ad8c9a52aca91459b8b36062c3d097608d4b166c0c5881505e51a8e2cd818b101e0bca2cdc4270c62526c2f381890316151c277859a8d1f0d94503921a8ce35f045b446578dd2271a322c1ad161516c62f283512fc63ca44e685b11355142e5b784eb8bfa2c2a1a7c34f253d109e0dc842709d62daa19cc3390a15181e4ef89208bf723ec16543db87b62c422e9c795124e39c22dbc7d9278d16cebfe902b0a0116661df8cb88b170f3c50a44eb837206d457784eb035a17ec5bc856596d25c4c5854551835a2de45858e0116dd152e334866b103114fe29f8b1e89d713ac42d974089d70fec275886d0a5b0edc7724523899619da275c52310d2387c0da81b9035a14b41d6852310be21a443184ea8a5b148c4348d528a4714b4291453f96025f045cb452d836a06b40dc885f073e14b429f83ad15de152c66897c11c21152e1a8839f0faa1ff435193f12c764cca29fc52d0372217c29f8b7d06a206e41cf87fd0d4624341e78b088a7f06e4575452d90be218c0dc839f1602149e1a88b1f17d2049cba4452383722de2285c625145d13f65908433163d13ae5d48bab16222bcc4cf8b8a89b717343ed4487892259441c244859656501c597443985762c8a193c0d508aa02a428d426f864e09ba136c26d17b1106e5db882b1789106604d832a882f3bfc7838f130a4e3c7220acc830ba1087e31a884b043d0c2e779830a882301149c843e7831a05d40e043d9895e50621dac2390d2a4e3a069c0d3220a3fa411491a687470684362438f847212bc022865c86671aec1998e288717011402f81c718ce02421c3c8ed11b50d263bd83488707173c2c54367b06a0154b284355803e48821a4c6af0a2907be0f78eca866b01545c943338d7658fc101801b14921d5a17fc0d527da50da172c20d23d90b76384875085a31abc3aa87510b7a1c2ca4489ae852f0a5c7669146852f0a5c107890322150a5e7e0820d1ff509ee91591150452403a13cc70d297d03e604d80f884c750dc9ad40ab815a16dc055425b8d2a4c3212cc84115f20a0210fc38d140107c631b8e80834b51bc0d2403fa63200fa0f7c1ef213e0a5c84d41ef853614b20f3c25b0d76098a0e3c0452cd506be09e833c815f026c05741a38d521cf205dc04d09ed02de0f68003816e000c05d416191be0262094c1a10381037e9a38c4281a7034c7e0822f222d034e1118221202102e64a0922081330a8cb00404188fe118a002c099000a135491e8041246e19f483a80b902c208240d7901501a648c427c87690d363c04ad8812922f9034e06f8099035e4054b0e915b017201140b08209000a48f4020923720ea1354075878301a6068c85b917d01360ab4b2088eb266a4c9401d81c705b906be0b082090172001404c80df247a010491b907509aa00bc10e823122b647bcafc9317043e42dc8be9223264a22cc63541618172001404c80df247a010491b867d09aa058480a961d048e01148ad86a7035e48c427c87690d363c048be870305fe1c8c85b899501ba016c1d4809108fe1b620d7d61d22b6091c075878301a642dc0d18dc922f9068e14182e481a71e0c075851301a60ba20b0d23d008248dc83a867d005e05848ad81a324621da435641a3808248dc0b0915b0d4e001404c80df247a41d401780b909aa3e147c481a3216e026c07c80b32452227427788df12e64c2c15b917d24460a0c1c6827a8347026406f8783000a010491b9075005e02e426a8f851f1224bc729825922fa4c9444e88df263225cc4dc82ab2452488c27781a31096186a0b0c09901be48f4020923720ea02e411995f9262e42dc8be80a101f207ba05cc041246e037c04c911b02c215e410888ca808348f406f8099000a1df4357907504f2010419d82d10132037c104869503ca45f4357877d067611fc00284d5005e4c9444e9319082207ba020c2790412001404c80df03ce456c83a877d247a135488d820f202a01048be82930e0606bc44c9347122242dc06e82e48083079c8ad82792236083c80a80050132037c83a803913e60824357877d09aa4b9c0f890b72592026c37980b90d262274020922883e303740f84279800a026406f81e722b641d4357877d02c2446c34a8249067607948be827905a3405406384ab09f109e600284d500aa00bc13c889d26490796141870d03c909e623f8893172505860029075247a135401c92f51a490106020816084af094c0f8c42905d1079e06f86af0132) (q (ReplayFast.packedGroup 6 0x9d4170427784ee0b8216cc2d905c10b5616a82e0852b0a5417041df83be0b82139c27305c11c8e0da887488db0f1423647219a5234b402b8c9481bf4dd406f471f8e1a15e200cc0192e9504e600c81388e2f00643f546fd80321bf20c1c0190305061600c818487eb00641fa413b803204ea0d7c019035d07c600c81f0834b00640d2470b8032221237fc0190f550f8e00c83e28deb0064c2946f380323a920cdc01903351ba600c96ce827b006409e46d7803252a2355c0190e5519e600c951c8ce70064a83464f8032202a08dc019023518f600c93ae8c7700649db45bd80324cfa2cec01925a1166600c92e28af3006433c402b803200aa2b6c6d70ada089c114900a8adb5044889456b908e16f22b1c47f0de50f0e1e1973519e505fe00c85d103e2067c0bf41e390ea4b12082c1e30209136e26d84b886cf00cc10783668a7b1bd43a782190dd1143e14f837a84db09b43fc850f0a622f02287c7f91779134ebbe82e088fb106c531442194fa108451381a913d1108602b842088370ec420d4421884229da22ec18b0afd10860dc89e8851b0a34170441b901a60e21d6c3ad2eb239521d6cb7703520eb4665435f8cbe0d7a1d6c0571cb90d2e491892b01ae4e9c7308198851f00640e79546805324e4ad787a91061009e1d682e0804304ac1a5828e80333f7c53f80190052009c01089ed00ae06a438b4417879a51b2145c28b0d550b4e16982e0876f3fcc24691ba875f122480d439185d246a21aec3b705c10a4614882e085270a4c170435b8782166218cc5dd0c7a5f42188d3692f610c2e084856285d70d9413042e185d632a417080571ab90bae0d48b3e85c7175430e831085c33b946ac41bf8c420e84210419d88d614bc9fd4189ad8a52744eb87ad277e3b84bb0415393b25aba00bc2c1002e013a09cc1cf2abd047e81a820f22d104463b1875f22564594107903081a72efc8ea92870ede49f2055c0ab238247243af91ca815702ac3b48763239d02ae20b91c2809f5a043b3876d2501005e3b2876f24ed00562f5815301a61bfc08881390afa17ac00a87e90ba21ae442a866905c2005c00c871f150e047c22e835b06ba16743e0815301a619cc00988170312013c28781b10afa0ba43c68293104a0a0430d80ab07210446170857d0bd604e400980170032205c543811f08ba16743e0815301a6062400a80110cf2202c30d86ff05261c34088851f01c20672088c017023e117400c80d30bd6054c37f974b02721c7c1ae835b009e00442be847d1b4a044443981bf05d104462f580d302a61bfc08881390e3e0d7416c8b2485c3034c0a9811f08ba013c40b8019002e17ac170974b026a1bfa170c57d0bd604e4543815301a6013c40b801310aa0b8c14a878b05c10b8e2b481bf0ad904462be85eb0272005c00c871f150e047c22e835b06ba00540a980d30ce6013c28789d3102e004c088897d04f604d4ba582e18cd20a4c63e8280826b03b4324813484f72354c23864f1f8904460d381b10afa17ac09c8a87023e11740a9804f0e3e0d7400a850f06b6274c08887e72e4a1f74174897c8313134c33c871105250446069811f009e205c0da8af90daa18ec20d40d382a6047c22e804f0afa04e42f5871f06ba0054287859d0f820d6c54389d3102e06d40d3978b03624c1c6a98d0d0222034c5a08d5882235c940c4953e81a70d741ad80d310e615cc08840d3aeea0d741ad834301a60b844be832104f60b8c1758feb18c23f92175c3ff04463f0a171ce7d07fe406a13dc27b05c608848c88c6123610b8e88483ff223d09ee1178229220e318488140d38af2034c3c5827a831315f478887dd05c60c620a9c3b7023e16744138829084e1174027857d027217ac38f835d002a143c3e0835b102e006400b8013036206242a384d30cf21c2c266856b0f1a0c2c088c2eb02a6471a00ac11f0b3a17ac543804f102e00b400a81470b0a1c84414853d075e4ca47aa8f511f3e3dd407b868911ca044229ec6330c6206c42b5853d1f311c86306978a89a719a442a84d287230e441a0471f8bd6047cbc3471da2aa46841058215042e44448048a9d24211c5e5138a2b00551c561ea8db08e1f0eacc1547099c56537472744d9836e136204ec09d16e918ee02b863a8e0b20bc8b3818d297220cc4048fcf131118ee31d861f16291c062f59371150e36b475446ff950e0a5226cc1bb09b11bf6ba9813c8c772c8431d8b0e8deb455c7ed8225220113665bc81ab08cd0c4638d8311288d0ece26c828085fb020c1d94185830a060e96f818300560e5c17e88bc8ddf15644e246d98db21c12374c20d1f991b66bc195f907d11b5e8979213044a40d236accc928ae395a356cbdd00ae2c7a352c05717d9119e5ba805716150fd69d794ac830b0614011846683ff08040ff866b07e91a8e6828f150bfa3caa178c2f1193d1a3e844881d211d19f658685fd170119d63bf95fd2be25862186c01d061919c6c0a863e8ca73b7c42b463b8ca62c22314c63b0a721b44c0a44178eba47121f0c5bb0fc218a20c0c3e103d6105a09dd803030204eca37846784e6119a312c57d12b9162e0be87a687c304ac1f043db8b160f6a303c75b0c0d018624580608b6f109cb644417869616da1a7ca07069d0c2e18584168bb300bc135425f8cfa097a2d8c14318a511763e1845c838f) (ReplayFast.packedGroup 6 0xbe41b5831f0ef20ff4379805b03be097209dc10b117e0d2c5bd810b02420d0c0d3813b027e05f4188413b86962da2090c34b02422da409d817d877e060209dc13b06960484bc9813b0216069c09f97b112ea24b4204817d06a20d2c5bc417d8216069c1a58aee827f177c2ee8c3a8277009cb92834b16f5048608581a7069641045bd9041102605ec1a58635004e042c726841d07da04fc2be854713f61c440be8185295e53bc3bf88af0afa05ec210825909f20484374859302764e340d241858fc24a541f0417d87da39343f39773030904fe013810b07da3934310904106960c1431f8975125a0f5c18994af29de1d243a2877902fa04fc0c2c3e90db24d741fe413f83020fb4013841d102605ec1fd8421069e04fc18183e50cc62c940f38261008a04ec0c2805b29250c4e4b68967004e107417683ed1c9a0fec2e787d10fce5884a49834f003a110c1fe8975125a25a4484874903020f14189840d054647e2221cdf92a9a37ca1f2c7c9068a263438e43d7804e0fb420e881302f61c4c1f287e1252a06321a5c1a9021718e4085418183025d1c6c7418183022d3a0c8c2db04c106060c081a9195d060602b8d928217134c1eb810b0886060426983d702160d2c1e580851c1a397c0c8434b810a37e4098862107f602fc71c81991c8a0d2c05e872716f238ac16c85550a6603bc0d8806f18760d3c94c434b810a066472283cb304a0d2c06b834512d234b40a8857b18761fec715418189a60f5c0858181088702146c94181810a06040c8c5a7187506061e580851cbe05444b480d703223834bb985048217333426983d702161d2465797d112ea24b44b593110c420604bc18cbd27061c1c39d823a8217134c1eb8421004e0fec2218caf03020fac52497832f0a55543bc82f91616042c22b8cc71b321f24a3b843f0d3a4d0c0d88cc503be22c41b5920888af05ec2be8b4508ae13e20c0d7d112ea24b44b693bf12ce25a44848cbb078a11b418c834505821cec64a82db03022fb2221c4d307ae5f444ba892d12d64c443108cbd27061cec4588707195d0f5e2d58cce833312fc29483cb01860f5c0cc88f10b5e110a237c61f10fd0b8633082e0812f086c04b445d86ba0a4a21cc4210d55102e0e7846e83a307443d185788717167430d4369ac1a214a0f5c1f9071505ce0dc855102a706ecb978589028e07ac2ae85a5084e06e443d84f902e6012c33b82d508ba26645be8b7916f60d440d68109084e4fa449e8b730bce062408c8153161e2c3437e87f10e1507ae39b85ef0aba217ca4d9731084e05cc27c82d526aa0a520b9c1730bda06e404a85e703761574213864730aa19dc291887b099213e4025935518da1194149878d0cbe0a043ac974d06d2080429e8b2482e7157427c9371084e157443d84f9009619dc264852330aa22e40d68737037206ec2d284d5052a0a4c3c38781039e035414086ef08160dac0dc8173050a07ac38f8fb1200a401c7d388ab200107ae371914e82e707ac0b990fa8817183c21386312ace136c2c6813d0ca20cc452f41eb83d610e42d48faf2132424c248840a8b5316a47e48fa51f8a22ac7e545a9843a16a221cc1eb1f8e425421c912c8e3f083c2d44173a09643f487f817321f1102e84890971f5e087420546ef884e15740dc887b09f2012c04a95bb0dde50e2371d053229a45440b991528877405481e881d20710c36963830d0875195e0ee82948b532ce45948ae9160a2cdc59d81892e5a52722d0c6e3296d037612a80dd05d1131602a8f3b048111be357871e88a7224420fc1ed0bb10f5e06b89691192252475a85a128c10e9e3ab89c2873f0e7c3b3876d25190e7e93d876124f903668cd875d233d008e011801d01b206a460d409388fe024a0afc48900761a0426f815e86ff2dcc5cd844117390df6244868103b10d063f68f8c860f220494941ff863e07fa14dc63b0c3506ae07181c081471f9c1a040278146109c72b8307186e06ac0138e088357028c21384d91c360a6c664971303550c1e05184272ee10a6e21380a3083d06ae1ae8e588147009c05140cf8bbe20da051c0a309b236141ae829b019e0f5c26c80a31c42397c1d38c2c819f033c0d480a316d606ac067429b814604b626c8dfe820f041c01540a3804e0d741838e630c421cf4067839f1c1a0f044018e5f1876028c72796b50f5a131432b88208147200c4aa8171078218842ea92a108de266c229896901ae24542d4930f123e0df41bf80a3025a0a6c62593992c811d1e7328e4f2c46383239fc08927211cf618381a916f10c1e39e81a9004e1cfc2ee8b690e8e0c1c188474786ba2dea39fc3510e7a069c0d48aee8e7b015c06743058baa177c61a40cf860a033a39dc7ad2d6a21f2067c35d2862109c66480cf19991a965f6830583622c2a067c305019e333a182c6a5060a033c65f4305804e033cbe88975125a0e7c1a88409060a32ba25ecccf1cce30f4b668e62876320341d884bc8d8f1b1c42383328e4b5d0c19a46d7a66e1c92055c7772b86190a027c47b0b61005e05580170ed6013a170c66909921b5a13ec43f13aa09f209cc13905c11bf637e82e08307060c1704185830a0b8209dc13b05c1096612c82e086730ce417046ff8dfe0b82399c91b05c11cc657c82e08e57217417041dd83ba0b82144c28905c10a0e14182e084eb))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c066935903061d34439429f804e0384148907301b6404c8d4810b25ce31cc9ff86af24424564287923284c7009c0708291052a41cc06d9013245a46a40858263062a48e49738c7327fe1abc910915924660a7c248837a862b009c0708291052a4d6c26a826320e6036c809922d235216bc8ac81a9062916be3b3802f042a05822d5c0cd030516a6357887310ea4aac41f87328aaf4d6ca66855704cd058615195e7059e001c0b088f88b4f009c2d2c787247914260138209049a08d49199159066a118e013847f091a118c9134499a2b20a8c2848240878b009c10a822f22b22ec491940b7816e2242095c12b058e12641e2940c8b1b10842bc439d873a2cb22c4d02109ca40a210dc21b1f8e16242dc8fbe8b1308a43de45839c8622642ec44c18a521304ab54387870e24da208c24b0821160604d83068aef15dc94392850ec24732183c039060d15de60c91d10eba1dac8ea456d8092065a2aec66b0cc6193c4184559a66a17622abc5bb29d915564238871035a0fe21f2d05707ca42243b590868aa349a43b59264875f0ebc80c9243091a491a1d7c3af202e124492243af89160eba29ec6650c3114ce3e087c30af1148e38689648a0b46a491987652471140e3b4876f2351133e6d484cf0ed61d8492944cf899e494226ec7690eba481a26dc40509be15dc8fe44318bbe10c210dcfc7044e086a268c8432f45133e3b29254897f15f452d42d98cd6198c16c82d30de112f64f78c7100ae2fca0f4c69303d10c0642b89cb060101ce0178072867b3c4419e44b780761a1c272933a88db1e1cbd744618302116e163845782160eb2221c0272479109e013907487cb410caf2908687c305e42688546814704f4051439f873e47448ea875f238d0f7ea5c882e87b70eec4e583d087af407c4a9901c879f4b04014435d86ba54fa1e6c85b2a7d0e76595853316650d2e1ed964514250ce6b8d9344846344bc880821d1f99086e10d82311f750a26577812702562c32121c02722f907d601391ac80430d442ee83c50041062e2be8583249d03d611982e8814b02947a28f4909ba3d1a046c02714b101de07a8077004e062a03bc0f526e2023440d80f50afa533434d85810b7e16d426c80770492091c25c85590aae0a243e68875000a07d47ce4077867203d42be94cd00ee090c130433989b215f407a94cd0b7e16d411c8237097215641ce808d10361a6c19c85810afa1f341a543398c2604ec2be80f5009a0f7a046c027011a15f407a869b14b5023607a808d031701342be86130b0622340c6408d8afa03d4a6686110c1e16fc2da83cd1062136404684b90672062c22d8557050621d47cd8f9d1f463dcc3f7876b1e6102362be808d01e901de307807686730f342da8611106213642be80f5299a183c2df84b90522062c19c84131f363e8c3f78e62879b03d4251857d299a072c2c093710dca1c5a1cec5bf0b6a156cb8e4353ab822ea20c5c4d90afa03d4a66860f09ea116c2ab88751ef503d6309813b0c2216042be85830b7e16d4024812301ea12dc60486ed0d2a1f2c26c818b036220c41a5c57d0e4636747d1432da0d21d74836431388c22cca188d1ed04364562182c17b0c365a2460b4303a466404c11891ec85e7109c3e496f30cc60bca0f3c181065a32f41ee8de8830b15b4390413f901a37c4ac9412f827a5084015410b827e04bc08581850372386a0c2c10b027e061465f80571c3d06160d4812e827f06dc097c10b024313645b5410b82422de4090810b16fa06145bd812f027e1ed20c2c12f024206140d3835316150616090810b16fa04bc0138b79030a2dbc0f38b69191a2b9430e852516e62bc443d41e782422bbc5bc835102162df43ea812f0bbe009c96087ad0fea04fc2fc418582422bbc5bc810b16fa1f54097861f2b4e32344b68b6912ce2a943d6976a82fb009c38241539c8e0e847024021825610344c18923124e24ac4848967277e4e9c18b87f72f6219fc010414d8bbe3abc0a8413f879a0602097c12102e62dd2090c121025e1cc209dc027031904be085812f1cca06a466681731cae06c461d8121017e38e4b7589690a0602f41e78a57073a276c41d8729084204242828555258e25fc28f8479099e1ba4384412f836204840bd810b004e04bc09d81b9186e396c1e796cb031a22d4770413b835204ea097c1a900ae06c411d810b19a204bc66788490f6904be0d480570242042c66885dd2ed61eb4a8f88490bf104860d8810b024204bc0dc8e5a825f048408581a919a2015c7324121835205cc090812f186e33243e98e56825f04840d49187027e2fb40a68cc70c3a04ba0a6c1a9144a28a40138585029a333c6668eeb15ca187c2928153198504fe09081a90216009c0b880572a421b4c3a1861f0a4a04fc25e8e3902a74f5c30b8da0827f042c3a3413b82e63322097cc8d199904860d48cbd02e6382402b8e0c8217054c0d4813b02160484409817b1cae04fc61b802719921b54093812f031a39040849677116a035c28081808243042c09d8e57027e30dc1a884d31cb204840d48153821604ec5ba413f8276042cbb8413b821606d40a981ad149e06e40d68b0b0372054c1fd8b7911ce2dba090cc3719925b84704410b8216069c09082db0242042c0d3834b07f6009c210814107de308c09d8e4d083a2924bc197730e26) (ReplayFast.packedGroup 6 0x1e2c91e406186da4ca201ac027216a44648398295052600d403080d1202603240138789002a0ba42fa820922b2581420f88dc81a3009c14a80610f12005412a80b505d101860138295002a0184104814880c3009c030922724664464068901300a6123460740d1804e0a5400a80d1047a052605a81488327009c0acc01502934bc491e40d1804e446491990730072456443b9604816b009c0644061804e48cc14a801500c202d480984a504a20a1a064c42f247902d6013907308324462030c027223248cc341907300720a548f6822700c2404c02980c921c6034403a847f016a59cc91d40d1804e44648f6822720e600e416b88908193089c01c81490962517a05ac02723da00e404d8a0f11ae4cd491e8a450269023e23f967280c3009c88c8015008e1294b818c5b22b100d601381cf216a41cc04d8729002a48b427f8035202601849198d6302be489c023808f23da089c05a9159047a02ce1868b2e811f009c02380151efe3e041288159061a2cbc1089159091e12a432e4061804e00d480990b520e648b427f80390136064c8ac8059016a0aec10680c923da229c0f68061244e01ae26f80b280c312ac2368442806b009c85a922d09fe41cc04d8729006a48cc035869300c211fc2d38e9b22b2083c05a406b804e41cc9168015244e13e426b84df258e2ef2030c027245a1a4c0308209041e45642d3938e80c3009c85a84ff0e52005405a9159047e12149c740358d061a843b18229092200d200ac0270416404c103806100d648cc00a9119036e42d402980ed245a41cc01c848680c3009c0359233002a4464103822900c101ae013801505264464103810b1efe3e04047865f0cc21a440689013056a456411f82010406006c0358281055a08948f6826f0dee4b042f6842b24790ab6013808f040e06dc00a80d120261a4c913867b20e6446401c82ad21690ad60138207036e42d48398015223200e4047867b0d26489c0689013041e0ab6156848b09be225c5d040d1804e005488c81b7216a41cc04d820701d6064c9169159056a48e405a80d105c90ad601381b7216a081c0c9915900b203ac916808f0d26489c8398015223200e4085835f09f60ad415b92210ad648f215ac4df013603241ca88a681a3009c0478693244e41cc10380eb245a137c0c991590dce06dc85a8729057613fc6e5971508da48f2047c20705a6009c1038061004e06dc85a810b040e25ec8ac8015223241cc04d820f011e48e405a82ac811f009c00a91190216081c4bd9159041e41cc0db90b5135e11fc91e8ba10fae224491d88d11b3500de02c82bb011d0056013810b002a0ed40684015804e0b6415a90730416404c01781b7216a014c01b90e3009200549198363070e01d4bef8462870f026c44881ed01610d8e01381b7216a082c809801520e6081c34d9227091a2e8444889331d2a0ab216cc02705b20346068915885b3009c91c820b202641cc10381b7216a4c5c8bd89370ab223aa15ac027006e438c024820702160d7c068915904664e42068c0270416404c00a9073040e06dc85a82830b0645ea05ac0590576034201bc20701ce009c10382d904664c5c15a923322f641cc01b8015036e42d404d8f81202603b49168387092248e45d09619112201a403581ed126602d474a84d5062b155c91342d9804e45648398037002a06dc85a809b040e0a0c8bd8e4326ed082e0738206802b009c103801500c3039c8094015804e082c919869504120ad48ac821923da081c26c819700c25d1416c83632e0200543e54061804e4dc49138207036e42d4839809b24761a2c03082ac856b1a54158c10b271d082e013806f041206dc85a82070d8608741819159262e45ec1058180855b03b4916420b804e0ad415682b1247245647639220840f009c103831522b1081e22b80270416081c28282390529082e01381b7216a46a410392390552042c10592330a0a34641118217045e08b488c9159202647b40de865f0821082e01391a9021615a48ac84532026143c1058213223247b434a8a0909b20c6c0dc971b0e6621d491e4453804e06dc85a80592352081c91c82a9021601bc10a961f1a322374470876703da225445484528ad3009c08583b50529143e01381b7216a01648d482072472581446e88e103da225445484570ece48b40748453804e404c91681b7216a46a410392390552042c839809b005e2e842db80c908fe13ec5228568840f009c085831522b20ee41da802707720c548ac91a9036e42d40859233040e404c029822f20e603bc14893ff0a9e15249ad9227091a114c5c945038ede115a1dcc02705290c5601391a9036e42d4162c2a103010b0e34881d0853f211c91e41b781c606da131c21500aa0a8c1dc41b7804e48f4013922d20e6098c91384df01b6404c24584f9037206dc0708291014e0a548d4857f02160a7c6e68dcf1b8e36e42988767096a0b246e592390d2a344c06695ff0d5e148c32b8182853f009c916907304c6489c26f80db2026122c27c81b701c20a440538295235215fc16187670a060b141639239246634ccaff829f0d5e148c34a86570b550b0e013922d244e137c809848b02163be476984b505860ed4001872522b1098e01380e1245a46a413192390ece115a131c02704c611fc07082950d3601340dc8291014e15fc08595ff09b2)) (q (ReplayFast.packedGroup 6 0xde01c945e806b009c0009239247a00948d4878109aa48cc357833b223241cc01c832e804b009c91e80012472009491987790b51009601382c1004a42d401380012472135491e80151efe3e0483982950522000caff889d0e620bfc98c8049033e069ca5890131372489c9aa96730b265dac268886e804b009c160857f09aa48f4000923920e60a5414880030e1a227446f9319112607348ac86bb04b206f480989b91742489c248869b2ce648b42bc855d0efe21d2000c027006e009400a8f7f1f0201ac80980450002456411b81c70cba4e1c2f881eb2acd0006013802500d6404c01a801500020a0c123917b055e2c8a000c02720e600fc916803523521d9c15182cf11f223dc46f81ed01320004450406b804e41cc01f922d006a0094037802f00e6456403591a90ece13140b0847f091613549ad922680d7009c012828300d645ea039c027006e41cc01f8035004a1ca400a807323520a0c119891d270e45ec59196390d7e0acc1939221028202cc1f78739167502ce013803f245a4a8c9198035004a1ca400a8f81165e057ca32831480e7009c01b803f245a00d40128729002a0b043b382910d8a01cc153809183424882039cb230dd62d7a01bc02720e600fc9168035004a1ca400a90b5013613fc01b915900e6404c0298a2d22f60a0c8d4876705520b3c21e81e080e7072c0228237016500fe0138091235202d48f6803509b200540398b290802488401f9159017242d41548b22807f009c04891a9016a47b401a84d9002a01cc59480df007e404c839802f05460154131834726bd037e0138091235200d426c801500e62ca406ec2c7164501ce26c8073019300545b54073804e02d48f684d9007e404c04891a90a4a00d40128729080216dc91080c90a0a08e48ac824100aa237447081ed112a41cc01380150bb201cc85a8147025103260138091235248f4012801501921e1411c915905462d7a064c027012246a405a91ed0802488401f9013006a005413080b9216a0aa401391a920e600bc167938504d502e601383a3052102d6013803f202602448d48035004a1ca405a824d046a141424c40b58a4a16dc0138035002a13645948343012246a42928b33016a2bbc2ef864312ea24b420482a7164502d601a8015034e017e5828057166d00fe01380910522009c04891a9006a0094839805f22b21aa405a80b9216a2a2404d88dd03da00fa05cc01513e1017e0138025008a02448d480350e5200547bf8f81046e017c0e3865d071e17c423f84a52466141491386812c12258c47e8271216a0a3c099848e816b009c8398091016a23740f680b9216a026c01f40b9804e024401280b526ea23d48d482a323da011401a8729002a016c4a0922108020b34282824f2c9902d601391a90d5247b401a81fd2c0a48844a090b4812300941418027004a45ec05c82470466404c0359158807f009c01f802480d7009c01a8a37013e41ca01fc0b1000600ec26a95e9244d00d60138035216a00fc0129073050645ec035893711d64cd404d84ff01620004516406ba45a009c10480b502b100fe01391a9041200fc809806b23da08b410992332c664562035c027004a00fc8098411004e009401a90b5235200fc8098729002a1a5491985052bca456402f815c807f009c8d48025045608bc10a91ed2466456434a86b5141a0c6c0139221041203cc01a8729002a136401381ff06725c6c61183db069500d60138209006a404c01f83c5235100fe01380352026082400a803f123a456410c91ed0852052201fc027006a404c0128209002a48cc181821d22b24c5c49d81ff22f648841c9837505662d4a01ac0270412009400a8f7f1f0200fc0139073004a00d40648209002a0a0c8bd809f245a0114797805b012245641c088eb266a058c18892330956489c01d806a8193009c00a8209008a3cbc02d80910be23dfc7c091a905220a3c099848f22b2085c54e9232806b009c8398015041200940228f2f00b602442f88f7f1f0212bc2509233006a46a4116821723da45641379638806b009c1048025002a3dfc7c0828322f6027c01a803fa70e07acb1c4035804e00941048015050645ec02d80450122129491384af246611fc8ac83110702282469588e9247600fc8714025804e009401a8209052a02e605a8192807b058c8f64035804e0a540139073004a00d488c8015007a48cc3c4891d04ae456405c88dd11a257da05cc02723da00d40db9118807b009c26c803d202644641c288cf26ea032405c80248193009c149803d2026009401a8729019245644b982b906a90326013923d08261e2c4398807014e00547bf845505be199c48095ce817314942db403d804e00940648027006a009405a80b9007a48ca05cc78901b900f601391190d0600d401e91ed016a00540eb88cf26ea0ba411e915901be226c05c917a807b02d400a825103a6009c88c80351a56438c01e8025039e11fc25792330d061a844f241cf84a2005414341498b4a0ba2012c027029248cc0129013006a48b422b810b0ece46a405a80dc8293009c916876308ad00ce01381d5223100960138035223201bc01980d12352009448e814922b247b414b81d5004e446401a88cf26ea06de44d8354804b009c91687292466358c34180248293009c06891a9004e00542d2825681a3009c16082948193) (q (ReplayFast.packedGroup 6 0x10ea09fc027027d00a60138028838f009c2bf4019804e00620dec02727c1060e01381828377009c1f341b7804e2d120d9c0270dfd069601386508347009c2a041a1804e10920cfc0270839064e0139166831b009c0f74173804e39320b2c02714090586013829082bf009c578415d804e5c6a0adc0271301056601398028293009cb384135804e1b22094c0271209045e013956e822b009caaa4111804e210207ec0270b7903d6013882c81e7009c90f40df804e487206ec0272451032601392248173009c41940b5804e20ba059c0270525029e0138f7c812f009c1cc4095804e0e5a048c0272019022e013922a8107009c8384081804e0e6a03cc0271ff501ce013923680d706cc1d6405f89965c7a010c7d90041016e013828c80b305e422c403f968e044413d403d88f6174403486c0806f009c400818c806b40e4942821d22dd00ce58785d3161900160138004804b0a8c0d14015804e0f32003d4ab0a0100060038173004e001c00a802500022dac433923c8003009c0198007000248e491e8847037621b2012c0270066000491c83fb004a206c192923c804b009c0038015004a2f7c5b08be5079a2f9c0d685e0804b009c00a800707f606d457780330c72000491c8f7f06a200d41d68755247a21b401283f702f64b04406803712ba1eb42fe949d179100de5908b090faa25da01ac0270066000414f92388067009c0198015000e48840d68b0b07960602019c00703760322012c1ad000f1364013923d002a001c1048037072200cc0d38027000e082491e8037004a000491c803524661f5c01e9013042a08848ac83b5223100f6013923b002a0f6404a95c7245a11fc913868b03b241ca01ac027002a088c1178217006900de0138001247200543c08779235248cc1178217044600f401ad01322b2071c88c4033804e001c91e8001247200540e080330f021de48d4803d246500ce0138015000e08245b583ad05920e42003c027004a48f40009239002a00cc916877f000e2ca45998b2d166a11bc4b789a301ba1dca003c027002a000491c923d004a00cc916802f216a1dfc00381c10ae611fc0a3808b202601e444881ed0bb241ca019c027002a001c0e08025247a000491c8f7f0a4a00cc04e831304da145c23886af3022211c41f84970e9621d491083d1106205ec16195928067009c00a80070382009491e800124721e043bc923300660e7432b8e832d86489c5b9837f09120df45898bad17664a74742829d175d00ce0138001247248f43bc92330eb600540e0814708fe00cc01a8b3302ca022c36e9012806b009c23f8147002a57ec04590130dba015c58b8529162900ce0e087fb00be2cca003c1a7000d00be3bf856e800f009c00a8175031e009491e8001247241cc01780070afe46a414a8291038e1c348ac80330efe1de4916923306fa00d491390b50d36016c3a095ff0dea0ff2019c027002a00bc91e8175000e0a540e39159008a0a448d4857f20e6063c012800124723dfc7c0803303be093c9198035216a068402d8741014e57fc1fe81832d121d344384035813601641508eab039900ce59480dd1669001e0138001247200543c08007039601141238f2f18aa23fc0d24007804e000491c961d22b241cc00a911900720ba4128825523da00cc91988cf0d064dd418380070136025c040402f804e41cc00a8025247a000491c9013006a446414a8781005e48b404e847f022a235cafb402f804e000491c923d0f0200bc00a894b0ae642d423f80fc806b009c00a83e7004e41cc809802f02ea009491e800124723dfc7c08035113a176405890b5013e5a848bd883f2bfe20344374035804e000491c8f7f1f0200540ba92d5202641cc012923d112600d43c080f522b20cd423f8135006d00d60138893009204248099073002a2bbc91e800124720a4401a92330ef24e5c11c9159066a11fc2b98037813a48b201ac0271126237c809923d000248e400a803516522ccc596861f0bbe18fc4b693bf18722c9c74e91590d7657e42cd83e90ea20fcc33a4035804e1b0c0e59013000248e40ef84630a122e8413090b50d765364aff87e30af10096013923d000248e400a8f7f1f021354012847f006a41cc001889d11a6237c98c8893007e00dc88c81cb00e607041f3817525aa01ac809811713720cd485a922722b2113c22686bb2bf2536411a857904661f8cabe83b3052101ae0138015038e4564353809100a2016c04181f3216a01ac15091a88123009c00a95bb02ba091c8f691a9151207f4040c091216901ce01381cb08fe051c03c901302b6011404085bc807f009c01a923d000248e400a820900e6070401f803d804e08bc116803d202501ce0138209002a069c03591a9052a08bc10b9013038e4562035c027000248e400a978c807f5e348d44035804e00d40009239247a48cc3bc86af004a00547bf803f302220fc1b494e30946200201fc779166a2ccc3eb93b316e64a844b789a30ee214942989437165d00d60138001247248f49198209004e1f5c3bc8875261a1a4ca6b4025804e48f40009239002a00941048027006a15c49b882e9052900d601387810efe0a549b884f8804b009c91e8001247200948d48781006a009c26a801520e6000c44e889911a6237c01b911901ea0a0c8ac917b1c8642d400f82e92442091c15589732025) (ReplayFast.packedGroup 6 0x5042cd94b3084657fc0178077013a00220a3c147016505c6055812102d6029e5b78b7516ce115c2618180801300247c58371014d051e019863502a205d400f880707e6151c5b9816b16f2051c055812106a206ec39981090f5a263c5e08623116e36d20b5c15102ea2de4055801f006604841a885e516d2201c31a813b0e6604243d6816b08ba0ee416083f30a8e13dc5b9843f131e163c5ae8959077e50220b5c01f0066201c399815102ea18d434c84bf0c360fcc0a881750276007c01988070e665ffc49c87ad16f204842f2816105820914a5d83bd13062d9a0a8c147038202ae0198015003d01ee00f835d00672de45b4807b16fa00cc090801f015605f4095c10b051902ae646861f16dd01ee5ba803396fa191408583ad02422da40da8aef274623344ee952d0301007e0198b670156051c0a8801f00f6070200fc12102560f1c0b880ab02420d1c0a88033028e0a245bd8b790fb2070400f811505da0c5c48489b5254e55340b58b7282e3054458580ab02420d1c0a88033028e0a245be83c916f65abc4eb890b0fbe1ff428c82c528f902ae5778151161602ac0ce818902422dec22b817116d102ae0bd80ab16e6047409d40ab831204ac08580bf02424a844b5894312d2035c2ea8b7b0c4200cc4f58b6708ae279c5b7818105ee0bfc95298250a6e0b8c38d828b015613a40b6816f01821a843968681088906760c481b5006604840a88b7b010a2c3411f8318831306d45ba412b82a22c2a019cb7902a200cc57781b508cd01ee090812b16f500ce0a8814703822de4090835116f62c2c03d817b00660c0c5b9403382a2051c0e08b0b02422dec03d817b0c7213ac5bc818916fa00cc00f8a49033a1924179899909f10b8e3ff87b305c5054609081ad16ea2dec0d38aef061a115c0a88975125a27440c0430d96ce04845bd8311034e2bbc0a88975125a0c345bc835104aa103a186c18116f60e8418881a7035a0c345b48b7d02160aa4524430d95de05444b4936306190c460d68b74861b168c22b4307a7ca51a217ac1270bbe0d34b3342e588e206fa13fc10b055108fe3d681c12d6a2dcc3db86ac80671eb42cf8d9d02d600ca0cec6390bfa06d457783512ec2042452e865913821fcc22b8b6f0d9a4ecc0df416b835a2de40da8aef0bca18e43d697612d32048422b8b0b0212061c21f812b09d629744098625276622ec5b881bf25e60672095c64500f72de40da973d15dd00ce00a8b7a803f2de40da8aef0bca042c31c83bb002a04841a881ad08ae00cc58f862f024e17f45e3807b172e05ec40983eb17120b945b187d904fe257c4c185b30256248c49385ff02da1e745e982f512ce4efc494801f120e254429d407b88c21252019c12116f206b401983eb16f206d42b28aee8067115c0da8aef00f65cf40da8aef02d62dcc2f3803282d70d4411f87b706a25c4c9f48b7f02124a9c09d89b502d65cfa03dc81300f62dcc0bd81b515de0d44181d3e9021204ea03dc17b036a0a2457783510c7201ec5868b510cfa16cc3128b8280f706d45778181058e2c2c4f589e700f508b62f681be82e308b40b8427584ea09cc0cd414ba24a0c1c83f40d5837206b40a580d485ff180c2fb947925490836901820d22c107b626d81ec85f71364b0942eb89b21552174c4d906790b9e26c83da85cb13641a9428589b20a1216fc4d9068106ae26c81aa83c713640f142d989b20f0a102c4d904090b5e26c834e859f136430342cd89b2120a161c4d926b103ee26c80fa8573136478842b789b23a6215ac4d92fd10ace26c8d34855f136455142ad89b22a82155c4d91c2d0aa626c8874854f136469042a389b2326214fc4d91a6d0a7626c8c5e852f13641b5429589b230b2149c4d910d90a4626c8870851b1364439428789b20fda138c4d919dd09be26c8cbe84db13641fc426389b23bba09bc4d91ce9017626c805d00d204dc17541d389b20dac1b2825d063e0c840e9425f8f920bea0adc15b24fd09662be807726a9095e0bb817b2651095608582f6810f021c0df424f896a06fa11fcb0d0bae2c3a11ec615016908ae2638227a9d606fa003c0070c99089626c8dc2837f115c5b68227037e37b4112822a845b0f1c6474225844a08b41e38219058e361a112ce27036a08b4098823d068e08942d98e2503722edc2fe814b175908f671381b915e9089671381b916ad06fe0df823f1c5d06fe1128e2b049e021411e417192aa0f040b883a1100606fc1648e5f275a035c48a8357261d08de1e080ce844b38b412a82371c4e08947154255934a51540dc8b131c5614b45ab822d058e12545c6424f846e33020e0c4d9038108fe0c0823f045708ac617423f846e115c66083d5047b5634713423783522db200fc54512ba16fc7c58f71003e4baa116c4d91c2508ae0d88b6c844f06a4660422580ae3302111c3a10dc20b1c20342218c2a1cca0ddc4d90375087626c8e1e843304c42ef83472ccd084e26c8212842f0b1ca81421386d61b62108c9130749083e8b4848d22bd041e2ce81068417136470d420789b20d820ffd59b04bd07f68d88feb091a46ba009c4210036004cabe80fc83e7185c09d41ef89b20fc20f6d1fb240a139420241eb821621aa013c02705cd078601383d283b3009cc0041d7804e0f3a0eac02707bd074e0139344839f009c32b41cd804e)))) (q (q (ReplayFast.packedGroup 6 0x11fc2f941ff88fe117a0e0c47f08c906fe23f86f6837712e40df41b1896606fa0d3c4a3037d064e22681be830711440df41698ab606fa0b3c54f037d055e25381be82a312740df4133893606fa08fc6ed037d022604481be823b1b940df4107889e06fa082c4a9037d01fe03f81be820717a40df40fb88ea06fa05ac473037d02a6b06945a814f06c4004409785c240ba031c231023e08a427e40518c2a185c0568096805f1d6c15440258b7e5c2a00cc025299a013434d9371048a065c9ad85e904b2072c179802f00a2006437c932705fa193c1c580ad02c1014605c819301e204ea00cd35b093600bc00c8025023a0b6c02694cd0396014415c80a704ce03c40a180fc80a34d6c24d8019004a047416d869b26e2072c2b3877f0b42193c39980f1037500be0268025299a065c08e935b0bd20bcc2e2860b0972041c05a40198c620094a66804d0d364dc4122819726b617a412c81cb05e6006437c82fd01de193c07e80a90dd100663248631299a4d6c2f48025023a0b6c12c849b05e6013434d81972dae503c9b881cb003252dc3f4943f064651243aa4025a99a05449ad802f26e21bb434d81cb0dca006415b84390f820c3c099804d04b20bcc0b080ef25fe04e41d9802500c6040c0154025a99a05449ad802f26e21bb434d81cb0dca006415b804d08721f040998161027215e4388810504b24bfc1d9870d05e60c3c07786fb0472082424e811d0bd2174407d8835108a1f9c16b859d02ea01440f3919523f247cc8a48767004903eead680fb066d0546017869b26b6072c9b886e50c9e1cca066c0cd001102a6054838a80d31db43af919e805f00bc05c869b039600bc00c804d02660bcc078937104c207ec07e402f83965334026935b0bd204cc12c82f302a24dc401786f90a6617a425c85c505fa005c2ce92d4805f0bcc099815126e20984a6680f103961a6c026935b023a126c0178068820f0adc2b381c080d3072c32481070c6a099c03480fc820f0a342b381ba805f098423f802e81b33c0c06c87610ed6483a017c6bd0a66171c2e7882507c200bc2a681f70662041a017c5c707c21af42e78843108a1f9c16b802f03060c04083402f8fce173c104881b003a01440329621184604540f3802f23f247d48fb90dd006207fa0a8d4cd0d364d6c179815081df03bc004415183961ccc403864f0bd2069c37c4133809a1a6c9c8811d299a4d6c026869b03960bcc16a813301e202e4399880702a20a32099c2d305aa09240e581650266216c0dd41338bd20a3407e864905f90476a66935b009a072c380811d0266091422480fc82670bcc0268259299a4d6c34d811d1f421f0438085e90396055c0b484490b9204cc015816125fe09dc41284390cf2098435d819c82af04740ab860d0275055e17981cb009a0964a66935b0e0204747d089e3046a055c0b087c10bd25dfc173870d086e059a173c2f303960134a66935b0e0204747d089e3046a055c00b819d034f1924095415782ae069a0b3c1670a65069e1ae885b100e134c31a85e90362069c07e873105fa478c4d8856f108a0b9c267845682a3503c05c87330c92054208ec11d29990bde08580a685e7002417680e7077108361069124838318dc31881c085db4d6c023869b0e7e0022171c60f04b213c20b8c4b5037e0b8c17681711fdd0bb624484911fd90b8e25a82e3037d09061208ff485c747047f8848b23710b8693a848d24c10b6694282c5a0721234934401fa0f23ea483f84b5003d0a8e82f91c909ca46e2102c2e704090a762f881be84e309c44c9829c85271acc357852080ef16fc03b9696810305ec0404289a062122c9314255875e093a102c25505b2081212ad18706b60812128c61d28e502be8cf905b1fce44e405790a08483472c24691bc819f04b41058295019e09ba0d6c1f703ce07bc0b093ff035908fe001889d11be4c642258fff232e452c12091fe8427454490a90af200a02bc835420f876e47220dcc53d030106d614682a9056e0b84403816100be0a020d6c4cf0759067e7da90c1091a432a0cec57708ad06461078fda83134754868908d22e22a24bb6800282e7004432f847b272216c40fd819082e346dc24691c082d71c94001414d99462fac0a682a282bf1924146415182a21b9431d864f0525054632386f90c9e192414986f90c75051ea71815f027505060dc8008827f4ffc13040e381c60022090d37107710386070800881570f8c00440a785520a3404ec8070e6501ee31e81ea802f005c22b40678ace06fa017c3d72035007e24681be80132de400f8009101a05ec01781b515de04842f280671b6e04ec399864909f204240af87ad087e2dcc2c789590dbe19644db8e6e80cf00bc0d68432805f119c0d38aef0bca00bc0df812106a22dd422b89f5130a1b3429c8f3f12da2dccab485ad12ce24fc2498587283d00be577802f02422df422b80339dc60602017c02f16ea00cc004819f07da007c820863702f604fc263858a806700240b98637003e20340a0859b29661f9c033873104ce1ccc084848116e500be577801f001204845ba835102e6067c406841b0c5a0d64053859b2966084c17c850716de115c386802f0cf216d429b825509723de41288f708013002457780ab16f2069c233400982e2051c0b5815102ea007c01980ab00f621645b4880707de) (q (ReplayFast.packedGroup 6 0x1a5403c86af0ef614547d8809b2016148c7fe83ff054a02d4016830f266a3ffc47d8329059608242b140b589aa00240018563266a08242fd402dac8e09ac7ff802d280102768049001200a1a1403c881d013a3efc34a824903ca3e9c7ee84e10e061b5c001409da00240248028fa709c200e40019589038502467d88fdd126e401a040c091091a037a035c65504a201aa01ec1bf08ad008e335865f00d2008c3e694e309f2165c09d402389f2027401186af00c6108408e84570cbe0b8c124824d03ba013c0e096b529c613d416b813b0c12132c2c9813d2aed008e04e806303ba0b8c22b865f29c64e6c27a94370276182426580bb007a1aec35b86b9016a164c0af81c102460af40828081004603ba040c283048a0204a25801505ae04a418e9212816b10842e881f1027a05540a282d300b900f604e806305c60774a7184f50c1202ec265813b0216197c0348421002e08cc12385430626192c01e81c12d6a02d205dc10b00d2050415440b588ae1adc3f482a905b60b5c90b87b12415027603182d30771018e08584f926e202cc04e939b29c613d409d80690352039c0a080a70552018a01ec04b0cbe1b0401e80b480c7132c334828126e2197c05d815925ba1f9442786c700c61c8205dc4cb0cd20a0402586090c1e4dc421080bb071209b40d98d6d052e061205dc04b099619ac334865f034a4a5414b819a816b02d437481c0813b048427c4069821600c2027d34900d254e48cc4031806213d427c943729c6051c110813b0a7e1a5c04787cb009e08b414e8157020a56040d4866f002e0b4c9b882970139013e0a0804e8147431c861875d2189013e0be828d006213d426584f929c604ec02584210442023c30781470d2e1f2c3cf82b71906174407d811b0a7e13240e89437009e0a5c16d82d313fe06d2027c1a90062538c09d84f5044213e4047860f028e1a5c3e5879f02fa0adc0258c830ba203ec29f9437093e05440279371013b080c10d8720809f0b4c12b813f002d00c600480a7017203fc9b88209009a027434c80bb0506013c292842109aa023c0e0813b0e6204440b280fd0b0a1f04324817503560b8417980e9062a115c0d681c5049a0b6c0b9830901464b9c1dd81b9019e1d743b095f5227e464401890d8819f03dc0898181019e0754163803122850756afa876b1fe9044e875876b21b503de8f2876b232500c601880f702262f5c45641c587060824130840b10a20b5c05782130ec2437c80391d920da42c48a9803101ee000c04d81c5113106b611c81ac82bf0a742f581c0827307bc0f38757099d03fe05381d50c9200dc04e80ff0b2a08a400440ff817200dc04e84f70992131c30494f7027202ec26a800901d2038c22b869903ae03fc08c853f02bd075ebff820900921a641418421024600ac2c285330f8207ec23d81730b62278c20582d7015e084c3b0823f20d9057e21085330b1a56043cf86010ba102e607683b8813b02e432480b9013a04aa05dc45d0012057c16a82210176075c0ef81c109ed075e22e82d50442075a16ac45d04ae5ffc9b8803682bf057c18c815f0bce027405c828d0f1605820afc45d062e027405c93a926e2058416a815e862f117418b8dad04af0b4c0b041d7a6e213da027c04f001104e6307825909ed013e027825703ad013e0eb804f011e04ea027c1d70f46108401b94f712720404ab280ed01d2038c1dc81610d320124bff8139009e00aa18cc5910b2a00da0ebc1d70e550c5e54380b2862702d40dd430d8eca115a183c1bb049e097408194cc86071abc2b141bf8eb60b4c0df42ff82161d4a161c10b05850be6bc1801485931d8422b42ab8eda115a13ec76b08ad08161728167036105e61648456825b14dc22b40338e36115a00ac2ff025a0be46f48e0d08ae00cc181801505fe04b42f28e0904fa06a41868cd9118225bc4d1896d277e259c29b8a3100660c0c40383510fce32cc1638307077608143949805192e1ccc3d697191cde0aac0848cdb02761d2c0bc859d05020774059430d80ae3822181c12d06260bfc1a885e504fa06a47508ce30bfa23044ba892d060509f613e831686075ff46d9427d83520c64181827d06190c0e17f812d06a2177c292800928d2115c36689851e7e25b4ab485ad12ce24fca0f84930b0e0c0a18cc12d05fe06a4670812706263ae422b827d00120b8475380071b6109f6019809d0f5a051c27c827d06050c5e0a08e08862b051c0be82f3051900ce22b812d1c220c5401982fe862b3aec17f81a90282338438a8e08862706a440d8141061a3822188c6730a3504be3f38635025d0c367068cbd010a383a181cead00ae3372180c2e502ce1482055c2e1015603ba17fc0a718550bf63ae845685f70b9429042f982823824010c45703020b1c01081a9028633320b4c2e50a3900260b4800882cf059c004406780ce0022044c089001101fe03f8008810f021c00442f38ac20022173c55f00110b862a4800885bf154c00440ed81da0022072c0e50011039e073800881d303a400440eb81d60022169c2d3001101f603e80088197032c00440db81b600220d4c1a9001109d61c4827480ef183c03b4223877e088a155c61f0981086670e824e82870f1c10c405d828601720a9c15305550ae6347842684cf29241d342518baa09420acc15907e908c617d82de8453) (ReplayFast.packedGroup 6 0xfcc00484cf022a19bc1af87530d720af494a93910b621ba2004c00701da058400d84f700120bcc00980e901c600dc01583f30992012422b82e107d600c41af875327fe0bac9c8869f05b2067c0c88209009a15441f28a892eda591a026d1cd237e418c07c8ff68063001c07682e705e6004c154819c8057001c076801305e60b9c170804e804f02040794011802218d49c880fd0b3a07e40c5829a802300440fb93908047001c03482e700120bcc170801301d203b40d4801b004e008c1dd84f702c20fcc9ff81e2804f115c3aa8291009a388a011c02700460eec003801b035203b407182e105e6002417381df005613dc26483f305520562015c3bb08ae06f40154027800e03b40b080230776001c00d82e105e60b9c01b84f700920fcc0f1835f2721004e00382f30062001c00d82f308ae0b9c17084d50046072c34a8013014e03a4071816109ee00dca7b83f3009215b41da8065041209e415481810a7a009c3b0866d22e1009e1b681610a7a18ac05780270006227c489879b00be1f1c16b8275035d0196011800700360bbc01b405fa3a642a415d9144804702e4003401381da001a006c29d010e06c2003c01308ae017c00684f5273650dc27c81f3011e029c0a080e70e660194169800706f214bc29c8c771e3e34ec03881cc800f13d427c80130216115c02f814100ca001405983f305a64e6c00681f3011e1ccc08480e7014e50dc0d482912f06001c01f80230401019627c800d0026042c349802305a6158a006c00d020e13e2031c0e7049d0036085803109ea13e40c9801303e6029c011958105a6080c27c800500260b4c27a819301ce07cc0c186090c1e017c0858457001a00fc0a8815701221052006c4f9000a004c169814109ea064c0f9810900ce0384053843f00be08ac085800d040e5e0c148806b211a49f48689135118e4a32006c4f9000a004c16994e32736050427a819301ce07cc033814901c2029c0c184c90c12183c02f810b09aa018c0918c8302020194142800c80cb115c03d82e903d2019410984dd065a443c85688c72405019e03384f880bf50dc085866f06be01e2015c05f031a0602003cd1f005604c405f8d170566001c69d40918d621bc2009c01309f101f6139801480db11e4066851c80cf00141f980b280cb347c5fe8347054d01760bd81b6809b212416740418a661cca006d217001a444c1b391568057053464f401d81ae4d8c4a68ca5053e4e8c603401b81da004e1dc800582824dc416981610026072c026869b000a533400e80410032006c14780cd01f60194015811d023e069c15492e7073e115a015c0e3060d006e34d804d000a0104009937105a603bc033845702ce04cc18781610352072ca66801d003209640278059003600ac2d881388037072c12c869b009a4dc400294cd0082040c00981a905a60584077830f0266059c056801900ce013c02c805d002a18d422b8525003a029c00d827725fe03f431e8e890c763b7c0848125028a223c1a186d5030210c425e8295044630f202ec63503de087c2d8812f296e18ec97f40598c6a02b40bd838d036d013e22b829100b1007600e811901f9004e1768005a6e2004c03e804f027605d430b87310216115c009801d009a00649b881cb09ea00240a082d3000901663aa8576809f004c05395810326042c00e869b009a00649b882590396061c0a082d300fa02ac02c81cb26e20b4c03e801d009a02ac05395810326164c22b84d500321a6c12c84ef01c6013c2e486350b8a0a440368755047215da027c07d05a6013c30d80910cd61a7c23d81fb0ba216c402e82d302c2115c104819708160aa416b8189242e1d848d1409188ae072c31d92e5052243cc2bb404f8396173c2e385cb070616c479c85988027042c026869b039603f400981c10dd2013c99e405988ae0aa401180a921e6034a027c457009a1a6c0e580fd0026070408c85930dd2029c00c825901d2013c2e485cd0b9e01640b08273028206a4002c0ab0552001402fc0150302054c25d8dd104dd016626581cb050601640bf80d50355013e0e5804d0d3603f400981c10dd2029c02782e70396013434d80fd00260704374816104e609dc22b81190b26167400c825901560aa4118805f01221d54216854b0aee1e941b7409188ae18f431d8c5d2aee15da027c28300b203540d481aa80270024026869b0326042c053801300324dc40118079286e4e6c22b80910492065c0b0825f25ce0b5c027409185a60584973801680f3008c27a84c90b19016e1f58014803301a400c4039ad120052016d005001b00347f3802d08ad0036048800d1fba401414184570ebe1da480380b5200500b63b0876b200e00b4801400d8072003416980a12006016c0509003200a0b4c085800d04ca02cc03c9009103a1abc38186951f4e158c04f84b71ffe069c04e40a1a00a115c3b4809181da400202dc7d720150036803800d2002115c3af9004807309940b0400da00e00e47f382651f4e016c04f800d11d64cd40588003007613547ff830f061a400a01cd00704ca039422b8fb101223e9c05088eb266a02c40018039007613547df8fff061e40143ae9002816b3efc8028689005a1df435792e71f4e00e43cc88d7266a02d47d885132002138400140b59f4e0314802402d9fce3e9c8028161077200b41559000805b))) (q (ReplayFast.packedGroup 6 0x14c000c0350066003c00083ff0806015c0f6856d0586005a000c043000100d601a905c80af003c921924909ca41da02ac4e501f5000e0a08002809703347cb40038006003a021c00f01061394064403b801e030c09c403781da018a016c729005900d600791db238500ce0a0820b0352087402b826e805b1b0c0b9400f8352003c083805701f1003e0a081048007000c0d4817a8007003c0ab800f000604b43138035031e029c1388224801f000c700800f103609fc016813700be098c001818312d20564112402d801e0abc1568003025a189c019822507ba060c4b4896b01ae250ca20802d0c0605bc0b680c109d213b401d8ed8801f060401a8003030625a440d827f02b2003c6fc805f1cc9003e019812d030625bc4d1845b023204c407d83cb12ea24b44b59311128625a406b8627288200b41a286030c0a05bc0b680c109d213b440f843500761a2c058889d075226b400786db0cb6064a01ac0850007060400181a91999000e0d48627025a14444b593110006206c13f826f026a189c096851112de268c4b493630bba00cc22d8417031205340bf80fb0e521b0c09780351106017c6684035827e482c16981671935000e40d8003028209fa004c04b0086093a001c00305a6031a001c3b900f600dc004803700f6000c04f800501e6140c0ad803501d20b1201ac2b9000a49a401d809f006a08241258235039a45bc029816a806b0ae40b0819d0156065c01a916f039a015403a8053016d027e0028283001249a415c918b021e03da001c07b006e04a40198009023a09f40ad80f30036000c14182b901a2037404f932d091a03ac0e640dd848620748c740d1a4de207406e4003806e01ec004811d02b6006c13e80f300660ae40758003039a22744699319070a26e4891407b806e034401980e301e60aac164815b0772006c34a824d0ada2a740a2816100f6048c1bb80e5002a0812068c037251e043406880f3050644c434682b901c2592c86740d1a51e0b04068824d0ada4dc40a290ed24d2014c0aa410d821a0b040b0410d806e038c07940f781da056a071c253018d02660b38226806f00dc348809904a653e408a4099806e1a44a7c8115049a0ee201bc0c705a6050401b827f077228240028098806f029c7ea94f9018e043407b827f077200dc31a80e281ef3f54a7c80f6821b0674324827e81ef0b7c17f40e38d32091450194f105b6058497f8266818f029c14b409982e2025c127850305560a22029c16107720014285883d0132061c83e92690d2a0b249368349018e0394860852709f6059c04d85d900a6005444c8239114a072407b40998772001441e850b02c20264844827d0592421c84686950d5e0394069816681330ee4002883d0a1600ec272810d01c603a486785270bb2014c44e88df1126026494282d9045e01d204cc69501320ac48b74099842a026419a80152519043627184e50772001441e852503c2142c074852703361b0c1268239242e45bc201810d0236269c9d381410c82082a0cdc3b9000a20f4074852709ca142c0b09285033a0b640b3804f22de038c1bd82a1219d025e04b824e832f058c14b419388821eea087c09f021d008e0118456805f00bc22b40e581ca115a02ecc8508ad005602e8456800f001c00a4059800e016206fc0df08ad035622b800701a900fe01f84568323001c0ff40a38146115a028c00700a1034e0698456831b1c3c22b4077800e01dc22b4189842e115a067c0cf08ad061e2a88456830b001c0ec418388de115a05cc0b908ad05fe145845682fb001c351417b800e1b52056c0ad08ad05d6314845682e719c422b4165800e0bc20afc37308ad02ae0558456815302a422b40a18142115a04ec09d08ad025604a845682b30eac22b409188ae001c0484087810e115a040c08108ad055e223845680f701ec22b4155800e299a0a9c9f508ad05464458456829b5ccc22b4149b00a115a0a3d6dd08ad01a60348456828b001c7d0413f98fe115a06cc0d908ad04e64fe8456826b1b8422b4133800e1d02078c00701e1013e027845682631cbc22b412f8d9e115a094c71908ad048e0038e32824314ac22b411f8a6a115a08ec76908ad046e3b8845682331dcc22b411584d2115a089c6d108ad0446365845682171cd422b4107800e330a082c0071c6903fe3ba845681f71ddc22b40f9800e38e201bc03708ad00b61ee8c32804f009c0fe8403005a068424691f080fb01f4b5e40f7a2de457c27290568047211c01140f3a3ae07d440e91d0805f191c01740e58eb609e202ec75b0605005602e801480b3016400a40df8eb6158a06ac75b2c510146028801481a71d6c87940778eb601da067c75b05b902fe0e9801481770db41d940b9802a1d6c18240b5a7920052057c3b1002900a61b68028815b1d6c27940ab8eb60cca054c75b05a102863ad83b4813b1d6c16640958eb6096a048c75b1361023e0d18014810f1d6c0ed40818eb64c3203dc75b095901e66db801480e71cc400a406baeea0052034c75b0269019e1b68a0080cb0db41f9405f94920052027c75b27fd01361b6875680930db414040378eb61d42018c095002900ae0bd801480471d6c148401386da0a1a004c90f00e5001e034800701da0ee401180070036029c07681c701c603a400982f308ae0b8401b84f702c253dc02484c90056) (q (ReplayFast.packedGroup 6 0x14400381950a8e170c2e085bf0ca6013c0728df70006029c0158807006201cc15e8101067e0a5c14c82d304b9003e00180a700e6201c007805b05f21f9c0578007009e03940c585c31f160cfc07680e9017d003e00180a700e600ac0d482f701e2559404780b500b2211c03580ed035601dc1dc4005800a06a4352400999a2011c6664005814e017461d4003830206a400a80130282003400e8039014e002400d800501660994001846b0216030c15f40038002000c017807b00590026053801500260504006801d00720024000803500ae018c07080e70046003c361842b02a201b4001803f0059003e000800d003a00e4051801f018600cc001807100590026053803b002a004c0a080ed035603a400780090772003400e80390082176c02a8343004e1b0c0b98729014218ac02190a5057644f2013c01d00ea009c17e8023048100ee00a800d003a00ec040804102be000c00d807e8007007401c8001006a0b4c00140818282002203fc01500260504006801d01da029c0d580e9001e46cc1dc820f0046028429e401d828206a4029818100120054034801c806b0ee4002803480a7059c000400f80a6003a019c589001d009e013803280430084019407b85ea00ca03ac2a3001d01be11b803280db07b4007406b814a003a034c00f033200ca031c83d001d017e280803280bb380400740559ce600ca023cae5006501160a3800e8087139400740418c3e003a01fc34d006500f6090800e8073047c0074037825a003a001c0031a7d00be0018f1e805b000c63d401d8006391a009c3cb0065003622d803280171034019400980063962000c00b01c2003c0198003035200040a08009001a3414096800b06021ca40c1896f05a6268c65181491a110036006800b000203840b481f301e20882006c00b01c200340058001006e002c1698001060202a403d8068801b000c007800105ca003400582c1028206a40048d0517ee187c09685df01c200dc016830080170ee40e3800105ca06a4004800b0032003400980ef049e033434a801d03e603f404c81dd0101007601980190ada08ec230805e80270004044804500fe036c07e81692ffe0882005c00f000600cc000814105ca06a40048d050c3e00140068bf7001601bc04480db194605a41a6830b03e5002e00780030066000400481a9028234140968205005e11848e340018066002c00983b9000a000423081708003002c1dc8045001e047c00583b9000a050402981c7000207cc03680fc802b000c667401380661184007800b0282047c00986c3038e06a400491c720ba04ac06980430cd611dc06580cd062207cc374800f023e06448db844109ca017467f40138d2a0ee2005c00f0006047c0d480090582002c39480130d860b4c00a814101fe269c9d3857b1a0a01ec08b401385a6003c0058009002601b4b0c811f003a044c938907f09ca496c002827b041a011c0b18092803b000c0078033035200246518c930016004c39486330282029c07380e1193e14742bd85bf12d200e41df801d06ba211c03540138006003c394811f035204cc0098ca3044207cc07380f12ffe086400f8a750b12026c0a585811c0d004e00782c1023e06a4089927120fe050405380e709ce01540ba8bf48017038428f84cd0a4211dc23c8009007a0b4c001800f0c2a06a410181f30282039c084800b007e328c50e8c9f0082537464e400b80065ffc3998cce8013002c0a080e1000600cc007800b0012004c041807b00ea1b0c160811f0e5203fc4d393a70af6008c6f083cb05a6015c349806280f71abc03d8807019d020e004800b01c20a4c28f861501061ccc16980868107002c0048141056a004a03ac00b00ea038417d4075801603840048013001605a430a807500f71ccc16987d680eb050415a4013801e000c00581410026047c09680e102d208f472c4013801e20f400780030026050400486c300160b04070830102d21ca430a81f301fe03c44d380f5274e060c72c401380121a4c00580e105a6018a004c00f0016004c004811f01ce038481780972192420c93a809b000a0cac89440098006003c03a824f087e0b940dd81030282004c005818f1c0203840b481f3021200240c2817d1e4e04b4a3840138016004c0a08075049e03840b481f301e20bda03ac0e70015004e0a0800f0016038470080a70026047c16082d300ea3224602861f02a6176c089817502be25b483f872909ca24fc234852080eb000c00580e700aa34bc00780330016039c02a80e11c02047c160818f02ca346c0a182370796347c02d806a8027002c0a081eb05a6029c07380e10026015403a8181031a34c203acd2900ab003c08f811300a9004e00780030066047c0c78c2700d6004c03a8113011641fc81390c30bb2084444f40759806301c0c68bfa80d7003c08f924720ee095485c8111022600642c0911c80ab01c481340438526034a005c3b9000a010c0e38633011a05740f9806d001602640b480db049e02540ee838a801700cc00781411c02010c0f9806d02ba02340e38633023e01d403d806b0716011400580ef017a247c46480d7134625a40c1809d236e4174246805480f700cc001807b02f2352a03dc00f023e09fc8e34075808607cc03681c703ba03f2031c29301bd017e2ba800e8087003c0a08043025a23ba021c00f0282) (ReplayFast.packedGroup 4 0x28206a40bd8005006e000c03780010011000e000812b001d00060018001000e19a432f88070c6a1ccc0068161097e4bfc024400780160034009800103520ee40b081cf000e000c0538635100e0ee43998699097e058497f81cf0842000416d824d0fce04f405d806500ce01242ce80172b46012c04880d50205001e0018005014e18d440387330d3212fc97f8007084205ec037802119761f9c0d780650021004e0538003001a000440386350e660ee40b08285052e02b434c84bf25fe013406c400d814e003416981a9000e0a1414b80e101da42ac833910d018a4812006c003014e0b4c00c8285052e03b4036400b8006000401480030002201c09d817700c21cca003c03702f5000605381a90c6a001c000805301da06ac03e800f0026009405c84cd014e000c00282f90bc614940398109005611f431a82f707721eb4ab282d705b61a6405a80d90c7a0eec36180d30a7e1ba42ca8091024a10c40a793bf0cb2249c4e0800b0fe600346ef4013814e000c007800100e600ac4038635108e14340188547057a0ee2007c0790005001e0018079000e017400281271c8a003c6ef80452956017a007c0690301001e0d48007001e00dc01e8cfc800f000c039802b100e18d41dd8031015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37641 : (runProg 6 (evenMask 217) (s37641,get4 s37641 0) p37641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h64 h70 h78 h80 h87 h90 h110 h118 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 Z3113 45),Z6842,(R u1 Z3 1)⟩,⟨(R Z984 u87 87),(R Z4064 u22 22),(R Z7753 u64 64),(R Z984 u87 87)⟩,⟨Z1630,Z4946,Z1630,Z1630⟩,⟨(R u45 Z2309 45),(R (R Z5599 u26 26) u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z176,Z3322,(R Z7025 u70 70),Z176⟩,⟨(R Z1094 u87 87),(R (R Z4461 u26 26) u90 90),(R Z7843 u118 118),(R Z1094 u87 87)⟩,⟨Z1840,Z5043,Z1840,Z1840⟩,⟨(R u49 Z2525 49),Z5683,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3555,(R Z7410 u64 64),(R u65 Z440 65)⟩,⟨(R Z1302 u90 90),(R Z4749 u8 8),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2017,Z5301,Z2017,Z2017⟩,⟨(R u49 Z2687 49),Z5800,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u109 Z660 109),Z3774,Z7616,(R u109 Z660 109)⟩,⟨Z1493,(R Z4841 u8 8),Z1493,Z1493⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5509 u26 26) u87 87) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2875,(R Z6588 u118 118),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3181 u64 64),Z6863,(R u65 Z27 65)⟩,⟨Z1001,(R Z4196 u22 22),(R Z7772 u118 118),Z1001⟩,⟨Z1662,(R Z4974 u87 87),Z1662,Z1662⟩,⟨(R u45 Z2332 45),(R (R Z5615 u26 26) u90 90),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3378,Z7108,(R u1 Z206 1)⟩,⟨Z1154,(R Z4577 u124 124),Z1154,Z1154⟩,⟨Z1870,Z5204,Z1870,Z1870⟩,⟨(R u49 Z2576 49),Z5730,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z503 78),Z3613,Z7468,(R u78 Z503 78)⟩,⟨Z1391,(R Z4783 u8 8),Z1391,Z1391⟩,⟨Z2047,(R (R Z5342 u26 26) u90 90),Z2047,Z2047⟩,⟨(R Z2756 u22 22),Z5846,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u80 Z758 80),Z3825,Z7650,(R u80 Z758 80)⟩,⟨Z1523,(R Z4862 u8 8),Z1523,Z1523⟩,⟨(R u43 Z2212 43),(R Z5530 u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2924 113),(R Z6709 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3241,(R Z6893 u70 70),(R u1 Z45 1)⟩,⟨Z1024,Z4252,(R Z7796 u64 64),Z1024⟩,⟨Z1742,Z4994,Z1742,Z1742⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5633 u26 26) u90 90),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z317,Z3447,(R Z7157 u64 64),Z317⟩,⟨Z1201,(R Z4640 u124 124),Z1201,Z1201⟩,⟨(R u45 Z1904 45),(R (R Z5238 u26 26) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2626,Z5754,Z2626,Z2626⟩⟩,⟨⟨(R u107 Z557 107),Z3656,(R Z7508 u118 118),(R u107 Z557 107)⟩,⟨Z1412,(R (R Z4804 u8 8) u22 22),Z1412,Z1412⟩,⟨(R Z2075 u8 8),Z5402,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2815,(R Z6026 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u80 Z828 80),Z3864,Z7673,(R u80 Z828 80)⟩,⟨Z1575,(R Z4878 u8 8),Z1575,Z1575⟩,⟨(R u107 Z2233 107),(R Z5547 u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2978,Z6784,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3299,(R Z6979 u70 70),(R u65 Z118 65)⟩,⟨Z1040,(R (R Z4424 u26 26) u90 90),(R Z7822 u64 64),Z1040⟩,⟨Z1779,Z5019,Z1779,Z1779⟩,⟨(R u113 Z2507 113),(R (R Z5649 u26 26) u90 90),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3505,(R Z7256 u64 64),(R u80 Z387 80)⟩,⟨(R Z1248 u87 87),(R Z4724 u124 124),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z1959,(R Z5265 u124 124),Z1959,Z1959⟩,⟨Z2660,Z5775,Z2660,Z2660⟩⟩,⟨⟨Z605,Z3733,Z7552,Z605⟩,⟨(R Z1460 u90 90),(R (R (R Z4823 u8 8) u87 87) u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2091,(R (R (R Z5442 u22 22) u26 26) u90 90),Z2091,Z2091⟩,⟨Z2844,Z6418,Z2844,Z2844⟩⟩,⟨⟨(R Z930 u90 90),(R Z3984 u8 8),Z7721,(R Z930 u90 90)⟩,⟨Z1592,(R Z4899 u8 8),Z1592,Z1592⟩,⟨(R u43 Z2250 43),(R Z5579 u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3037 107),Z6816,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3137 109),Z6846,(R u1 Z9 1)⟩,⟨Z989,(R (R Z4072 u26 26) u90 90),Z7757,Z989⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z4952 u22 22) u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2319 109),(R (R Z5603 u26 26) u90 90),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z186,Z3328,(R (R (R Z7033 u64 64) u70 70) u118 118),Z186⟩,⟨Z1132,(R (R Z4466 u26 26) u90 90),(R Z7848 u64 64),Z1132⟩,⟨Z1849,(R Z5048 u124 124),Z1849,Z1849⟩,⟨(R u49 Z2529 49),Z5708,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z459,Z3572,Z7429,Z459⟩,⟨Z1360,(R (R Z4770 u8 8) u87 87),Z1360,Z1360⟩,⟨Z2022,(R Z5310 u124 124),Z2022,Z2022⟩,⟨(R u113 Z2718 113),(R Z5811 u124 124),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z3797,(R Z7628 u118 118),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1503,(R Z4847 u8 8),Z1503,Z1503⟩,⟨Z2176,(R (R (R Z5513 u26 26) u87 87) u90 90),Z2176,Z2176⟩,⟨Z2885,(R Z6600 u64 64),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3197,(R Z6870 u118 118),(R u65 Z32 65)⟩,⟨Z1005,(R (R Z4203 u26 26) u90 90),(R Z7781 u64 64),Z1005⟩,⟨(R u80 Z1668 80),(R (R Z4979 u26 26) u90 90),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5621 u26 26) u90 90),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3388,Z7116,(R u65 Z233 65)⟩,⟨Z1158,Z4589,Z1158,Z1158⟩,⟨Z1878,(R (R (R Z5209 u22 22) u26 26) u90 90),Z1878,Z1878⟩,⟨(R u49 Z2588 49),Z5737,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3617,(R Z7478 u64 64),(R u43 Z521 43)⟩,⟨Z1395,(R Z4789 u8 8),Z1395,Z1395⟩,⟨Z2051,(R (R Z5347 u26 26) u90 90),Z2051,Z2051⟩,⟨Z2787,Z5862,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z3842,(R Z7656 u118 118),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1547,(R Z4866 u8 8),Z1547,Z1547⟩,⟨(R u43 Z2218 43),(R Z5535 u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2937 113),(R Z6725 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3250,(R Z6915 u70 70),(R u65 Z69 65)⟩,⟨Z1028,(R (R (R Z4372 u26 26) u87 87) u90 90),(R Z7804 u118 118),Z1028⟩,⟨Z1755,Z5005,Z1755,Z1755⟩,⟨(R u80 Z2481 80),(R (R Z5637 u26 26) u90 90),(R u80 Z2481 80),(R u80 Z2481 80)⟩⟩,⟨⟨(R Z323 u8 8),Z3464,(R Z7162 u64 64),(R Z323 u8 8)⟩,⟨Z1219,Z4676,Z1219,Z1219⟩,⟨(R u109 Z1924 109),(R (R Z5242 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2639,(R Z5758 u124 124),Z2639,Z2639⟩⟩,⟨⟨Z579,Z3684,Z7523,Z579⟩,⟨Z1420,(R (R (R Z4810 u8 8) u22 22) u124 124),Z1420,Z1420⟩,⟨Z2079,Z5414,Z2079,Z2079⟩,⟨Z2821,(R (R Z6086 u70 70) u118 118),Z2821,Z2821⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3874,(R Z7678 u118 118),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1579,(R Z4882 u8 8),Z1579,Z1579⟩,⟨(R u107 Z2237 107),(R Z5558 u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z6789 u118 118),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3310,(R Z6996 u70 70),(R u65 Z128 65)⟩,⟨Z1062,(R (R Z4430 u26 26) u90 90),(R (R Z7829 u64 64) u118 118),Z1062⟩,⟨Z1784,Z5025,Z1784,Z1784⟩,⟨(R u113 Z2511 113),Z5653,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3521,(R Z7282 u64 64),(R u80 Z397 80)⟩,⟨(R Z1252 u87 87),(R Z4735 u8 8),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z1964,Z5269,Z1964,Z1964⟩,⟨Z2667,(R Z5780 u124 124),Z2667,Z2667⟩⟩,⟨⟨Z615,Z3758,(R Z7560 u64 64),Z615⟩,⟨(R Z1464 u124 124),(R (R (R Z4827 u8 8) u26 26) u90 90),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2096,(R Z5474 u22 22),Z2096,Z2096⟩,⟨Z2852,(R Z6434 u118 118),Z2852,Z2852⟩⟩,⟨⟨(R Z934 u90 90),(R (R (R Z3998 u8 8) u26 26) u90 90),Z7733,(R Z934 u90 90)⟩,⟨Z1610,(R Z4903 u8 8),Z1610,Z1610⟩,⟨(R u107 Z2270 107),(R (R Z5587 u26 26) u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3045 107),Z6820,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3145 109),Z6851,(R u65 Z19 65)⟩,⟨Z993,Z4106,Z7761,Z993⟩,⟨(R u80 Z1654 80),(R Z4960 u22 22),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u109 Z2323 109),(R (R Z5607 u26 26) u90 90),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z190,Z3352,Z7068,Z190⟩,⟨(R (R Z1145 u70 70) u118 118),Z4508,(R Z7852 u64 64),(R (R Z1145 u70 70) u118 118)⟩,⟨Z1856,Z5056,Z1856,Z1856⟩,⟨(R u113 Z2550 113),Z5713,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3582,Z7451,(R Z483 u26 26)⟩,⟨Z1371,(R Z4774 u8 8),Z1371,Z1371⟩,⟨Z2029,(R Z5330 u87 87),Z2029,Z2029⟩,⟨(R u113 Z2726 113),Z5819,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z738,Z3810,Z7638,Z738⟩,⟨Z1509,(R Z4854 u8 8),Z1509,Z1509⟩,⟨Z2195,(R (R (R Z5517 u26 26) u87 87) u90 90),Z2195,Z2195⟩,⟨(R Z2889 u118 118),(R Z6638 u118 118),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3209 u110 110) u118 118),(R Z6874 u118 118),(R u1 Z37 1)⟩,⟨Z1009,Z4210,(R Z7786 u64 64),Z1009⟩,⟨Z1673,(R (R Z4983 u26 26) u90 90),Z1673,Z1673⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5625 u26 26) u90 90),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3417,Z7134,(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1162,Z4608,Z1162,Z1162⟩,⟨Z1884,(R Z5223 u87 87),Z1884,Z1884⟩,⟨(R u113 Z2603 113),(R Z5744 u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3632,(R (R Z7485 u64 64) u118 118),(R u43 Z531 43)⟩,⟨Z1401,(R Z4793 u8 8),Z1401,Z1401⟩,⟨Z2057,(R (R Z5351 u26 26) u90 90),Z2057,Z2057⟩,⟨Z2795,(R Z5869 u124 124),Z2795,Z2795⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z3848,Z7662,(R u80 (R u78 Z814 78) 80)⟩,⟨(R u78 Z1555 78),(R Z4870 u8 8),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u43 Z2224 43),(R (R Z5539 u87 87) u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2949,Z6738,Z2949,Z2949⟩⟩⟩,⟨⟨⟨Z88,Z3260,(R Z6947 u70 70),Z88⟩,⟨Z1032,(R Z4400 u87 87),(R Z7808 u118 118),Z1032⟩,⟨Z1770,Z5010,Z1770,Z1770⟩,⟨(R u49 Z2495 49),(R (R Z5641 u26 26) u90 90),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3489,(R Z7171 u64 64),(R Z347 u87 87)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4692,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u109 Z1936 109),(R (R Z5246 u26 26) u90 90),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2647,Z5763,Z2647,Z2647⟩⟩,⟨⟨(R Z590 u16 16),Z3694,(R Z7527 u118 118),(R Z590 u16 16)⟩,⟨Z1432,(R (R Z4814 u8 8) u87 87),Z1432,Z1432⟩,⟨Z2083,(R (R (R Z5432 u22 22) u26 26) u90 90),Z2083,Z2083⟩,⟨(R Z2835 u87 87),(R Z6232 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3880,(R (R Z7684 u64 64) u118 118),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1583,(R (R Z4886 u8 8) u124 124),Z1583,Z1583⟩,⟨(R u107 Z2241 107),(R Z5564 u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2999,Z6796,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z161,Z3314,(R Z7003 u70 70),Z161⟩,⟨(R Z1067 u22 22),(R (R Z4444 u26 26) u90 90),(R Z7833 u118 118),(R Z1067 u22 22)⟩,⟨(R u107 Z1815 107),(R Z5033 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2516 113),Z5664,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z406,Z3542,(R Z7292 u64 64),Z406⟩,⟨(R Z1276 u26 26),(R Z4740 u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R (R Z1990 u110 110) u118 118),Z5275,(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,⟨(R Z2676 u124 124),Z5788,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u45 Z634 45),Z3762,(R Z7565 u64 64),(R u45 Z634 45)⟩,⟨Z1468,(R (R (R Z4831 u8 8) u26 26) u90 90),Z1468,Z1468⟩,⟨Z2100,(R Z5482 u22 22),Z2100,Z2100⟩,⟨(R Z2861 u64 64),Z6470,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z958,(R Z4016 u8 8),Z7741,Z958⟩,⟨(R Z1619 u87 87),Z4928,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u107 Z2277 107),(R (R Z5591 u26 26) u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3073 u64 64),Z6824,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3153,Z6857,(R u65 Z23 65)⟩,⟨Z997,Z4116,(R Z7767 u64 64),Z997⟩,⟨Z1658,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1658,Z1658⟩,⟨(R u109 Z2327 109),(R (R Z5611 u26 26) u90 90),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z194,Z3372,Z7079,Z194⟩,⟨Z1150,Z4566,Z1150,Z1150⟩,⟨Z1862,Z5198,Z1862,Z1862⟩,⟨(R u113 Z2557 113),Z5718,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3598,(R Z7457 u118 118),(R u78 Z492 78)⟩,⟨Z1384,(R Z4779 u8 8),Z1384,Z1384⟩,⟨Z2041,(R Z5336 u87 87),Z2041,Z2041⟩,⟨Z2745,Z5839,Z2745,Z2745⟩⟩,⟨⟨(R Z749 u16 16),Z3817,Z7646,(R Z749 u16 16)⟩,⟨Z1516,(R Z4858 u8 8),Z1516,Z1516⟩,⟨(R Z2202 u110 110),(R Z5522 u87 87),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2893,(R Z6672 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3234 u64 64),(R (R Z6880 u64 64) u118 118),(R u1 Z41 1)⟩,⟨Z1019,Z4236,(R Z7791 u118 118),Z1019⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z4987 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,(R (R (R Z5629 u26 26) u90 90) u124 124),Z2435,Z2435⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3434,Z7146,(R (R Z272 u14 14) u22 22)⟩,⟨Z1166,Z4626,Z1166,Z1166⟩,⟨Z1888,(R Z5234 u87 87),Z1888,Z1888⟩,⟨(R u113 Z2613 113),(R Z5750 u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3639,Z7502,(R u107 Z548 107)⟩,⟨Z1408,(R Z4797 u8 8),Z1408,Z1408⟩,⟨Z2066,Z5392,Z2066,Z2066⟩,⟨Z2807,Z6005,Z2807,Z2807⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z3860,Z7668,(R u80 (R u78 Z818 78) 80)⟩,⟨(R Z1567 u90 90),(R Z4874 u8 8),(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u107 Z2228 107),(R Z5543 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2960,(R Z6763 u64 64),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3292,(R Z6969 u70 70),(R u1 Z100 1)⟩,⟨Z1036,(R Z4420 u87 87),(R Z7817 u64 64),Z1036⟩,⟨Z1775,Z5014,Z1775,Z1775⟩,⟨(R u49 Z2502 49),(R (R Z5645 u26 26) u90 90),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3496,Z7233,(R Z352 u87 87)⟩,⟨Z1243,Z4708,Z1243,Z1243⟩,⟨Z1950,Z5260,Z1950,Z1950⟩,⟨Z2651,Z5768,Z2651,Z2651⟩⟩,⟨⟨Z599,Z3715,(R Z7535 u118 118),Z599⟩,⟨Z1444,(R (R Z4818 u8 8) u87 87),Z1444,Z1444⟩,⟨Z2087,(R (R (R Z5438 u22 22) u26 26) u90 90),Z2087,Z2087⟩,⟨(R Z2839 u87 87),Z6402,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z906 u22 22),Z3884,Z7694,(R Z906 u22 22)⟩,⟨Z1587,(R Z4894 u8 8),Z1587,Z1587⟩,⟨(R u43 Z2246 43),(R Z5575 u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3009 43),Z6803,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3318,(R Z7016 u70 70),(R Z166 u8 8)⟩,⟨(R Z1089 u87 87),(R (R Z4452 u26 26) u90 90),(R Z7838 u118 118),(R Z1089 u87 87)⟩,⟨(R u107 Z1828 107),Z5038,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),Z5674,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z417 1),Z3547,Z7405,(R u1 Z417 1)⟩,⟨Z1293,(R Z4744 u8 8),Z1293,Z1293⟩,⟨(R (R (R Z1995 u70 70) u110 110) u118 118),Z5281,(R (R (R Z1995 u70 70) u110 110) u118 118),(R (R (R Z1995 u70 70) u110 110) u118 118)⟩,⟨(R Z2680 u124 124),Z5792,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3767,(R Z7596 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1473,(R (R (R (R Z4835 u8 8) u26 26) u90 90) u124 124),Z1473,Z1473⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5498 u22 22),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2871,Z6546,Z2871,Z2871⟩⟩,⟨⟨Z971,(R (R Z4040 u8 8) u124 124),Z7745,Z971⟩,⟨(R Z1623 u87 87),Z4936,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2300 45),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3078 u64 64),Z6833,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 Z3115 45),Z6843,(R u1 Z4 1)⟩,⟨(R Z985 u87 87),(R (R Z4069 u26 26) u90 90),Z7754,(R Z985 u87 87)⟩,⟨Z1636,Z4947,Z1636,Z1636⟩,⟨(R u45 Z2310 45),(R (R Z5600 u26 26) u90 90),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z177,Z3324,(R (R Z7026 u64 64) u70 70),Z177⟩,⟨Z1122,(R (R Z4463 u26 26) u90 90),(R Z7844 u118 118),Z1122⟩,⟨Z1841,Z5045,Z1841,Z1841⟩,⟨(R u49 Z2526 49),Z5691,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3557,Z7423,(R u65 Z443 65)⟩,⟨(R Z1304 u90 90),(R Z4750 u8 8),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2018,Z5303,Z2018,Z2018⟩,⟨(R u49 Z2688 49),Z5802,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u109 Z663 109),Z3793,Z7620,(R u109 Z663 109)⟩,⟨Z1494,(R Z4842 u8 8),Z1494,Z1494⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5510 u26 26) u87 87) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2876,(R Z6597 u64 64),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3182 u64 64),Z6867,(R u65 Z28 65)⟩,⟨Z1002,(R Z4200 u87 87),(R Z7775 u64 64),Z1002⟩,⟨Z1664,(R Z4975 u87 87),Z1664,Z1664⟩,⟨(R u45 Z2334 45),(R (R Z5616 u26 26) u90 90),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3380,Z7109,(R u1 Z213 1)⟩,⟨Z1155,(R Z4579 u124 124),Z1155,Z1155⟩,⟨Z1875,Z5206,Z1875,Z1875⟩,⟨(R u49 Z2577 49),Z5731,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z509 u90 90),Z3614,(R Z7473 u64 64),(R Z509 u90 90)⟩,⟨Z1392,(R (R Z4785 u8 8) u87 87),Z1392,Z1392⟩,⟨Z2048,(R (R Z5343 u26 26) u90 90),Z2048,Z2048⟩,⟨(R Z2757 u22 22),Z5852,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z764,Z3829,(R Z7651 u64 64),Z764⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z4863 u8 8),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2213 43),(R Z5532 u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),(R Z6710 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3242,(R (R Z6900 u64 64) u70 70),(R u65 Z63 65)⟩,⟨Z1025,(R (R (R Z4318 u22 22) u26 26) u90 90),Z7797,Z1025⟩,⟨Z1748,Z4996,Z1748,Z1748⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5634 u26 26) u90 90),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z320,Z3460,Z7158,Z320⟩,⟨Z1206,Z4648,Z1206,Z1206⟩,⟨(R u45 Z1905 45),(R (R Z5239 u26 26) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2628,Z5755,Z2628,Z2628⟩⟩,⟨⟨(R u107 Z558 107),Z3672,Z7509,(R u107 Z558 107)⟩,⟨Z1413,(R (R Z4805 u8 8) u22 22),Z1413,Z1413⟩,⟨Z2076,(R Z5405 u124 124),Z2076,Z2076⟩,⟨Z2816,(R Z6050 u70 70),Z2816,Z2816⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3866,(R Z7674 u118 118),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1576,(R Z4879 u8 8),Z1576,Z1576⟩,⟨(R u107 Z2234 107),(R (R Z5548 u87 87) u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2989,Z6785,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3304,(R (R Z6981 u64 64) u70 70),(R u65 Z125 65)⟩,⟨Z1041,(R (R Z4426 u26 26) u90 90),(R Z7823 u118 118),Z1041⟩,⟨Z1780,Z5020,Z1780,Z1780⟩,⟨(R u113 Z2508 113),(R (R (R Z5650 u26 26) u90 90) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3506,(R Z7261 u118 118),(R u80 Z388 80)⟩,⟨(R Z1249 u87 87),(R Z4728 u124 124),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z1961,Z5266,Z1961,Z1961⟩,⟨Z2661,Z5777,Z2661,Z2661⟩⟩,⟨⟨(R u80 Z608 80),Z3735,Z7554,(R u80 Z608 80)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z4824 u8 8) u87 87),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2092,(R Z5445 u22 22),Z2092,Z2092⟩,⟨Z2846,Z6422,Z2846,Z2846⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z3992 u8 8) u22 22),(R Z7722 u64 64),(R Z931 u90 90)⟩,⟨Z1599,(R Z4900 u8 8),Z1599,Z1599⟩,⟨(R u43 Z2251 43),(R Z5580 u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3041 107),(R Z6817 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 Z3139 109),(R Z6847 u64 64),(R u1 Z11 1)⟩,⟨Z990,Z4076,(R Z7758 u64 64),Z990⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z4953 u22 22) u26 26) u90 90),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2320 109),(R (R Z5604 u26 26) u90 90),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z187,Z3337,(R Z7034 u70 70),Z187⟩,⟨(R Z1142 u70 70),(R (R Z4468 u26 26) u90 90),(R Z7849 u118 118),(R Z1142 u70 70)⟩,⟨Z1850,Z5049,Z1850,Z1850⟩,⟨(R u49 Z2530 49),Z5709,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z463,Z3575,Z7444,Z463⟩,⟨Z1361,(R (R (R Z4771 u8 8) u26 26) u90 90),Z1361,Z1361⟩,⟨Z2023,(R Z5311 u124 124),Z2023,Z2023⟩,⟨(R u113 Z2719 113),Z5813,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z3799,(R (R Z7629 u64 64) u118 118),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1505,(R Z4849 u8 8),Z1505,Z1505⟩,⟨Z2177,(R (R (R Z5514 u26 26) u87 87) u90 90),Z2177,Z2177⟩,⟨Z2886,Z6606,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3205 u110 110) u118 118),Z6871,(R u65 Z34 65)⟩,⟨Z1006,(R (R Z4204 u26 26) u90 90),Z7782,Z1006⟩,⟨Z1669,(R (R Z4980 u26 26) u90 90),Z1669,Z1669⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3390,Z7131,(R u65 Z237 65)⟩,⟨Z1159,Z4592,Z1159,Z1159⟩,⟨Z1879,(R Z5217 u22 22),Z1879,Z1879⟩,⟨(R u49 Z2590 49),Z5739,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3618,(R Z7479 u118 118),(R u43 Z522 43)⟩,⟨Z1397,(R Z4790 u8 8),Z1397,Z1397⟩,⟨Z2052,(R (R Z5348 u26 26) u90 90),Z2052,Z2052⟩,⟨Z2790,(R Z5866 u124 124),Z2790,Z2790⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z3843,Z7657,(R u80 (R u78 Z806 78) 80)⟩,⟨(R u78 Z1548 78),(R Z4867 u8 8),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2221 43),(R Z5536 u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2942,(R Z6729 u70 70),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3252,(R Z6932 u70 70),(R u65 Z70 65)⟩,⟨Z1029,(R Z4384 u87 87),Z7805,Z1029⟩,⟨Z1756,Z5006,Z1756,Z1756⟩,⟨(R Z2482 u110 110),(R (R Z5638 u26 26) u90 90),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z330,Z3465,(R Z7166 u64 64),Z330⟩,⟨(R (R Z1222 u8 8) u22 22),Z4680,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u109 Z1925 109),(R (R Z5243 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2640,Z5759,Z2640,Z2640⟩⟩,⟨⟨(R Z586 u16 16),Z3686,Z7524,(R Z586 u16 16)⟩,⟨Z1423,(R (R Z4811 u8 8) u22 22),Z1423,Z1423⟩,⟨Z2080,(R Z5415 u124 124),Z2080,Z2080⟩,⟨Z2827,(R (R Z6098 u64 64) u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3875,Z7679,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1580,(R Z4883 u8 8),Z1580,Z1580⟩,⟨(R u107 Z2238 107),(R Z5559 u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z6790,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3311 u124 124),(R (R Z6997 u70 70) u118 118),(R u65 Z130 65)⟩,⟨(R Z1063 u22 22),(R (R Z4432 u26 26) u90 90),Z7830,(R Z1063 u22 22)⟩,⟨(R u43 Z1789 43),Z5027,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2512 113),Z5654,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z398,Z3524,Z7284,Z398⟩,⟨Z1253,(R (R Z4736 u8 8) u22 22),Z1253,Z1253⟩,⟨Z1965,Z5271,Z1965,Z1965⟩,⟨Z2670,Z5784,Z2670,Z2670⟩⟩,⟨⟨Z618,Z3759,(R Z7561 u118 118),Z618⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R (R Z4828 u8 8) u26 26) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2097,(R Z5476 u22 22),Z2097,Z2097⟩,⟨Z2853,Z6438,Z2853,Z2853⟩⟩,⟨⟨Z936,(R (R (R Z3999 u8 8) u26 26) u90 90),Z7736,Z936⟩,⟨Z1611,Z4921,Z1611,Z1611⟩,⟨(R u107 Z2272 107),(R (R Z5588 u26 26) u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3047 u124 124),Z6821,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3147 109),(R Z6852 u118 118),(R u65 Z20 65)⟩,⟨Z994,Z4108,(R Z7762 u64 64),Z994⟩,⟨Z1655,(R Z4962 u22 22),Z1655,Z1655⟩,⟨(R u109 Z2324 109),(R (R Z5608 u26 26) u90 90),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z191,Z3353,Z7076,Z191⟩,⟨(R (R Z1146 u70 70) u118 118),Z4512,(R (R Z1146 u70 70) u118 118),(R (R Z1146 u70 70) u118 118)⟩,⟨Z1858,(R Z5194 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2551 113),(R Z5714 u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3585,(R Z7452 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨Z1381,(R Z4775 u8 8),Z1381,Z1381⟩,⟨Z2032,(R Z5332 u87 87),Z2032,Z2032⟩,⟨(R Z2731 u118 118),Z5828,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R Z746 u16 16),Z3811,Z7640,(R Z746 u16 16)⟩,⟨Z1513,(R Z4855 u8 8),Z1513,Z1513⟩,⟨Z2196,(R (R (R (R Z5518 u26 26) u87 87) u90 90) u124 124),Z2196,Z2196⟩,⟨(R Z2890 u118 118),(R Z6650 u64 64),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3210 u110 110) u118 118),Z6875,(R u1 Z38 1)⟩,⟨Z1016,Z4220,(R Z7787 u118 118),Z1016⟩,⟨Z1678,(R (R Z4984 u26 26) u90 90),Z1678,Z1678⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5626 u26 26) u90 90),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3418,(R Z7136 u64 64),(R (R Z269 u8 8) u14 14)⟩,⟨Z1163,(R Z4612 u124 124),Z1163,Z1163⟩,⟨Z1885,(R Z5224 u87 87),Z1885,Z1885⟩,⟨(R u113 Z2604 113),Z5745,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3633,Z7486,(R u107 Z542 107)⟩,⟨Z1403,(R Z4794 u8 8),Z1403,Z1403⟩,⟨Z2060,Z5374,Z2060,Z2060⟩,⟨Z2796,Z5871,Z2796,Z2796⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z3854,(R Z7663 u118 118),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u78 Z1559 78),(R Z4871 u8 8),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2225 43),(R Z5540 u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2952,Z6742,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3261,(R Z6949 u70 70),(R u1 Z89 1)⟩,⟨Z1033,(R (R Z4412 u87 87) u124 124),Z7809,Z1033⟩,⟨Z1771,Z5011,Z1771,Z1771⟩,⟨(R u49 Z2496 49),(R (R Z5642 u26 26) u90 90),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3491,(R Z7172 u64 64),(R Z349 u87 87)⟩,⟨Z1239,Z4696,Z1239,Z1239⟩,⟨Z1939,Z5247,Z1939,Z1939⟩,⟨Z2648,Z5764,Z2648,Z2648⟩⟩,⟨⟨(R Z591 u16 16),Z3708,Z7528,(R Z591 u16 16)⟩,⟨Z1433,(R (R Z4815 u8 8) u87 87),Z1433,Z1433⟩,⟨Z2084,(R (R (R Z5433 u22 22) u26 26) u90 90),Z2084,Z2084⟩,⟨(R Z2836 u87 87),Z6298,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z883,Z3881,Z7685,Z883⟩,⟨Z1584,(R Z4887 u8 8),Z1584,Z1584⟩,⟨Z2242,(R Z5566 u87 87),Z2242,Z2242⟩,⟨(R u43 Z3002 43),Z6797,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3315 u124 124),(R (R Z7005 u70 70) u118 118),(R Z162 u8 8)⟩,⟨Z1076,(R (R Z4448 u26 26) u90 90),Z7834,Z1076⟩,⟨(R u107 Z1818 107),Z5034,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2517 113),Z5666,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3543,Z7399,(R u1 Z408 1)⟩,⟨(R Z1278 u26 26),(R Z4741 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R (R Z1991 u70 70) u110 110),Z5276,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2677,Z5789,Z2677,Z2677⟩⟩,⟨⟨(R Z639 u14 14),Z3763,(R Z7566 u64 64),(R Z639 u14 14)⟩,⟨Z1469,(R (R (R Z4832 u8 8) u26 26) u90 90),Z1469,Z1469⟩,⟨Z2101,(R Z5483 u22 22),Z2101,Z2101⟩,⟨(R Z2864 u64 64),(R Z6490 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z959,(R Z4020 u8 8),Z7742,Z959⟩,⟨(R Z1620 u87 87),Z4929,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R Z2294 u124 124),(R (R Z5592 u26 26) u90 90),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3074 u64 64),(R Z6825 u118 118),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3158,Z6858,(R u65 Z24 65)⟩,⟨Z998,Z4120,(R Z7768 u64 64),Z998⟩,⟨(R u80 Z1659 80),(R Z4968 u87 87),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z5612 u26 26) u90 90),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨(R u1 Z195 1),Z3373,Z7086,(R u1 Z195 1)⟩,⟨Z1151,Z4568,Z1151,Z1151⟩,⟨Z1864,Z5201,Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z5721,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3601,(R Z7460 u64 64),(R u78 Z496 78)⟩,⟨Z1385,(R Z4780 u8 8),Z1385,Z1385⟩,⟨Z2043,(R (R Z5337 u87 87) u124 124),Z2043,Z2043⟩,⟨Z2748,Z5842,Z2748,Z2748⟩⟩,⟨⟨Z750,Z3818,Z7647,Z750⟩,⟨Z1517,(R Z4859 u8 8),Z1517,Z1517⟩,⟨(R Z2203 u110 110),(R Z5524 u87 87),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u49 Z2898 49),(R Z6686 u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3235 u64 64),(R Z6882 u64 64),(R u1 Z42 1)⟩,⟨Z1020,Z4240,(R Z7792 u118 118),Z1020⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z4988 u26 26) u90 90) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2456 u64 64),(R (R Z5630 u26 26) u90 90),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3436,(R Z7148 u118 118),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1167,Z4628,Z1167,Z1167⟩,⟨Z1889,(R (R Z5235 u26 26) u90 90),Z1889,Z1889⟩,⟨(R u113 Z2614 113),(R Z5751 u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3641,Z7503,(R u107 Z551 107)⟩,⟨Z1409,(R Z4798 u8 8),Z1409,Z1409⟩,⟨(R Z2071 u8 8),Z5398,(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨Z2808,Z6006,Z2808,Z2808⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3861,(R Z7669 u118 118),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1572,(R Z4875 u8 8),Z1572,Z1572⟩,⟨(R u107 Z2229 107),(R Z5544 u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2970 u26 26),Z6779,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3293,(R Z6972 u70 70),(R u65 Z115 65)⟩,⟨Z1037,(R (R Z4421 u26 26) u90 90),Z7818,Z1037⟩,⟨Z1776,Z5015,Z1776,Z1776⟩,⟨(R u49 Z2503 49),(R (R Z5646 u26 26) u90 90),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3498,Z7235,(R u80 Z384 80)⟩,⟨Z1244,(R Z4712 u124 124),Z1244,Z1244⟩,⟨Z1953,Z5261,Z1953,Z1953⟩,⟨Z2652,Z5770,Z2652,Z2652⟩⟩,⟨⟨(R u80 Z602 80),Z3716,(R Z7538 u64 64),(R u80 Z602 80)⟩,⟨Z1445,(R (R Z4820 u8 8) u87 87),Z1445,Z1445⟩,⟨Z2088,(R (R (R Z5439 u22 22) u26 26) u90 90),Z2088,Z2088⟩,⟨Z2840,Z6406,Z2840,Z2840⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z3885,(R Z7701 u118 118),(R (R Z908 u22 22) u26 26)⟩,⟨Z1588,(R (R Z4895 u8 8) u124 124),Z1588,Z1588⟩,⟨(R u43 Z2247 43),(R Z5576 u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3011 43),(R Z6805 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3319,(R Z7020 u70 70),(R Z167 u8 8)⟩,⟨(R Z1090 u87 87),(R (R Z4456 u26 26) u90 90),(R (R Z7839 u64 64) u118 118),(R Z1090 u87 87)⟩,⟨(R u107 Z1830 107),Z5040,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2522,Z5678,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z420 1),Z3550,Z7406,(R u1 Z420 1)⟩,⟨Z1296,(R Z4745 u8 8),Z1296,Z1296⟩,⟨Z1996,Z5287,Z1996,Z1996⟩,⟨Z2681,(R Z5793 u124 124),Z2681,Z2681⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3769,(R Z7601 u118 118),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1477,(R (R (R Z4836 u8 8) u26 26) u90 90),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5500 u22 22) u124 124),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2872,(R Z6566 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z972,(R Z4044 u8 8),Z7748,Z972⟩,⟨Z1625,(R Z4938 u87 87),Z1625,Z1625⟩,⟨(R u45 Z2301 45),(R (R Z5596 u26 26) u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,Z6839,Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 Z3121 45),(R Z6844 u118 118),(R u1 Z5 1)⟩,⟨Z986,(R (R Z4070 u26 26) u90 90),(R Z7755 u118 118),Z986⟩,⟨(R Z1646 u16 16),(R Z4949 u124 124),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 Z2311 45),(R (R Z5601 u26 26) u90 90),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z181,Z3325,(R Z7029 u70 70),Z181⟩,⟨Z1123,(R (R Z4464 u26 26) u90 90),(R (R Z7845 u64 64) u118 118),Z1123⟩,⟨Z1843,Z5046,Z1843,Z1843⟩,⟨(R u49 Z2527 49),Z5696,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3559,Z7425,(R u65 Z449 65)⟩,⟨(R Z1305 u90 90),(R Z4768 u8 8),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2020,Z5305,Z2020,Z2020⟩,⟨(R u49 Z2694 49),Z5806,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 Z664 109),Z3794,Z7621,(R u109 Z664 109)⟩,⟨Z1496,(R Z4843 u8 8),Z1496,Z1496⟩,⟨Z2155,(R (R (R Z5511 u26 26) u87 87) u90 90),Z2155,Z2155⟩,⟨Z2883,(R Z6598 u64 64),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3185,(R Z6868 u64 64),(R u65 Z29 65)⟩,⟨Z1003,(R (R Z4201 u26 26) u90 90),Z7776,Z1003⟩,⟨(R u80 Z1665 80),(R Z4977 u87 87),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u45 Z2335 45),(R (R Z5618 u26 26) u90 90),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3382,Z7111,(R u65 Z231 65)⟩,⟨Z1156,Z4582,Z1156,Z1156⟩,⟨Z1876,Z5207,Z1876,Z1876⟩,⟨(R u49 Z2578 49),Z5734,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z512,Z3615,Z7474,Z512⟩,⟨Z1393,(R (R (R Z4786 u8 8) u26 26) u90 90),Z1393,Z1393⟩,⟨Z2049,(R (R Z5344 u26 26) u90 90),Z2049,Z2049⟩,⟨(R Z2759 u22 22),Z5859,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z776,Z3830,Z7652,Z776⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z4864 u8 8),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2214 43),(R Z5533 u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2930 113),(R Z6716 u70 70),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3244,(R Z6902 u70 70),(R u65 Z64 65)⟩,⟨Z1026,(R Z4338 u22 22),Z7798,Z1026⟩,⟨Z1749,Z5001,Z1749,Z1749⟩,⟨(R u80 Z2479 80),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R Z321 u8 8),Z3462,(R Z7159 u118 118),(R Z321 u8 8)⟩,⟨Z1208,Z4656,Z1208,Z1208⟩,⟨(R u45 Z1910 45),(R (R Z5240 u26 26) u90 90),(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨Z2633,Z5756,Z2633,Z2633⟩⟩,⟨⟨Z559,Z3680,Z7510,Z559⟩,⟨Z1418,(R (R Z4806 u8 8) u22 22),Z1418,Z1418⟩,⟨Z2077,Z5408,Z2077,Z2077⟩,⟨Z2818,(R Z6074 u70 70),Z2818,Z2818⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3868,Z7675,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1577,(R (R Z4880 u8 8) u124 124),Z1577,Z1577⟩,⟨(R u107 Z2235 107),(R Z5550 u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2993 u124 124),Z6787,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3305,(R Z6994 u70 70),(R u65 Z126 65)⟩,⟨Z1042,(R (R Z4428 u26 26) u90 90),(R Z7826 u64 64),Z1042⟩,⟨Z1781,Z5022,Z1781,Z1781⟩,⟨(R u113 Z2509 113),(R (R (R Z5651 u26 26) u90 90) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z389,Z3517,(R Z7264 u64 64),Z389⟩,⟨(R Z1250 u87 87),Z4730,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z1962,Z5267,Z1962,Z1962⟩,⟨Z2664,Z5778,Z2664,Z2664⟩⟩,⟨⟨(R u80 Z609 80),Z3741,(R Z7557 u118 118),(R u80 Z609 80)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z4825 u8 8) u87 87),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2093,(R (R Z5451 u22 22) u124 124),Z2093,Z2093⟩,⟨Z2847,Z6426,Z2847,Z2847⟩⟩,⟨⟨Z932,(R (R Z3996 u8 8) u87 87),Z7724,Z932⟩,⟨Z1602,(R (R Z4901 u8 8) u124 124),Z1602,Z1602⟩,⟨(R u43 Z2252 43),(R Z5583 u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3042 107),Z6818,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3141 109),Z6848,(R u1 Z12 1)⟩,⟨Z991,Z4088,(R Z7759 u118 118),Z991⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z4954 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2321 109),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z188,Z3339,(R (R Z7035 u64 64) u70 70),Z188⟩,⟨(R Z1143 u118 118),Z4492,(R (R Z7850 u64 64) u118 118),(R Z1143 u118 118)⟩,⟨Z1853,Z5052,Z1853,Z1853⟩,⟨(R u49 Z2531 49),Z5710,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z474,Z3578,Z7447,Z474⟩,⟨Z1362,(R Z4772 u8 8),Z1362,Z1362⟩,⟨Z2025,(R (R (R Z5314 u22 22) u26 26) u90 90),Z2025,Z2025⟩,⟨(R u113 Z2720 113),Z5816,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z3800,Z7630,(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1506,(R Z4850 u8 8),Z1506,Z1506⟩,⟨Z2178,(R (R (R Z5515 u26 26) u87 87) u90 90),Z2178,Z2178⟩,⟨(R Z2887 u118 118),(R Z6628 u64 64),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩⟩,⟨⟨⟨Z35,(R Z3207 u110 110),Z6872,Z35⟩,⟨Z1007,Z4206,(R Z7783 u118 118),Z1007⟩,⟨(R u80 Z1670 80),(R (R Z4981 u26 26) u90 90),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5623 u26 26) u90 90),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3412,Z7132,(R u65 Z239 65)⟩,⟨Z1160,Z4600,Z1160,Z1160⟩,⟨Z1880,(R Z5221 u22 22),Z1880,Z1880⟩,⟨(R u49 Z2591 49),(R Z5740 u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u43 Z525 43),Z3619,Z7480,(R u43 Z525 43)⟩,⟨Z1398,(R Z4791 u8 8),Z1398,Z1398⟩,⟨Z2054,(R (R (R Z5349 u26 26) u90 90) u124 124),Z2054,Z2054⟩,⟨Z2791,(R Z5867 u124 124),Z2791,Z2791⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3845,(R Z7659 u64 64),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u78 Z1553 78),(R Z4868 u8 8),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2222 43),(R Z5537 u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,(R (R Z6730 u64 64) u70 70),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3255,(R Z6938 u70 70),(R u65 Z71 65)⟩,⟨Z1030,(R Z4388 u87 87),Z7806,Z1030⟩,⟨Z1768,Z5007,Z1768,Z1768⟩,⟨(R u49 Z2490 49),(R (R Z5639 u26 26) u90 90),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z333,Z3467,(R Z7167 u118 118),Z333⟩,⟨(R Z1223 u22 22),(R Z4684 u124 124),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u109 Z1930 109),(R (R (R Z5244 u26 26) u90 90) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2645,Z5760,Z2645,Z2645⟩⟩,⟨⟨(R Z587 u16 16),Z3688,Z7525,(R Z587 u16 16)⟩,⟨Z1430,(R (R Z4812 u8 8) u22 22),Z1430,Z1430⟩,⟨Z2081,(R (R (R (R Z5418 u22 22) u26 26) u87 87) u90 90),Z2081,Z2081⟩,⟨Z2830,Z6118,Z2830,Z2830⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3878,(R Z7681 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1581,(R Z4884 u8 8),Z1581,Z1581⟩,⟨(R u107 Z2239 107),(R Z5561 u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2997 u90 90),(R Z6792 u64 64),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨Z139,(R Z3312 u124 124),(R Z6998 u70 70),Z139⟩,⟨(R Z1064 u22 22),(R (R Z4436 u26 26) u90 90),(R Z7831 u64 64),(R Z1064 u22 22)⟩,⟨(R u43 Z1802 43),Z5028,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2513 113),Z5657,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u80 Z399 80),Z3525,(R (R Z7289 u64 64) u118 118),(R u80 Z399 80)⟩,⟨Z1254,(R (R Z4737 u8 8) u87 87),Z1254,Z1254⟩,⟨Z1967,Z5272,Z1967,Z1967⟩,⟨Z2673,Z5785,Z2673,Z2673⟩⟩,⟨⟨(R u45 Z631 45),Z3760,(R Z7562 u118 118),(R u45 Z631 45)⟩,⟨Z1466,(R (R (R Z4829 u8 8) u26 26) u90 90),Z1466,Z1466⟩,⟨Z2098,(R Z5480 u22 22),Z2098,Z2098⟩,⟨Z2856,Z6442,Z2856,Z2856⟩⟩,⟨⟨Z956,(R (R (R Z4000 u8 8) u26 26) u90 90),(R Z7737 u118 118),Z956⟩,⟨Z1614,(R (R Z4924 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u107 Z2273 107),(R (R Z5589 u26 26) u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3056,Z6822,Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3150 109),(R Z6855 u64 64),(R u65 Z21 65)⟩,⟨Z995,(R Z4112 u124 124),(R Z7763 u118 118),Z995⟩,⟨Z1656,(R (R Z4963 u22 22) u124 124),Z1656,Z1656⟩,⟨(R u109 Z2325 109),(R (R Z5609 u26 26) u90 90),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z192,Z3357,Z7077,Z192⟩,⟨(R (R Z1147 u70 70) u118 118),Z4554,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z1859,(R (R Z5195 u26 26) u90 90),Z1859,Z1859⟩,⟨(R u113 Z2552 113),Z5715,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3589,Z7455,(R (R Z485 u14 14) u26 26)⟩,⟨Z1382,(R Z4776 u8 8),Z1382,Z1382⟩,⟨Z2035,(R Z5333 u87 87),Z2035,Z2035⟩,⟨Z2736,Z5830,Z2736,Z2736⟩⟩,⟨⟨(R Z747 u16 16),Z3813,Z7644,(R Z747 u16 16)⟩,⟨Z1514,(R (R Z4856 u8 8) u124 124),Z1514,Z1514⟩,⟨Z2197,(R (R (R Z5519 u26 26) u87 87) u90 90),Z2197,Z2197⟩,⟨Z2891,(R Z6658 u118 118),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3211,(R Z6877 u64 64),(R u1 Z39 1)⟩,⟨Z1017,Z4224,Z7788,Z1017⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z4985 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5627 u26 26) u90 90),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3432,(R Z7141 u118 118),(R (R Z270 u8 8) u22 22)⟩,⟨Z1164,Z4616,Z1164,Z1164⟩,⟨Z1886,(R Z5225 u87 87),Z1886,Z1886⟩,⟨(R u113 Z2605 113),Z5746,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3635,(R Z7487 u64 64),(R u107 Z545 107)⟩,⟨Z1404,(R Z4795 u8 8),Z1404,Z1404⟩,⟨Z2061,Z5377,Z2061,Z2061⟩,⟨Z2797,Z5903,Z2797,Z2797⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z3858,Z7664,(R u80 (R u78 Z816 78) 80)⟩,⟨(R u78 Z1561 78),(R Z4872 u8 8),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u107 Z2226 107),(R Z5541 u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2957,(R Z6747 u64 64),Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3262,(R Z6957 u70 70),(R u1 Z91 1)⟩,⟨Z1034,(R Z4414 u87 87),(R Z7812 u118 118),Z1034⟩,⟨Z1772,Z5012,Z1772,Z1772⟩,⟨(R u49 Z2497 49),(R (R Z5643 u26 26) u90 90),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3493,Z7195,(R Z350 u87 87)⟩,⟨Z1240,(R Z4700 u124 124),Z1240,Z1240⟩,⟨Z1943,Z5248,Z1943,Z1943⟩,⟨Z2649,Z5766,Z2649,Z2649⟩⟩,⟨⟨(R u80 Z592 80),Z3712,Z7529,(R u80 Z592 80)⟩,⟨(R Z1435 u26 26),(R (R Z4816 u8 8) u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2085,(R (R (R Z5435 u22 22) u26 26) u90 90),Z2085,Z2085⟩,⟨(R Z2837 u87 87),(R Z6348 u64 64),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z3882,(R Z7686 u64 64),(R (R Z904 u22 22) u26 26)⟩,⟨Z1585,(R Z4890 u8 8),Z1585,Z1585⟩,⟨(R u43 Z2243 43),(R Z5567 u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3005 43),Z6800,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3316 u124 124),(R (R Z7008 u64 64) u70 70),(R Z164 u8 8)⟩,⟨Z1077,(R (R Z4449 u26 26) u90 90),(R Z7836 u64 64),Z1077⟩,⟨(R u107 Z1819 107),Z5036,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2518 113),(R Z5669 u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3545,Z7401,(R u1 Z411 1)⟩,⟨(R Z1279 u26 26),(R Z4742 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R (R Z1993 u70 70) u110 110) u118 118),Z5277,(R (R (R Z1993 u70 70) u110 110) u118 118),(R (R (R Z1993 u70 70) u110 110) u118 118)⟩,⟨(R Z2678 u124 124),Z5790,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3764,Z7569,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1471,(R (R (R Z4833 u8 8) u26 26) u90 90),Z1471,Z1471⟩,⟨Z2102,(R Z5484 u22 22),Z2102,Z2102⟩,⟨(R Z2865 u64 64),(R Z6532 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z960,(R Z4032 u8 8),Z7743,Z960⟩,⟨Z1621,Z4932,Z1621,Z1621⟩,⟨(R u45 Z2298 45),(R (R Z5593 u26 26) u90 90),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3075 u64 64),Z6826,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3176,(R Z6859 u118 118),(R u65 Z25 65)⟩,⟨Z999,Z4190,Z7769,Z999⟩,⟨Z1660,(R Z4969 u87 87),Z1660,Z1660⟩,⟨(R u45 Z2330 45),(R (R Z5613 u26 26) u90 90),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z199 1),Z3375,(R Z7091 u118 118),(R u1 Z199 1)⟩,⟨Z1152,Z4574,Z1152,Z1152⟩,⟨Z1866,Z5202,Z1866,Z1866⟩,⟨(R Z2574 u118 118),Z5724,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u78 Z498 78),Z3602,Z7462,(R u78 Z498 78)⟩,⟨Z1387,(R (R Z4781 u8 8) u124 124),Z1387,Z1387⟩,⟨Z2044,(R Z5339 u87 87),Z2044,Z2044⟩,⟨Z2751,Z5843,Z2751,Z2751⟩⟩,⟨⟨(R u80 Z752 80),Z3820,(R Z7648 u118 118),(R u80 Z752 80)⟩,⟨Z1518,(R Z4860 u8 8),Z1518,Z1518⟩,⟨(R Z2204 u110 110),(R Z5525 u87 87),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u49 Z2902 49),(R (R Z6698 u64 64) u118 118),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3236 u64 64),(R Z6883 u64 64),(R u1 Z43 1)⟩,⟨Z1021,(R Z4244 u124 124),(R (R Z7793 u64 64) u118 118),Z1021⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z4989 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2457 u16 16),(R (R Z5631 u26 26) u90 90),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z300,Z3437,(R Z7151 u64 64),Z300⟩,⟨Z1170,Z4632,Z1170,Z1170⟩,⟨Z1890,(R (R Z5236 u26 26) u90 90),Z1890,Z1890⟩,⟨(R u113 Z2616 113),Z5752,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3642,Z7505,(R u107 Z554 107)⟩,⟨Z1410,(R (R (R Z4799 u8 8) u22 22) u87 87),Z1410,Z1410⟩,⟨(R Z2072 u8 8),Z5399,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2809,Z6007,Z2809,Z2809⟩⟩,⟨⟨(R u80 Z820 80),Z3862,Z7670,(R u80 Z820 80)⟩,⟨Z1573,(R Z4876 u8 8),Z1573,Z1573⟩,⟨(R u107 Z2230 107),(R Z5545 u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2971 u26 26),Z6781,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3294,(R Z6976 u70 70),(R u65 Z116 65)⟩,⟨Z1038,(R (R Z4422 u26 26) u90 90),(R Z7819 u118 118),Z1038⟩,⟨Z1777,Z5017,Z1777,Z1777⟩,⟨(R u49 Z2505 49),(R (R (R Z5647 u26 26) u90 90) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z385,Z3500,Z7249,Z385⟩,⟨Z1245,Z4716,Z1245,Z1245⟩,⟨Z1955,Z5262,Z1955,Z1955⟩,⟨Z2653,Z5772,Z2653,Z2653⟩⟩,⟨⟨(R u80 Z603 80),Z3719,Z7550,(R u80 Z603 80)⟩,⟨Z1447,(R (R Z4821 u8 8) u87 87),Z1447,Z1447⟩,⟨Z2089,(R (R (R (R Z5440 u22 22) u26 26) u90 90) u124 124),Z2089,Z2089⟩,⟨Z2841,Z6410,Z2841,Z2841⟩⟩,⟨⟨Z921,Z3886,(R Z7704 u64 64),Z921⟩,⟨Z1589,(R Z4896 u8 8),Z1589,Z1589⟩,⟨(R u43 Z2248 43),(R Z5577 u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3016 43),Z6808,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨Z173,Z3320,(R (R Z7021 u64 64) u70 70),Z173⟩,⟨(R Z1091 u87 87),(R (R (R Z4458 u26 26) u90 90) u124 124),(R Z7841 u64 64),(R Z1091 u87 87)⟩,⟨Z1833,Z5041,Z1833,Z1833⟩,⟨(R u49 Z2523 49),Z5680,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3551,(R Z7407 u118 118),(R u1 Z423 1)⟩,⟨Z1299,(R Z4747 u8 8),Z1299,Z1299⟩,⟨Z2003,Z5293,Z2003,Z2003⟩,⟨(R u49 Z2682 49),Z5797,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 Z657 109),Z3771,(R Z7604 u64 64),(R u109 Z657 109)⟩,⟨Z1489,(R (R (R Z4837 u8 8) u26 26) u90 90),Z1489,Z1489⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5502 u22 22),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2873,Z6578,Z2873,Z2873⟩⟩,⟨⟨Z982,(R Z4048 u8 8),(R Z7750 u118 118),Z982⟩,⟨Z1626,(R (R Z4939 u26 26) u90 90),Z1626,Z1626⟩,⟨(R u45 Z2306 45),(R (R Z5597 u26 26) u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3108 45),Z6840,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3134 109),Z6845,(R u1 Z8 1)⟩,⟨(R Z988 u87 87),(R (R Z4071 u26 26) u90 90),Z7756,(R Z988 u87 87)⟩,⟨(R Z1647 u64 64),Z4951,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 Z2312 45),(R (R Z5602 u26 26) u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z185,Z3326,(R (R Z7030 u64 64) u70 70),Z185⟩,⟨Z1126,(R (R Z4465 u26 26) u90 90),(R Z7847 u64 64),Z1126⟩,⟨Z1847,Z5047,Z1847,Z1847⟩,⟨(R u49 Z2528 49),(R Z5699 u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z455,Z3560,Z7426,Z455⟩,⟨Z1306,(R (R Z4769 u8 8) u22 22),Z1306,Z1306⟩,⟨Z2021,Z5306,Z2021,Z2021⟩,⟨Z2705,Z5807,Z2705,Z2705⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z3795,(R Z7622 u64 64),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1500,(R Z4845 u8 8),Z1500,Z1500⟩,⟨Z2175,(R (R (R Z5512 u26 26) u87 87) u90 90),Z2175,Z2175⟩,⟨Z2884,(R Z6599 u64 64),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3191,Z6869,(R u65 Z30 65)⟩,⟨Z1004,(R (R Z4202 u26 26) u90 90),(R Z7778 u118 118),Z1004⟩,⟨(R u80 Z1667 80),(R Z4978 u87 87),(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u45 Z2337 45),(R (R Z5620 u26 26) u90 90),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3384,(R Z7114 u118 118),(R u65 Z232 65)⟩,⟨Z1157,Z4584,Z1157,Z1157⟩,⟨Z1877,(R (R Z5208 u22 22) u87 87),Z1877,Z1877⟩,⟨(R u49 Z2579 49),(R Z5735 u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3616,(R Z7475 u118 118),(R u43 Z519 43)⟩,⟨Z1394,(R Z4787 u8 8),Z1394,Z1394⟩,⟨Z2050,(R (R Z5346 u26 26) u90 90),Z2050,Z2050⟩,⟨(R Z2760 u22 22),(R Z5860 u124 124),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z3831,Z7655,(R u80 (R u78 Z804 78) 80)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z4865 u8 8) u124 124),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2217 43),(R Z5534 u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2934 113),(R Z6721 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3246,(R Z6910 u70 70),(R u65 Z65 65)⟩,⟨Z1027,(R (R (R Z4371 u26 26) u87 87) u90 90),Z7803,Z1027⟩,⟨Z1754,Z5003,Z1754,Z1754⟩,⟨(R u80 Z2480 80),(R (R Z5636 u26 26) u90 90),(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨(R Z322 u8 8),Z3463,Z7160,(R Z322 u8 8)⟩,⟨Z1210,Z4670,Z1210,Z1210⟩,⟨(R u109 Z1918 109),(R (R Z5241 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2636,Z5757,Z2636,Z2636⟩⟩,⟨⟨Z565,Z3683,Z7522,Z565⟩,⟨Z1419,(R (R Z4809 u8 8) u22 22),Z1419,Z1419⟩,⟨Z2078,(R Z5409 u124 124),Z2078,Z2078⟩,⟨Z2819,(R Z6078 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3873,(R Z7677 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1578,(R Z4881 u8 8),Z1578,Z1578⟩,⟨(R u107 Z2236 107),(R Z5551 u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2994 u90 90) u124 124),Z6788,(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3306,(R Z6995 u70 70),(R u65 Z127 65)⟩,⟨Z1057,(R (R Z4429 u26 26) u90 90),(R Z7828 u118 118),Z1057⟩,⟨Z1782,Z5023,Z1782,Z1782⟩,⟨(R u113 Z2510 113),(R (R Z5652 u26 26) u90 90),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u80 Z396 80),Z3519,Z7281,(R u80 Z396 80)⟩,⟨(R Z1251 u87 87),(R Z4734 u8 8),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z1963,Z5268,Z1963,Z1963⟩,⟨Z2666,Z5779,Z2666,Z2666⟩⟩,⟨⟨(R u80 Z610 80),Z3756,Z7558,(R u80 Z610 80)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R (R Z4826 u8 8) u26 26) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2094,(R Z5473 u22 22),Z2094,Z2094⟩,⟨Z2850,Z6430,Z2850,Z2850⟩⟩,⟨⟨(R Z933 u90 90),(R (R (R Z3997 u8 8) u26 26) u90 90),(R Z7728 u118 118),(R Z933 u90 90)⟩,⟨Z1605,(R (R Z4902 u8 8) u124 124),Z1605,Z1605⟩,⟨(R u107 Z2269 107),(R (R Z5585 u87 87) u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3044 107),Z6819,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3143 109),Z6850,(R u1 Z18 1)⟩,⟨Z992,Z4100,Z7760,Z992⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z4957 u22 22),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2322 109),(R (R Z5606 u26 26) u90 90),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z189,Z3351,(R (R Z7036 u64 64) u70 70),Z189⟩,⟨(R (R Z1144 u70 70) u118 118),Z4506,(R (R Z7851 u64 64) u118 118),(R (R Z1144 u70 70) u118 118)⟩,⟨Z1854,Z5053,Z1854,Z1854⟩,⟨(R u49 Z2532 49),Z5711,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3581,Z7448,(R (R Z480 u14 14) u26 26)⟩,⟨Z1365,(R Z4773 u8 8),Z1365,Z1365⟩,⟨Z2026,(R (R (R Z5327 u26 26) u87 87) u90 90),Z2026,Z2026⟩,⟨(R u113 Z2725 113),Z5818,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z724,Z3801,(R Z7632 u64 64),Z724⟩,⟨Z1507,(R Z4851 u8 8),Z1507,Z1507⟩,⟨Z2179,(R (R (R Z5516 u26 26) u87 87) u90 90),Z2179,Z2179⟩,⟨(R Z2888 u118 118),Z6630,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3208 u110 110) u118 118),(R Z6873 u64 64),(R u1 Z36 1)⟩,⟨Z1008,Z4208,Z7784,Z1008⟩,⟨(R u80 Z1671 80),(R (R Z4982 u26 26) u90 90),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5624 u26 26) u90 90),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z244 u70 70),Z3415,(R Z7133 u118 118),(R Z244 u70 70)⟩,⟨Z1161,Z4604,Z1161,Z1161⟩,⟨Z1882,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1882,Z1882⟩,⟨(R u113 Z2602 113),Z5742,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3620,(R Z7482 u64 64),(R u43 Z530 43)⟩,⟨Z1399,(R Z4792 u8 8),Z1399,Z1399⟩,⟨Z2055,(R (R Z5350 u26 26) u90 90),Z2055,Z2055⟩,⟨Z2794,Z5868,Z2794,Z2794⟩⟩,⟨⟨(R u80 Z809 80),Z3847,Z7660,(R u80 Z809 80)⟩,⟨Z1554,(R Z4869 u8 8),Z1554,Z1554⟩,⟨(R u43 Z2223 43),(R Z5538 u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2947,Z6733,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3258,(R Z6939 u70 70),(R Z87 u70 70)⟩,⟨Z1031,(R Z4392 u87 87),(R Z7807 u64 64),Z1031⟩,⟨Z1769,Z5008,Z1769,Z1769⟩,⟨(R u49 Z2492 49),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z335,Z3488,(R (R Z7169 u64 64) u118 118),Z335⟩,⟨(R (R Z1224 u8 8) u22 22),Z4688,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u109 Z1931 109),(R (R Z5245 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2646,Z5762,Z2646,Z2646⟩⟩,⟨⟨(R Z588 u16 16),Z3690,Z7526,(R Z588 u16 16)⟩,⟨Z1431,(R (R (R (R Z4813 u8 8) u26 26) u87 87) u90 90),Z1431,Z1431⟩,⟨Z2082,(R (R (R Z5431 u22 22) u26 26) u90 90),Z2082,Z2082⟩,⟨Z2834,Z6182,Z2834,Z2834⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3879,(R Z7682 u118 118),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1582,(R Z4885 u8 8),Z1582,Z1582⟩,⟨(R u107 Z2240 107),(R Z5562 u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2998 u90 90) u124 124),Z6794,(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z141,(R Z3313 u124 124),(R (R Z7000 u64 64) u70 70),Z141⟩,⟨(R Z1065 u22 22),(R (R Z4440 u26 26) u90 90),(R Z7832 u64 64),(R Z1065 u22 22)⟩,⟨Z1807,Z5031,Z1807,Z1807⟩,⟨(R u113 Z2515 113),Z5662,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z402 u70 70),Z3536,(R Z7291 u64 64),(R Z402 u70 70)⟩,⟨(R Z1275 u26 26),(R (R (R Z4738 u8 8) u26 26) u90 90),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1970,(R Z5274 u124 124),Z1970,Z1970⟩,⟨(R Z2675 u124 124),(R Z5787 u124 124),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u45 Z633 45),Z3761,(R (R Z7563 u64 64) u118 118),(R u45 Z633 45)⟩,⟨Z1467,(R (R (R Z4830 u8 8) u26 26) u90 90),Z1467,Z1467⟩,⟨Z2099,(R Z5481 u22 22),Z2099,Z2099⟩,⟨Z2859,(R Z6446 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z957,(R Z4004 u8 8),(R Z7740 u64 64),Z957⟩,⟨Z1617,Z4926,Z1617,Z1617⟩,⟨(R u107 Z2275 107),(R (R Z5590 u26 26) u90 90),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3067,Z6823,Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3151 109),Z6856,(R u65 Z22 65)⟩,⟨Z996,Z4114,(R (R Z7765 u64 64) u118 118),Z996⟩,⟨(R u80 Z1657 80),(R Z4965 u22 22),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2326 109),(R (R Z5610 u26 26) u90 90),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z193,Z3359,(R Z7078 u118 118),Z193⟩,⟨Z1149,Z4556,Z1149,Z1149⟩,⟨Z1861,Z5197,Z1861,Z1861⟩,⟨(R u113 Z2556 113),Z5716,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3591,Z7456,(R u78 Z486 78)⟩,⟨Z1383,(R Z4777 u8 8),Z1383,Z1383⟩,⟨Z2038,(R Z5335 u87 87),Z2038,Z2038⟩,⟨Z2742,Z5831,Z2742,Z2742⟩⟩,⟨⟨(R Z748 u16 16),Z3816,Z7645,(R Z748 u16 16)⟩,⟨Z1515,(R Z4857 u8 8),Z1515,Z1515⟩,⟨Z2201,(R (R (R Z5520 u26 26) u87 87) u90 90),Z2201,Z2201⟩,⟨(R Z2892 u118 118),(R Z6669 u64 64),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3232 u64 64),(R Z6879 u118 118),(R u1 Z40 1)⟩,⟨Z1018,Z4232,(R Z7790 u64 64),Z1018⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z4986 u26 26) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5628 u26 26) u90 90),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3433,(R Z7144 u64 64),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1165,Z4620,Z1165,Z1165⟩,⟨Z1887,(R Z5230 u87 87),Z1887,Z1887⟩,⟨(R u113 Z2612 113),Z5749,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3637,Z7492,(R u107 Z547 107)⟩,⟨Z1407,(R (R Z4796 u8 8) u124 124),Z1407,Z1407⟩,⟨Z2063,Z5381,Z2063,Z2063⟩,⟨Z2806,Z5978,Z2806,Z2806⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z3859,Z7667,(R u80 (R u78 Z817 78) 80)⟩,⟨(R u78 Z1565 78),(R (R Z4873 u8 8) u124 124),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u107 Z2227 107),(R Z5542 u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2958,Z6758,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3263,(R (R Z6958 u64 64) u70 70),(R u1 Z92 1)⟩,⟨Z1035,(R Z4416 u87 87),(R Z7813 u118 118),Z1035⟩,⟨Z1774,Z5013,Z1774,Z1774⟩,⟨(R u49 Z2499 49),(R (R (R Z5644 u26 26) u90 90) u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3495,(R Z7226 u64 64),(R Z351 u87 87)⟩,⟨Z1242,Z4704,Z1242,Z1242⟩,⟨Z1949,Z5258,Z1949,Z1949⟩,⟨Z2650,Z5767,Z2650,Z2650⟩⟩,⟨⟨(R u80 Z597 80),Z3713,(R Z7530 u64 64),(R u80 Z597 80)⟩,⟨(R Z1437 u26 26),(R (R Z4817 u8 8) u87 87),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2086,(R (R (R Z5437 u22 22) u26 26) u90 90),Z2086,Z2086⟩,⟨(R Z2838 u87 87),Z6350,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z3883,(R Z7687 u64 64),(R (R Z905 u22 22) u26 26)⟩,⟨Z1586,(R Z4892 u8 8),Z1586,Z1586⟩,⟨(R u43 Z2245 43),(R Z5573 u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3007 43),Z6801,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨Z165,Z3317,(R Z7010 u70 70),Z165⟩,⟨Z1078,(R (R Z4450 u26 26) u90 90),(R Z7837 u118 118),Z1078⟩,⟨(R u107 Z1827 107),Z5037,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2519 113),Z5670,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3546,Z7402,(R u1 Z414 1)⟩,⟨Z1292,(R Z4743 u8 8),Z1292,Z1292⟩,⟨(R (R (R Z1994 u70 70) u110 110) u118 118),Z5280,(R (R (R Z1994 u70 70) u110 110) u118 118),(R (R (R Z1994 u70 70) u110 110) u118 118)⟩,⟨(R Z2679 u124 124),Z5791,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3765,(R Z7584 u118 118),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1472,(R (R (R Z4834 u8 8) u26 26) u90 90),Z1472,Z1472⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5489 u22 22),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2866 u64 64),Z6545,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z970,(R Z4036 u8 8),(R Z7744 u118 118),Z970⟩,⟨(R Z1622 u87 87),Z4935,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2299 45),(R (R Z5594 u26 26) u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3077 u64 64),(R Z6828 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3179 u64 64),Z6860,(R u65 Z26 65)⟩,⟨Z1000,Z4192,Z7771,Z1000⟩,⟨(R u80 Z1661 80),(R Z4973 u87 87),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u45 Z2331 45),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3376,Z7098,(R u1 Z200 1)⟩,⟨Z1153,Z4576,Z1153,Z1153⟩,⟨Z1867,Z5203,Z1867,Z1867⟩,⟨Z2575,Z5727,Z2575,Z2575⟩⟩,⟨⟨Z500,Z3603,Z7463,Z500⟩,⟨Z1388,(R Z4782 u8 8),Z1388,Z1388⟩,⟨Z2046,(R (R Z5340 u26 26) u90 90),Z2046,Z2046⟩,⟨Z2755,Z5845,Z2755,Z2755⟩⟩,⟨⟨(R u80 Z755 80),Z3823,Z7649,(R u80 Z755 80)⟩,⟨Z1519,(R Z4861 u8 8),Z1519,Z1519⟩,⟨(R Z2206 u110 110),(R Z5526 u87 87),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u113 Z2921 113),(R (R Z6700 u64 64) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3239,(R Z6889 u70 70),(R u1 Z44 1)⟩,⟨Z1022,Z4248,(R Z7795 u64 64),Z1022⟩,⟨Z1731,(R (R Z4990 u26 26) u90 90),Z1731,Z1731⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5632 u26 26) u90 90),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z314,Z3439,Z7152,Z314⟩,⟨Z1172,Z4636,Z1172,Z1172⟩,⟨(R u45 Z1892 45),(R (R Z5237 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),Z5753,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3654,Z7507,(R u107 Z556 107)⟩,⟨Z1411,(R (R (R (R Z4800 u8 8) u22 22) u26 26) u90 90),Z1411,Z1411⟩,⟨(R Z2074 u8 8),Z5401,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2810,Z6008,Z2810,Z2810⟩⟩,⟨⟨(R u80 Z821 80),Z3863,(R Z7672 u64 64),(R u80 Z821 80)⟩,⟨Z1574,(R Z4877 u8 8),Z1574,Z1574⟩,⟨(R u107 Z2232 107),(R Z5546 u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2972 u26 26),Z6783,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3298,(R Z6977 u70 70),(R u65 Z117 65)⟩,⟨Z1039,(R (R Z4423 u26 26) u90 90),Z7821,Z1039⟩,⟨Z1778,(R Z5018 u124 124),Z1778,Z1778⟩,⟨(R u113 Z2506 113),(R (R Z5648 u26 26) u90 90),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z386,Z3501,Z7254,Z386⟩,⟨Z1246,Z4720,Z1246,Z1246⟩,⟨Z1956,Z5263,Z1956,Z1956⟩,⟨Z2654,Z5773,Z2654,Z2654⟩⟩,⟨⟨(R u80 Z604 80),Z3722,(R Z7551 u64 64),(R u80 Z604 80)⟩,⟨Z1456,(R (R Z4822 u8 8) u87 87),Z1456,Z1456⟩,⟨Z2090,(R (R (R Z5441 u22 22) u26 26) u90 90),Z2090,Z2090⟩,⟨Z2843,Z6414,Z2843,Z2843⟩⟩,⟨⟨Z922,(R Z3976 u8 8),(R Z7708 u118 118),Z922⟩,⟨Z1591,(R (R Z4898 u8 8) u124 124),Z1591,Z1591⟩,⟨(R u43 Z2249 43),(R (R Z5578 u87 87) u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3018 43),Z6812,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z174,Z3321,(R Z7022 u70 70),Z174⟩,⟨Z1093,(R (R (R Z4460 u26 26) u90 90) u124 124),(R Z7842 u64 64),Z1093⟩,⟨Z1837,Z5042,Z1837,Z1837⟩,⟨(R u49 Z2524 49),Z5682,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3553,Z7408,(R u65 Z434 65)⟩,⟨(R Z1301 u90 90),(R (R Z4748 u8 8) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2006,Z5298,Z2006,Z2006⟩,⟨(R u49 Z2686 49),Z5798,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u109 Z659 109),Z3773,(R Z7608 u118 118),(R u109 Z659 109)⟩,⟨Z1490,(R Z4838 u8 8),Z1490,Z1490⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5508 u22 22),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2874,(R Z6586 u118 118),Z2874,Z2874⟩⟩,⟨⟨(R Z983 u87 87),Z4056,Z7751,(R Z983 u87 87)⟩,⟨Z1627,Z4944,Z1627,Z1627⟩,⟨(R u45 Z2308 45),(R (R Z5598 u26 26) u90 90),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3111 45),Z6841,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37641 ok37641)
