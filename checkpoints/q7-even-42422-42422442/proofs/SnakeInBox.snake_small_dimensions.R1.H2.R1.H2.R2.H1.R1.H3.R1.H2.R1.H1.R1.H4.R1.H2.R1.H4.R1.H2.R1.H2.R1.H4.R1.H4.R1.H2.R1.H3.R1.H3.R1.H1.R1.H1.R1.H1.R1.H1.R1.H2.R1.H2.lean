import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358985919) (lf 8781713131959281877052) (lf 57349)) (node (lf 10773348927598900822020) (lf 900814493138354192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 950362884595482632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 855760899175546892) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731907719) (lf 3244331) (lf 9731907719) (lf 9731907719)) (node (lf 26941189349415) (lf 139648580960286) (lf 26941189349415) (lf 26941189349415)) (node (lf 59929625501773) (lf 936838888017231908) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846266603) (lf 9002812830075578630164) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124972175) (lf 3440993) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325524299827) (lf 13422559304) (lf 64325524299827) (lf 64325524299827)) (node (lf 942163) (lf 134155384815672) (lf 942163) (lf 942163)) (node (lf 140753462198480) (lf 1153055656032239652) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 810731505810817156) (lf 107212585041944) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638710399019) (lf 927853684967718988) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 846751500763267080) (lf 761931) (lf 761931)) (node (lf 13872496543863466164280) (lf 140753058463792) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597579) (lf 17249067201) (lf 1597579) (lf 1597579)) (node (lf 12282355879) (lf 11543969816) (lf 12282355879) (lf 12282355879)) (node (lf 5302198343) (lf 950363984375562252) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 1153011674090078222) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3408183) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 11677417518) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 1062972118746890278) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 9002893894868871446548) (lf 15906726061) (lf 15906726061))) (node (node (lf 9346855575561) (lf 3260781) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593337364) (lf 138552693194836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 1071979319612260414) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 8781496947082539794470) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282224791) (lf 1597536) (lf 12282224791) (lf 12282224791)) (node (lf 106115557138605) (lf 1135002771930955822) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056415) (lf 1062924286098341896) (lf 2056415) (lf 2056415)) (node (lf 1153058410180968664) (lf 8781505960878864318514) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 13221568645) (lf 13221568645)) (node (lf 15570600072) (lf 94568201011224) (lf 15570600072) (lf 15570600072)) (node (lf 99135164195684672269221896) (lf 1004410478573158414) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 140747018272782) (lf 16577781927) (lf 16577781927))) (node (node (lf 1206973497100812292) (lf 3350935) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1071961176664260774) (lf 116560312827956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912858300559) (lf 1071972721200316458) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438291535) (lf 140748494602276) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 44533509398537) (lf 3408249) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 819741997492781086) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 6936606350433440595976) (lf 1777875) (lf 1777875)) (node (lf 136905641205973) (lf 140748897321002) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 118757524668552) (lf 107214598307894) (lf 118757524668552) (lf 118757524668552)) (node (lf 69823216672799) (lf 1116988373153349678) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980353237) (lf 7674728314962298044424) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347548) (lf 1098982770468175928) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208302727) (lf 3211553) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 9150539907251877609496) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262138234951729288) (lf 1062965520469164052) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16712016101) (lf 7674584206371291693076) (lf 16712016101) (lf 16712016101))) (node (node (lf 918828891648401546) (lf 3539279) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 92487031319405306755432466) (lf 14227767354) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750395977) (lf 129757338239024) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 140748494667812) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 819754099771097140) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 7674512142180183867400) (lf 5973385289) (lf 5973385289)) (node (lf 8523800631) (lf 114354578456624) (lf 8523800631) (lf 8523800631))) (node (node (lf 999903581552459918) (lf 109960827043856) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1144019871287591070) (lf 139650862661690) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 876647) (lf 9002677717688710758412) (lf 876647) (lf 876647)) (node (lf 139104127525053) (lf 8707718990081450033212) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 155655) (lf 140204578824383) (lf 1153055657642852412) (lf 155655)) (node (lf 15369347237) (lf 6715398548333900709904) (lf 15369347237) (lf 15369347237)) (node (lf 125907840344261) (lf 1044957718224109576) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 1098955282677432332) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490004103) (lf 3178801) (lf 13490004103) (lf 13490004103)) (node (lf 34637904994343) (lf 1409082) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344237589254090412032012) (lf 1071979317867429924) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 882786895388934164) (lf 16040943819) (lf 16040943819))) (node (node (lf 113811198697611) (lf 3162467) (lf 113811198697611) (lf 113811198697611)) (node (lf 33538930286629) (lf 113263388508236) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728659) (lf 1044957721713770556) (lf 1728659) (lf 1728659)) (node (lf 7852679219) (lf 846767993437683750) (lf 7852679219) (lf 7852679219))) (node (node (lf 954862087049461892) (lf 13087703092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 67624059232299) (lf 864790096179003438) (lf 67624059232299) (lf 67624059232299)) (node (lf 1007699) (lf 1044909887320358920) (lf 1007699) (lf 1007699)) (node (lf 13872496542763149099064) (lf 846774590507515954) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 872488965) (lf 17249018049) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 10201022488) (lf 15503646887) (lf 15503646887)) (node (lf 15503794375) (lf 1044957718492545036) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 78069084061710) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033517067) (lf 3178809) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943849737030778894) (lf 113261375242286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898132620) (lf 950357389318963242) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 9003074038853966594068) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973577) (lf 3211631) (lf 1140973577) (lf 1140973577)) (node (lf 99517816152213) (lf 17046683744) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 1071979320014913604) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329300533) (lf 1153035864956862502) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1677893641) (lf 878300893987373086) (lf 1677893641) (lf 1677893641)) (node (lf 138551351550132) (lf 1144019870146347054) (lf 138551351550132) (lf 138551351550132)) (node (lf 2056395) (lf 7010609499510527197192) (lf 2056395) (lf 2056395)) (node (lf 8523833459) (lf 9002947954557074407474) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 11074183301) (lf 3293453) (lf 11074183301) (lf 11074183301)) (node (lf 10994736881380318601250) (lf 7379508360984463310872) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 110514274869385) (lf 1062972117136277518) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755017) (lf 8560136005003482988558) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1207006482449645572) (lf 3260741) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 167129056133136) (lf 139650057355316) (lf 167129056133136) (lf 167129056133136)) (node (lf 8781650092566125297862) (lf 140748897542186) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584176538449985582) (lf 7231925407792333471780) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 114908697059465) (lf 3187075) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638441930775) (lf 927828389891883038) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777815) (lf 9002641686692668473352) (lf 1777815) (lf 1777815)) (node (lf 139104664461493) (lf 8707709972986590625834) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671579283) (lf 136352529055840) (lf 10671579283) (lf 10671579283)) (node (lf 106115691372703) (lf 9371765743541136310324) (lf 106115691372703) (lf 106115691372703)) (node (lf 794719) (lf 8781587002582412951560) (lf 794719) (lf 794719)) (node (lf 114852565098911132447113276) (lf 1098986069003108408) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 95668115193886) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231115) (lf 1004393987374891044) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 6567806583544469602324) (lf 15638241481) (lf 15638241481))) (node (node (lf 25840603766799) (lf 3473749) (lf 25840603766799) (lf 25840603766799)) (node (lf 100067639189650) (lf 17046683706) (lf 100067639189650) (lf 100067639189650)) (node (lf 114912858317001) (lf 116010422566962) (lf 114912858317001) (lf 114912858317001)) (node (lf 17248936173) (lf 8781496945983028166692) (lf 17248936173) (lf 17248936173))) (node (node (lf 1220629) (lf 810727101253836816) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161190) (lf 918833291573428276) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120967257) (lf 6567779555349635563528) (lf 8120967257) (lf 8120967257)) (node (lf 16712130743) (lf 855787287454646320) (lf 16712130743) (lf 16712130743))) (node (node (lf 6509813785) (lf 9664462864) (lf 6509813785) (lf 6509813785)) (node (lf 140750441922748) (lf 139650862661728) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 9002749775282748817420) (lf 1925349) (lf 1925349)) (node (lf 9445872513899808129212) (lf 7674728343549600366652) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1106053) (lf 9445881521099197104318) (lf 1153049061915164752) (lf 1106053)) (node (lf 125906229502117) (lf 9371729694952907980816) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 950340894631034892) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 8707709956493916209164) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268778629) (lf 3326257) (lf 10268778629) (lf 10268778629)) (node (lf 61027123601455) (lf 13825835086) (lf 61027123601455) (lf 61027123601455)) (node (lf 130305886871749) (lf 140752454975524) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 140747420925972) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113811198828687) (lf 3211625) (lf 113811198828687) (lf 113811198828687)) (node (lf 64325255864357) (lf 138552156323916) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 140750105501756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 8781451911086266007590) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691241495) (lf 1572931) (lf 3691241495) (lf 3691241495)) (node (lf 94905178124558541550665754) (lf 819750793585803310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007643) (lf 7674647250169005228040) (lf 1007643) (lf 1007643)) (node (lf 141303956283625) (lf 1098976173398360114) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 11208532105) (lf 113259898847256) (lf 11208532105) (lf 11208532105)) (node (lf 15503777927) (lf 140746884276236) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 1098956382188994574) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3359035) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904783) (lf 138550143057966) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028331806735) (lf 1004407181917274154) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906480301) (lf 6567806592340562624548) (lf 15906480301) (lf 15906480301))) (node (node (lf 44533509398543) (lf 3482023) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702859460773) (lf 819749700785061918) (lf 134702859460773) (lf 134702859460773)) (node (lf 974937) (lf 1062977070374420584) (lf 974937) (lf 974937)) (node (lf 136905641320661) (lf 140748897255466) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 84628054252196339615170568) (lf 107215269904414) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638576148527) (lf 900815589428756526) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810525) (lf 8707709954294892953608) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 855787287454646328) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1105927) (lf 3277077) (lf 1105927) (lf 1105927)) (node (lf 129204361732267) (lf 918839887301017624) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455598217) (lf 1004392886789505044) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361843598311496) (lf 1153024868229808142) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 112711552835723) (lf 3408201) (lf 112711552835723) (lf 112711552835723)) (node (lf 167129056133136) (lf 112162400469046) (lf 167129056133136) (lf 167129056133136)) (node (lf 8781650092016033906830) (lf 14965735472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 8781451909986754379812) (lf 16040943791) (lf 16040943791))) (node (node (lf 114358941237388) (lf 3416479) (lf 114358941237388) (lf 114358941237388)) (node (lf 34638307581975) (lf 105563720253470) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827015) (lf 639585917635510280) (lf 1827015) (lf 1827015)) (node (lf 9298276040563618513076) (lf 1153051258388316202) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 2080595983) (lf 864774701002719248) (lf 2080595983) (lf 2080595983)) (node (lf 140200686117023) (lf 9298077846437966217268) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827023) (lf 639588116658765836) (lf 1827023) (lf 1827023)) (node (lf 139105067245757) (lf 140751447654456) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1122313) (lf 3162407) (lf 1122313) (lf 1122313)) (node (lf 130304812884109) (lf 12886196254) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 950357388916310052) (lf 13758980235) (lf 13758980235)) (node (lf 16712016073) (lf 801722100888240148) (lf 16712016073) (lf 16712016073))) (node (node (lf 81604190059559036492267526) (lf 3424599) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 133053122240658) (lf 14228652116) (lf 133053122240658) (lf 133053122240658)) (node (lf 114912858284177) (lf 950367285460631602) (lf 114912858284177) (lf 114912858284177)) (node (lf 17248936145) (lf 9002866882067200196644) (lf 17248936145) (lf 17248936145))) (node (node (lf 10182981059645284720644) (lf 13087473688) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772813337) (lf 900819992575541302) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368585) (lf 9002749773083725561864) (lf 14564368585) (lf 14564368585)) (node (lf 17114783927) (lf 1062952873400696880) (lf 17114783927) (lf 17114783927))) (node (node (lf 303139) (lf 774706006990241808) (lf 303139) (lf 303139)) (node (lf 17181450428) (lf 1004379691844468744) (lf 17181450428) (lf 17181450428)) (node (lf 1990887) (lf 846753699786522636) (lf 1990887) (lf 1990887)) (node (lf 69827243663423) (lf 1153029269363392572) (lf 69827243663423) (lf 69827243663423))))) (node (node (node (node (lf 1138823) (lf 17249067261) (lf 1138823) (lf 1138823)) (node (lf 10847144912193109418018) (lf 9150404794865009737744) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412634141899923931268) (lf 950352989259120652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 738668407435853838) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490069641) (lf 3391797) (lf 13490069641) (lf 13490069641)) (node (lf 61026049810471) (lf 16912842876) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510062301325) (lf 1004407181648838694) (lf 121510062301325) (lf 121510062301325)) (node (lf 1639370194860933196) (lf 9002857866071852417044) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 7600842271574581174410) (lf 3342697) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64325524299797) (lf 136353267253326) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704738771093) (lf 1004410481794383934) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 7010609516003201613862) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282175639) (lf 13826023502) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 819750796135940142) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 855758700152291336) (lf 1810635) (lf 1810635)) (node (lf 1153058410315284712) (lf 8781496953679609561138) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 4630814725) (lf 4630814725)) (node (lf 11141415048) (lf 138548666662936) (lf 11141415048) (lf 11141415048)) (node (lf 44535120437257) (lf 950352989393338382) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 846754799298215950) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 3522875) (lf 11476885643) (lf 11476885643)) (node (lf 131404458746023) (lf 12886376500) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465414) (lf 1044951123436044330) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127393965) (lf 801730896981262372) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3288473613) (lf 3178869) (lf 3288473613) (lf 3288473613)) (node (lf 1098981675319574692) (lf 864786796570329118) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778311) (lf 1099008066416705644) (lf 778311) (lf 778311)) (node (lf 134706483601589) (lf 846770192461004842) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 972861642219094152) (lf 900827139535339566) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705583) (lf 7822347324439237607470) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241820749) (lf 8560145008904202862600) (lf 6241820749) (lf 6241820749)) (node (lf 17114816747) (lf 1071960072789655608) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2617434119) (lf 3440927) (lf 2617434119) (lf 2617434119)) (node (lf 1053937981860438154) (lf 1116998270905679896) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107132035209) (lf 950357387842568212) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908967) (lf 738671706507608084) (lf 1908967) (lf 1908967))) (node (node (lf 112711552835717) (lf 3457357) (lf 112711552835717) (lf 112711552835717)) (node (lf 63225610018867) (lf 136351656640566) (lf 63225610018867) (lf 63225610018867)) (node (lf 44535523155985) (lf 122608700391472) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718415) (lf 855774093315080228) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (node (lf 93696104703966975552176150) (lf 105564794617902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1630359) (lf 9002650693891923230728) (lf 1630359) (lf 1630359)) (node (lf 9298276040562678857908) (lf 1098976173398310960) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 105014032031887) (lf 98965710602256) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551768223) (lf 1116998272918945846) (lf 140200551768223) (lf 140200551768223)) (node (lf 843877) (lf 6051198665889813790732) (lf 843877) (lf 843877)) (node (lf 141304224653501) (lf 140753461166136) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9740205143286557491204) (lf 3309863) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062952877763674252) (lf 116558836432926) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679437) (lf 950362886474530852) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 801722101290909716) (lf 7315742795) (lf 7315742795))) (node (node (lf 87420906365063) (lf 3490139) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579221) (lf 17047224446) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432081) (lf 140752455090226) (lf 14027432081) (lf 14027432081)) (node (lf 17248886993) (lf 1153035864822644772) (lf 17248886993) (lf 17248886993))) (node (node (lf 99516071190661) (lf 878301993096364056) (lf 99516071190661) (lf 99516071190661)) (node (lf 1405154423445291032) (lf 136350985551930) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14564270233) (lf 7674593206973476683784) (lf 14564270233) (lf 14564270233)) (node (lf 66528440295481) (lf 1044942872669356080) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351717) (lf 810742500590780432) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 950352988990685192) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1098955282677366796) (lf 1990851) (lf 1990851)) (node (lf 14093884496544365527102) (lf 1153035866433257532) (lf 14093884496544365527102) (lf 14093884496544365527102)))))) (node (node (node (node (node (lf 90117) (lf 141304358953199) (lf 9003074060844199149628) (lf 90117)) (node (lf 10773348927598900822020) (lf 918828891647868944) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115941660810297348) (lf 1004407179635572744) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 882782497342423052) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499207) (lf 3309867) (lf 110510650499207) (lf 110510650499207)) (node (lf 34637904994347) (lf 11678351406) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928820162573) (lf 1004417077119418404) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 1153019371074240532) (lf 15906726091) (lf 15906726091))) (node (node (lf 113811198713999) (lf 3473761) (lf 113811198713999) (lf 113811198713999)) (node (lf 29140480991253) (lf 136352864600136) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745107) (lf 17181597752) (lf 1745107) (lf 1745107)) (node (lf 140753462165712) (lf 6936741474914936373286) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 954846693886673028) (lf 13087522846) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638710399003) (lf 112161729544268) (lf 34638710399003) (lf 34638710399003)) (node (lf 1007709) (lf 855758700152225800) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466033208) (lf 140753326932016) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597587) (lf 17249050873) (lf 1597587) (lf 1597587)) (node (lf 11745419399) (lf 95667712540696) (lf 11745419399) (lf 11745419399)) (node (lf 4899528711) (lf 1004407179904008204) (lf 4899528711) (lf 4899528711)) (node (lf 15369543845) (lf 6936723447322287325198) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885787659) (lf 3424567) (lf 2885787659) (lf 2885787659)) (node (lf 61027123585063) (lf 12886327342) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854109071898132676) (lf 1071979318001647654) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 1153029266679037972) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140973581) (lf 3309933) (lf 1140973581) (lf 1140973581)) (node (lf 103915996995749) (lf 139652204838996) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406084) (lf 1004417079266902084) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867061) (lf 1153024869840420902) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159239) (lf 16644595832) (lf 12282159239) (lf 12282159239)) (node (lf 139101174472885) (lf 1144009971319914542) (lf 139101174472885) (lf 139101174472885)) (node (lf 1728715) (lf 1071931485487300616) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 9002866889763781591090) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 1116987275789402136) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 936826793389326350) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 7010609502809062080526) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797105876965343236) (lf 3547567) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071952929991475342) (lf 12080382004) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131405666967695) (lf 1071979318270083114) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438094895) (lf 801730897383931940) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5436219409) (lf 3424633) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930803) (lf 864791194616905758) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827033) (lf 7010393326728413020168) (lf 1827033) (lf 1827033)) (node (lf 136905641205941) (lf 7010609518202224869418) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1269787) (lf 13087014970) (lf 1269787) (lf 1269787)) (node (lf 69823216607263) (lf 9372062977818008420398) (lf 69823216607263) (lf 69823216607263)) (node (lf 16980353229) (lf 1153029265873731592) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347516) (lf 140750239547448) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13355786375) (lf 3244321) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 1116976278525444120) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 1062972117538930708) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241481) (lf 9002749779680795328532) (lf 15638241481) (lf 15638241481))) (node (node (lf 918828891447050372) (lf 3375445) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 100617462112403) (lf 786490) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535388905489) (lf 130856849883184) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773255855) (lf 7010609514903689986084) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 98967589699636) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 9002677715489687502856) (lf 8120901717) (lf 8120901717)) (node (lf 16712130803) (lf 130849266139184) (lf 16712130803) (lf 16712130803))) (node (node (lf 999903581552427150) (lf 112159850332176) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1144019320927797406) (lf 918844288031883336) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 942183) (lf 6567779557548658819084) (lf 942183) (lf 942183)) (node (lf 9445872513900345131228) (lf 8781505966376422457404) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 155659) (lf 140204310388927) (lf 9002947961154144174142) (lf 155659)) (node (lf 12148056197) (lf 783705503892357136) (lf 12148056197) (lf 12148056197)) (node (lf 112713432342661) (lf 1062972116733624328) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 140746884055052) (lf 7315693605) (lf 7315693605))) (node (node (lf 84122371432581) (lf 3211569) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189316623) (lf 1573036) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 1098994318561935396) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 936830091722686484) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911367) (lf 3195235) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538930286613) (lf 116561923440716) (lf 33538930286613) (lf 33538930286613)) (node (lf 1744981) (lf 1062965523153518652) (lf 1744981) (lf 1744981)) (node (lf 111830139851395719213236274) (lf 1071947978161651750) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 954862087250813060) (lf 13087719478) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638576115755) (lf 7379508373079091216430) (lf 34638576115755) (lf 34638576115755)) (node (lf 679963) (lf 1098953083654111240) (lf 679963) (lf 679963)) (node (lf 141303956300021) (lf 855781789896474674) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 2483101701) (lf 1157564759124410560) (lf 2483101701) (lf 2483101701)) (node (lf 15503515783) (lf 12886147096) (lf 15503515783) (lf 15503515783)) (node (lf 13490512007) (lf 1071979316256817164) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 846754799298150414) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3211577) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904807) (lf 116559910174766) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854107422429315212) (lf 116009885696042) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 1153051256911921172) (lf 15906676909) (lf 15906676909))) (node (node (lf 26939175854089) (lf 3244399) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573477) (lf 138555109113976) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 1098994320709419076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 1153049059096592422) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3825410069) (lf 819741998096760862) (lf 3825410069) (lf 3825410069)) (node (lf 138551351550124) (lf 7527172397661583638574) (lf 138551351550124) (lf 138551351550124)) (node (lf 1663131) (lf 7231970428395444469768) (lf 1663131) (lf 1663131)) (node (lf 8523833451) (lf 9003074055346641010738) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13221666949) (lf 3326221) (lf 13221666949) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 864791194214252568) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912455614601) (lf 1071979316391034894) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361843598311524) (lf 8707709957593427836942) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1207006482650996740) (lf 3293509) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 20401496110) (lf 12214288438) (lf 20401496110) (lf 20401496110)) (node (lf 8191291231262545068174) (lf 140751649718314) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584176538181550126) (lf 7674647265562168016932) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 114908697043081) (lf 3219847) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772698647) (lf 1116979577060016158) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728711) (lf 1152998479547695112) (lf 1728711) (lf 1728711)) (node (lf 139104664330421) (lf 8781496949281563050026) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671579275) (lf 138551552344160) (lf 10671579275) (lf 10671579275)) (node (lf 140200686117047) (lf 105565196648500) (lf 140200686117047) (lf 140200686117047)) (node (lf 778319) (lf 9002947931467330224136) (lf 778319) (lf 778319)) (node (lf 14020088509751603462204) (lf 140750642249784) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 11208417415) (lf 3260709) (lf 11208417415) (lf 11208417415)) (node (lf 103915460010125) (lf 98966650126366) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996939) (lf 950352990869733412) (lf 5167996939) (lf 5167996939)) (node (lf 16712016073) (lf 765693304271880212) (lf 16712016073) (lf 16712016073))) (node (node (lf 43432789811215) (lf 3490133) (lf 43432789811215) (lf 43432789811215)) (node (lf 133053122248883) (lf 13423345736) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448525) (lf 122607492333618) (lf 14027448525) (lf 14027448525)) (node (lf 16040960209) (lf 9002857874867945439268) (lf 16040960209) (lf 16040960209))) (node (node (lf 46732801155093) (lf 107215269789712) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220161174) (lf 954862088592457780) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288921) (lf 738665109437841416) (lf 6510288921) (lf 6510288921)) (node (lf 17114783987) (lf 882808885621522480) (lf 17114783987) (lf 17114783987))) (node (node (lf 6509813777) (lf 136349106503696) (lf 6509813777) (lf 6509813777)) (node (lf 140750441922748) (lf 927851480844189768) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990885) (lf 1153012773467504652) (lf 1990885) (lf 1990885)) (node (lf 9335178535360133824700) (lf 8560172059089269456956) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1138821) (lf 9445881518900173848766) (lf 1153051262549065832) (lf 1138821)) (node (lf 1026919682631049348) (lf 864790094165737488) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111747289221) (lf 1004384090159480844) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 1153024868095590412) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370117) (lf 3162419) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060943) (lf 14228488276) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 950352991003951142) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 7010609506107596963860) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 3228009) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864341) (lf 139651667968076) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 140751649865788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846348531) (lf 9002812839971183280166) (lf 16846348531) (lf 16846348531))) (node (node (lf 10268893331) (lf 1597632) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 864791195690647598) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608356753915930) (lf 9002812823478508863496) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956283609) (lf 140749434191922) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 15637733541) (lf 116558433779736) (lf 15637733541) (lf 15637733541)) (node (lf 8486430125394151096454) (lf 140746884374540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 140747018207246) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403045515) (lf 3391803) (lf 10403045515) (lf 10403045515)) (node (lf 131404458746027) (lf 139649654702126) (lf 131404458746027) (lf 131404458746027)) (node (lf 61028197556295) (lf 950367284923760682) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590605) (lf 765702100364902436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1140957193) (lf 3359091) (lf 1140957193) (lf 1140957193)) (node (lf 134702859460757) (lf 94568603664414) (lf 134702859460757) (lf 134702859460757)) (node (lf 729111) (lf 1071984269629177960) (lf 729111) (lf 729111)) (node (lf 136905641320629) (lf 801734195918815274) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 84122774184073) (lf 107212987695134) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576148511) (lf 9150485876150976970798) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 8781496930589865377800) (lf 6510321749) (lf 6510321749)) (node (lf 16980599027) (lf 936852081955274808) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1006706695) (lf 3424537) (lf 1006706695) (lf 1006706695)) (node (lf 129204227498123) (lf 927847086555775000) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107668906181) (lf 950352989795991572) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361843598295112) (lf 7674701296663068655630) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 95117487743109) (lf 3424585) (lf 95117487743109) (lf 95117487743109)) (node (lf 20401496080) (lf 113261912113206) (lf 20401496080) (lf 20401496080)) (node (lf 1712209) (lf 122608163455024) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 9002812838871671652388) (lf 17114718439) (lf 17114718439))) (node (node (lf 114358941237384) (lf 3441021) (lf 114358941237384) (lf 114358941237384)) (node (lf 93694038668630720082395158) (lf 1144019869072605214) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023647) (lf 6936615357632695353352) (lf 2023647) (lf 2023647)) (node (lf 9298276040563618382004) (lf 97860293378096) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 2080563215) (lf 86871082516496) (lf 2080563215) (lf 2080563215)) (node (lf 105015642808479) (lf 9150539922645040398388) (lf 105015642808479) (lf 105015642808479)) (node (lf 2089183) (lf 6936615359831718608908) (lf 2089183) (lf 2089183)) (node (lf 139105067180221) (lf 140753058463800) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 40133852274697) (lf 3211559) (lf 40133852274697) (lf 40133852274697)) (node (lf 846771849111306380) (lf 109961766567966) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772278987) (lf 1004400584444756004) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 81367618945044) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365067) (lf 3359067) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 1572960) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 1062965522482430002) (lf 14027448465) (lf 14027448465)) (node (lf 17248919785) (lf 9002893903664964468772) (lf 17248919785) (lf 17248919785))) (node (node (lf 99516071190675) (lf 878288798956634136) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279136309) (lf 1116992774689718326) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885013) (lf 1153011673687425032) (lf 16711885013) (lf 16711885013)) (node (lf 16577781943) (lf 1071960072789655600) (lf 16577781943) (lf 16577781943))) (node (node (lf 319523) (lf 6641539514444890226704) (lf 319523) (lf 319523)) (node (lf 565315) (lf 1004380791356112904) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 855760899175481356) (lf 1892547) (lf 1892547)) (node (lf 69826975227967) (lf 8560226102284798001212) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1204359) (lf 141304359002305) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 927847086018904080) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 1004396184787566604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 6567779558648170446862) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490135177) (lf 3424565) (lf 13490135177) (lf 13490135177)) (node (lf 34637770743823) (lf 17047060606) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306155323533) (lf 1004410480183771174) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788191944845590604) (lf 1153024868632461332) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7600842271574581174406) (lf 3178861) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 64324987297813) (lf 138552290541646) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 1004417078864248894) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 7674692302657953431590) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 14228676692) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860085) (lf 9150404811357684154414) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056413) (lf 882780298319167496) (lf 2056413) (lf 2056413)) (node (lf 1153058410315284696) (lf 9002857882564526833714) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 9463472261) (lf 9463472261)) (node (lf 15570616484) (lf 139648178307096) (lf 15570616484) (lf 15570616484)) (node (lf 57729259970569) (lf 1004396184921784334) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 855761998687174670) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624500363) (lf 3244349) (lf 13624500363) (lf 13624500363)) (node (lf 131403384938639) (lf 109963242962996) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 1044957720505810986) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298226494919463764140) (lf 90163711967268) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44533509398541) (lf 3277173) (lf 44533509398541) (lf 44533509398541)) (node (lf 1098981675319574676) (lf 9371729702649489375262) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 974919) (lf 5239505895649074839560) (lf 974919) (lf 974919)) (node (lf 139104933028069) (lf 855777391849963562) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 118757524684948) (lf 927848737299611694) (lf 118757524684948) (lf 118757524684948)) (node (lf 69823216705567) (lf 927837187193028654) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369941) (lf 8707718961494147710984) (lf 8389369941) (lf 8389369941)) (node (lf 1144052860663513322) (lf 1098981670956531768) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 4765048839) (lf 3473695) (lf 4765048839) (lf 4765048839)) (node (lf 128654404575370) (lf 1135012669415194648) (lf 128654404575370) (lf 128654404575370)) (node (lf 8560262142083443769540) (lf 116008409301012) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915977) (lf 6936714443421567451156) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 774698310208405636) (lf 3359055) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 32439150206995) (lf 138550679928886) (lf 32439150206995) (lf 32439150206995)) (node (lf 53331750412361) (lf 114354779979824) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718383) (lf 936838887815708708) (lf 17114718383) (lf 17114718383))) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 900815594529030190) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023575) (lf 1152999579059339272) (lf 2023575) (lf 2023575)) (node (lf 2023543) (lf 140749434142768) (lf 2023543) (lf 2023543))) (node (node (lf 105014031999119) (lf 100065222246416) (lf 105014031999119) (lf 105014031999119)) (node (lf 864796144030826654) (lf 1144019870683217974) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 876645) (lf 6567707499954620760076) (lf 876645) (lf 876645)) (node (lf 141304224522429) (lf 140753863868472) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9740205143287027277830) (lf 3326247) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707709974640019669132) (lf 10603986974) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 1004406082002976804) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 6936777493816350752788) (lf 7315742763) (lf 7315742763))) (node (node (lf 96216999387271) (lf 3318163) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864371) (lf 112163608428616) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027399313) (lf 116011093688376) (lf 14027399313) (lf 14027399313)) (node (lf 1153052362330144976) (lf 1153049058962374692) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 117108257235077) (lf 107215269855256) (lf 117108257235077) (lf 117108257235077)) (node (lf 1405189058262908980) (lf 918844286689706056) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 16711884953) (lf 765686707202113544) (lf 16711884953) (lf 16711884953)) (node (lf 66528306077753) (lf 140750642249776) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1315079680977813508) (lf 819749699845537808) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1613893) (lf 1004396184519131144) (lf 1613893) (lf 1613893)) (node (lf 1089999768121016514) (lf 140746883989516) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 14093884494345342271550) (lf 8707908141265799938108) (lf 14093884494345342271550) (lf 14093884494345342271550)))))) (node (node (node (node (node (lf 155653) (lf 141304358887615) (lf 1153051259596275772) (lf 155653)) (node (lf 12148121765) (lf 1144008873016803344) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115943859833552900) (lf 950373879711924232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 936825693676175372) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268778631) (lf 3326251) (lf 10268778631) (lf 10268778631)) (node (lf 26941189349391) (lf 12081004596) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551661581) (lf 1044957720103157796) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 846758097833099284) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911371) (lf 3490145) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412517) (lf 138551887888456) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728707) (lf 17181696056) (lf 1728707) (lf 1728707)) (node (lf 140753327947984) (lf 8781415882289246978086) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 954862087250813074) (lf 1597612) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 67624193466427) (lf 1117004869317623884) (lf 67624193466427) (lf 67624193466427)) (node (lf 761883) (lf 882780298319101960) (lf 761883) (lf 761883)) (node (lf 113643491687329514818043960) (lf 140753461166128) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 873778601320824964) (lf 141304224751809) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 15503581351) (lf 98966247473176) (lf 15503581351) (lf 15503581351)) (node (lf 6912860231) (lf 1004410478438940684) (lf 6912860231) (lf 6912860231)) (node (lf 9003074085041038983332) (lf 8781397854696597929998) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885804043) (lf 3506487) (lf 2885804043) (lf 2885804043)) (node (lf 61026049777679) (lf 109962840309806) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 116009885630506) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 9002947938064399990804) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175854093) (lf 3342701) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915996995733) (lf 16643981408) (lf 103915996995733) (lf 103915996995733)) (node (lf 8117540287063797563540) (lf 1044957722250641476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306044981) (lf 1153025969352065062) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 6715326495144419672198) (lf 16913031292) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 139101174472877) (lf 900825490267897902) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056403) (lf 1098953083654176776) (lf 2056403) (lf 2056403)) (node (lf 8523849851) (lf 1153025970157371442) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 864786796167675928) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455614661) (lf 1004417075643023374) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 7231970431693979353102) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797105876965343236) (lf 3195205) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176664260750) (lf 136351522422836) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131405532717199) (lf 1098994318964588586) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503584176538450182190) (lf 6936777502612443775012) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 79724190736521) (lf 3449251) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796967) (lf 7600878300367170224158) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 7674476113383164837896) (lf 1777863) (lf 1777863)) (node (lf 136905641074869) (lf 7674692304856976687146) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3959676955) (lf 13087801440) (lf 3959676955) (lf 3959676955)) (node (lf 11732412989545260630046) (lf 9372080992216517935150) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 138553297895628) (lf 8560226073697495678984) (lf 138553297895628) (lf 138553297895628)) (node (lf 14020088513050675216444) (lf 936856480001851448) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10134610055) (lf 3178789) (lf 10134610055) (lf 10134610055)) (node (lf 103915460059277) (lf 1134990677303361560) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262142083443753096) (lf 1098994317488193556) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908965) (lf 1153011674492731412) (lf 1908965) (lf 1908965))) (node (node (lf 918828891648401540) (lf 3391829) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133602945179827) (lf 16643981370) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750395921) (lf 134155384815664) (lf 53331750395921) (lf 53331750395921)) (node (lf 9372022478413690945710) (lf 7674692301558441803812) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 105565197271092) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 1153002877594271752) (lf 5973385241) (lf 5973385241)) (node (lf 17114800375) (lf 134148203675696) (lf 17114800375) (lf 17114800375))) (node (node (lf 8191210140077751713934) (lf 113259361976336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197744829) (lf 927851487286640712) (lf 141300197744829) (lf 141300197744829)) (node (lf 106994141370981130044981282) (lf 738667308461096972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131196) (lf 9002866895261339729980) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 548875) (lf 9445881521099734106334) (lf 1153035866970128452) (lf 548875)) (node (lf 15369412773) (lf 864786795630805008) (lf 15369412773) (lf 15369412773)) (node (lf 125908377215173) (lf 1071979315988381704) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 7010609501709550452748) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731907717) (lf 3244337) (lf 9731907717) (lf 9731907717)) (node (lf 61026184060967) (lf 13423181896) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724082885) (lf 1099000915631702052) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846250155) (lf 1062930883168108564) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955783) (lf 3342691) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325524332597) (lf 13690994764) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135043605) (lf 1062972120223285308) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 140748628820006) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080579607) (lf 1597498) (lf 2080579607) (lf 2080579607)) (node (lf 94902964506261946789871642) (lf 7600869301964008489006) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007691) (lf 140746615554056) (lf 1007691) (lf 1007691)) (node (lf 136905775554793) (lf 1062947375842525234) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 109961363914776) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503843527) (lf 1098994316951322636) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 855761998687109134) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403029131) (lf 3227961) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 11677728814) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 950362886877184042) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 1153055654958497812) (lf 16980484301) (lf 16980484301))) (node (node (lf 44531361898505) (lf 3285391) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573461) (lf 139654620758136) (lf 134702322573461) (lf 134702322573461)) (node (lf 729171) (lf 1044957723055947856) (lf 729171) (lf 729171)) (node (lf 112434528969722038816768052) (lf 1153051258119880742) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 31337759285257) (lf 878301993499017246) (lf 31337759285257) (lf 31337759285257)) (node (lf 138551150149804) (lf 7600959373956556062766) (lf 138551150149804) (lf 138551150149804)) (node (lf 2056347) (lf 7674692286165279014920) (lf 2056347) (lf 2056347)) (node (lf 8523833403) (lf 9003083062545895768114) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221798021) (lf 3162383) (lf 13221798021) (lf 13221798021)) (node (lf 10994736881380117200906) (lf 105563317288984) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311039013061) (lf 140752454795278) (lf 119311039013061) (lf 119311039013061)) (node (lf 1621353597059760200) (lf 8781496933888400261134) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95117487743115) (lf 3342661) (lf 95117487743115) (lf 95117487743115)) (node (lf 167129056133136) (lf 12886392886) (lf 167129056133136) (lf 167129056133136)) (node (lf 8781650092566125297806) (lf 140748897640490) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718443) (lf 8560090981101837107236) (lf 17114718443) (lf 17114718443))) (node (node (lf 79724123619464) (lf 3375485) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508519) (lf 1144001175226892318) (lf 65424767508519) (lf 65424767508519)) (node (lf 2023635) (lf 6051171642093026263048) (lf 2023635) (lf 2023635)) (node (lf 134705544077493) (lf 1153024870108856362) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 86871821664394) (lf 1144052856904466556) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691307167) (lf 1116998272784728116) (lf 106115691307167) (lf 106115691307167)) (node (lf 1040479) (lf 1153035862943596552) (lf 1040479) (lf 1040479)) (node (lf 141304224768245) (lf 1062963868517138488) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 100066161770526) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893214411) (lf 1004396186398179364) (lf 13893214411) (lf 13893214411)) (node (lf 2040041) (lf 9002776801278559600660) (lf 2040041) (lf 2040041))) (node (node (lf 43433863553039) (lf 3359063) (lf 43433863553039) (lf 43433863553039)) (node (lf 1089971177462849682) (lf 13691781196) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 114912858316945) (lf 950362887414054962) (lf 114912858316945) (lf 114912858316945)) (node (lf 17248936169) (lf 1153024869706203172) (lf 17248936169) (lf 17248936169))) (node (node (lf 10182836929063844724740) (lf 900827137522073616) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107986125593821334) (lf 98967590010932) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901705) (lf 6936714436824497684488) (lf 8120901705) (lf 8120901705)) (node (lf 16577880247) (lf 936852081955274800) (lf 16577880247) (lf 16577880247))) (node (node (lf 6509764625) (lf 138548129792016) (lf 6509764625) (lf 6509764625)) (node (lf 140750441922748) (lf 1117009263874277460) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876163) (lf 1153014972490792972) (lf 1876163) (lf 1876163)) (node (lf 9445872510601273245884) (lf 8707746011679214305340) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1204357) (lf 9408965512754617893054) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 810727104206766096) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 1004392886252634124) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 1153049057351761932) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268844169) (lf 3195187) (lf 10268844169) (lf 10268844169)) (node (lf 34637770743847) (lf 1409120) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306155323589) (lf 1004396186532397094) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845590604) (lf 7674692292762348781588) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7600770206283894702214) (lf 3260777) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538661720085) (lf 116562057658446) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771141) (lf 140750105600060) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880243) (lf 846767993437749286) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671562903) (lf 13423370312) (lf 10671562903) (lf 10671562903)) (node (lf 94905178115550791936065562) (lf 7379517380278345973806) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1827037) (lf 1153019370268934152) (lf 1827037) (lf 1827037)) (node (lf 141303956185305) (lf 7010609522600271380530) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 15637733513) (lf 10201333784) (lf 15637733513) (lf 15637733513)) (node (lf 1646665) (lf 1004392886386851854) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 8781451897892126474254) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3440955) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 100067638165556) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556239) (lf 1004410480452206634) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127590573) (lf 9002776810074652622884) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175837705) (lf 3391859) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322458773) (lf 6715398556030482104350) (lf 134702322458773) (lf 134702322458773)) (node (lf 680007) (lf 1071986468652433516) (lf 680007) (lf 680007)) (node (lf 139104664576213) (lf 8781451913285289263146) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119307280490633) (lf 1116999920575774750) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823216705591) (lf 7600977388355065577518) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 1153024867827154952) (lf 6510321741) (lf 6510321741)) (node (lf 16980599019) (lf 1044938474622779448) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 2617319431) (lf 2617319431)) (node (lf 95669055742090) (lf 954868684320047128) (lf 95669055742090) (lf 95669055742090)) (node (lf 119310502109321) (lf 1004396185324437524) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712016103) (lf 1153035863346249742) (lf 16712016103) (lf 16712016103))) (node (node (lf 112709673787525) (lf 3375437) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 122608297689136) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 1153019372147982372) (lf 16040911055) (lf 16040911055))) (node (node (lf 114358941221000) (lf 3506557) (lf 114358941221000) (lf 114358941221000)) (node (lf 93696104730989123407855654) (lf 9371873817837565493278) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826967) (lf 7010402333927667777544) (lf 1826967) (lf 1826967)) (node (lf 9150688575524852891828) (lf 846774590507466800) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 4228112399) (lf 11543904272) (lf 4228112399) (lf 4228112399)) (node (lf 140200551833775) (lf 105565330554934) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826975) (lf 7010402336126691033100) (lf 1826975) (lf 1826975)) (node (lf 141304224719085) (lf 1099008059235991608) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9739988966106397196292) (lf 3227943) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062952877763674276) (lf 112160789856286) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13893197963) (lf 116009483042852) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 846758097833033748) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387275) (lf 3391835) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538930286643) (lf 16644571256) (lf 33538930286643) (lf 33538930286643)) (node (lf 14027432137) (lf 1098994319501459506) (lf 14027432137) (lf 14027432137)) (node (lf 15906709713) (lf 1153029267752779812) (lf 15906709713) (lf 15906709713))) (node (node (lf 117108257235091) (lf 107213927677976) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279136281) (lf 12886310970) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564368537) (lf 747672308692598792) (lf 14564368537) (lf 14564368537)) (node (lf 9372063017957968363702) (lf 140750105313328) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 352291) (lf 864777999537651728) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 1004392885984198664) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 936825693676109836) (lf 1990891) (lf 1990891)) (node (lf 14093884496544902529118) (lf 8707800054874742849596) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1597575) (lf 17249067257) (lf 1597575) (lf 1597575)) (node (lf 10847144912192639614982) (lf 1116998270368808976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 122604942131212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 6936714440123032567822) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379382255801213173892) (lf 3506485) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61027123585067) (lf 98967723868206) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306960629957) (lf 1004417077253636134) (lf 130306960629957) (lf 130306960629957)) (node (lf 1639378441399468108) (lf 8781505944386189901844) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 7600842271574514024582) (lf 3195245) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 93089501971846011145191444) (lf 14227865684) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 1044957721847988286) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306159669) (lf 8560136018197622521894) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12282159251) (lf 786467) (lf 12282159251) (lf 12282159251)) (node (lf 1423205656064114740) (lf 9371765740242601426990) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1810587) (lf 936823494652919816) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933528) (lf 1153024870645727282) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 10000343173) (lf 3227913) (lf 10000343173) (lf 10000343173)) (node (lf 127554490237064) (lf 864778000074522648) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729796874249) (lf 122605076348942) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 936826793187803150) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3277117) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 112162266251316) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 1062965521945559082) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 846766893926055972) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 3252619) (lf 3288473609) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 6715425577628246376478) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 974871) (lf 630578717843881992) (lf 974871) (lf 974871)) (node (lf 139104933028053) (lf 1071950177184972842) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 972861642219094152) (lf 107214464090164) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638307647519) (lf 9150512897748741242926) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389369933) (lf 8781505937789120135176) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 140750105313336) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 9597689991) (lf 9597689991)) (node (lf 128654538793098) (lf 1144019868669952024) (lf 128654538793098) (lf 128654538793098)) (node (lf 7969930299079227113608) (lf 950362885400789012) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16712016103) (lf 7010501419716539875348) (lf 16712016103) (lf 16712016103))) (node (node (lf 918813498284261508) (lf 3440975) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 63225878454323) (lf 139650191573046) (lf 63225878454323) (lf 63225878454323)) (node (lf 44535523123217) (lf 122609505796144) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040714415) (lf 1071946878650089508) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 95669055127598) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002143725928598) (lf 6567707497755597504520) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523817079) (lf 103358120001584) (lf 8523817079) (lf 8523817079))) (node (node (lf 999886538786652302) (lf 9664151568) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1144019871287656622) (lf 9371873831031705026614) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 942181) (lf 666609714423037964) (lf 942181) (lf 942181)) (node (lf 139104664527037) (lf 7674701321951836094524) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9740205143287027277828) (lf 3162411) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1062952877763625100) (lf 136350046027806) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162629) (lf 1004407181514620964) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 7010564470111323176980) (lf 7449960491) (lf 7449960491))) (node (node (lf 113809185431687) (lf 3375457) (lf 113809185431687) (lf 113809185431687)) (node (lf 33538661834789) (lf 113263120072776) (lf 33538661834789) (lf 33538661834789)) (node (lf 941365585509941392) (lf 122608297689144) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140753462198504) (lf 9003074047650059616292) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 117110136316053) (lf 900827138058944536) (lf 117110136316053) (lf 117110136316053)) (node (lf 1405189058262908952) (lf 927851485944463432) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1117012018828214424) (lf 7674611221371986198536) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 66527500640313) (lf 1044949469739221040) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1315106070263537698) (lf 94567664140304) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 46734412161093) (lf 122604673695752) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 801717703244398604) (lf 1876069) (lf 1876069)) (node (lf 115457101795695841518534718) (lf 8781695117560772362300) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 90119) (lf 140204578889919) (lf 1153052359107919932) (lf 90119)) (node (lf 11611185285) (lf 6641611572038928285712) (lf 11611185285) (lf 11611185285)) (node (lf 117111747322053) (lf 1004417075240370184) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 1062926485121597452) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370119) (lf 3457327) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026184060971) (lf 12215222326) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947140) (lf 1062972118612672548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 855765297222058004) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955787) (lf 3514795) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412501) (lf 139651399532616) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 950367286131720252) (lf 1990867) (lf 1990867)) (node (lf 1990771) (lf 1153014974235623462) (lf 1990771) (lf 1990771))) (node (node (lf 7822230218758660702340) (lf 13087653934) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33539064487979) (lf 113261241172046) (lf 33539064487979) (lf 33539064487979)) (node (lf 680011) (lf 936823494652854280) (lf 680011) (lf 680011)) (node (lf 13872496543862660726840) (lf 140753863868464) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1089541) (lf 17249050817) (lf 1089541) (lf 1089541)) (node (lf 12282290311) (lf 100065759117336) (lf 12282290311) (lf 12282290311)) (node (lf 13893181639) (lf 1004417075508805644) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 6936741461720796839950) (lf 1892455) (lf 1892455))) (node (node (lf 2885902347) (lf 3522871) (lf 2885902347) (lf 2885902347)) (node (lf 61027123585039) (lf 112161863598126) (lf 61027123585039) (lf 61027123585039)) (node (lf 8707800064226900869260) (lf 122606955397162) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 1153035863748902932) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898509) (lf 3162479) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859460787) (lf 16912449632) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002018649834406036) (lf 1062972120760156228) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528305913909) (lf 1153029267886997542) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1253401) (lf 17047249022) (lf 1253401) (lf 1253401)) (node (lf 139100905971885) (lf 927847088032170030) (lf 139100905971885) (lf 139100905971885)) (node (lf 1728667) (lf 140746615619592) (lf 1728667) (lf 1728667)) (node (lf 8389615675) (lf 9002893911361545863218) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 864790094702608408) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128106595147973) (lf 1044957718626762766) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 7674692289463813898254) (lf 1908841) (lf 1908841))) (node (node (lf 1207006482650996746) (lf 3227973) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1071961176664227982) (lf 138550545711156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405532684431) (lf 1099000916034355242) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503516619794991923246) (lf 7010564478907416199204) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 114908697059469) (lf 3506553) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638441930791) (lf 105563719942174) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023641) (lf 8559919828922833928200) (lf 2023641) (lf 2023641)) (node (lf 139104664461525) (lf 8560136020396645777450) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3959644171) (lf 136352529645688) (lf 3959644171) (lf 3959644171)) (node (lf 106115691372719) (lf 864791196093300788) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 8707800026287440527368) (lf 1826911) (lf 1826911)) (node (lf 14020088513050138345532) (lf 1062957271447273528) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884139) (lf 11544018974) (lf 130304812884139) (lf 130304812884139)) (node (lf 1663051) (lf 140751649538068) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 747678905762365460) (lf 16712016101) (lf 16712016101))) (node (node (lf 1171471) (lf 3424597) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 16912449594) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750363153) (lf 17181696048) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040960233) (lf 8707709969688055742500) (lf 16040960233) (lf 16040960233))) (node (node (lf 7748434236364146507923) (lf 13087408144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 900818893063913524) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288969) (lf 738665108900970504) (lf 6510288969) (lf 6510288969)) (node (lf 16712130791) (lf 17180327984) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080579601) (lf 116557896908816) (lf 2080579601) (lf 2080579601)) (node (lf 12953567420) (lf 109964048465992) (lf 12953567420) (lf 12953567420)) (node (lf 1892581) (lf 7231862344203410636812) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345000124) (lf 1153025970828460092) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445881521099733975230) (lf 1153051260133146692) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 7600842263873569800208) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 1004380791624548364) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 7674692288364302270476) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499205) (lf 3309873) (lf 110510650499205) (lf 110510650499205)) (node (lf 34637904994319) (lf 13691617356) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082829) (lf 140751649669156) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772246187) (lf 1098959680723943444) (lf 15772246187) (lf 15772246187))) (node (node (lf 113811198697607) (lf 3178857) (lf 113811198697607) (lf 113811198697607)) (node (lf 31339638464533) (lf 136353133035596) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 1098994320172548156) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 801731996895559718) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691192343) (lf 1572899) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665770) (lf 9297969756748374245422) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 614427) (lf 801715504221143048) (lf 614427) (lf 614427)) (node (lf 141303956300009) (lf 1071954575231483954) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 112160387203096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893165191) (lf 1099000914021089292) (lf 13893165191) (lf 13893165191)) (node (lf 7986798631) (lf 936826793187737614) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 3277113) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 136351119769646) (lf 131403384971431) (lf 131403384971431)) (node (lf 1695823) (lf 950363986388828202) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 6567788577942053109796) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473615) (lf 3342703) (lf 3288473615) (lf 3288473615)) (node (lf 103915996881045) (lf 139654889193596) (lf 103915996881045) (lf 103915996881045)) (node (lf 729159) (lf 1071979320820219984) (lf 729159) (lf 729159)) (node (lf 139104933028083) (lf 846770192460939306) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3825410057) (lf 86865915363358) (lf 3825410057) (lf 3825410057)) (node (lf 1564735) (lf 7822320302841473335342) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 8560136001704948105224) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8255266875) (lf 1153055656971763762) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 7231862348606289805445) (lf 3293455) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218878664843) (lf 900825488791502872) (lf 96218878664843) (lf 96218878664843)) (node (lf 128107132035269) (lf 950349691261059092) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757368004680) (lf 9002857862773317533710) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112709673787531) (lf 3375433) (lf 112709673787531) (lf 112709673787531)) (node (lf 167129056133136) (lf 109963377180726) (lf 167129056133136) (lf 167129056133136)) (node (lf 8781650092566125265038) (lf 122607492284464) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 8707664933691781955620) (lf 16040943823) (lf 16040943823))) (node (node (lf 936828446616682632) (lf 3391869) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 34638307680295) (lf 927847086958428190) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728663) (lf 639585917098639368) (lf 1728663) (lf 1728663)) (node (lf 9298276040563618513108) (lf 1153049059365027882) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1302559) (lf 83572547584016) (lf 1302559) (lf 1302559)) (node (lf 140200686117039) (lf 9150503893848021368884) (lf 140200686117039) (lf 140200686117039)) (node (lf 778271) (lf 639588116121894924) (lf 778271) (lf 778271)) (node (lf 141304224768189) (lf 1098992666072973368) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 7305658333200028598407) (lf 3326245) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 10603675678) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 122606552743972) (lf 15772262603) (lf 15772262603)) (node (lf 1908937) (lf 1153014973027663892) (lf 1908937) (lf 1908937))) (node (node (lf 43433863667727) (lf 3408215) (lf 43433863667727) (lf 43433863667727)) (node (lf 133052988022930) (lf 13825998926) (lf 133052988022930) (lf 133052988022930)) (node (lf 14027448521) (lf 855781791305809970) (lf 14027448521) (lf 14027448521)) (node (lf 16040927441) (lf 7674701308757696561188) (lf 16040927441) (lf 16040927441))) (node (node (lf 83418980840614172431630340) (lf 107212048171024) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107989974220062870) (lf 1116991675178090548) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901657) (lf 7674584199774221926408) (lf 8120901657) (lf 8120901657)) (node (lf 17114783975) (lf 1044938474622779440) (lf 17114783975) (lf 17114783975))) (node (node (lf 158331687862288) (lf 139647641436176) (lf 158331687862288) (lf 158331687862288)) (node (lf 17181450430) (lf 14965956656) (lf 17181450430) (lf 17181450430)) (node (lf 1925351) (lf 76969572433932) (lf 1925351) (lf 1925351)) (node (lf 2089087) (lf 8781532987974186729532) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 141304359002361) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 864791193677381648) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7822338331541218279556) (lf 1004393985764278284) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 1153051256375050252) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187435657) (lf 3227955) (lf 110511187435657) (lf 110511187435657)) (node (lf 25841409253391) (lf 16644407416) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 122606686961702) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639378441399517284) (lf 8707709960891962720276) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7600842263877932630150) (lf 3309929) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299813) (lf 13825212494) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311307415701) (lf 140752455172156) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846315699) (lf 140748628885542) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893319) (lf 13691805772) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124557991190806554) (lf 7600878309163263246382) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810643) (lf 846751500763332616) (lf 1810643) (lf 1810643)) (node (lf 9445854497302812360920) (lf 8707709977384637136946) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 15637717129) (lf 136349643374616) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874309) (lf 1004393985898496014) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 9002812826777043746830) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3506491) (lf 13624270987) (lf 13624270987)) (node (lf 105015105872015) (lf 12080070708) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197523471) (lf 950373881993625642) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307497500845) (lf 1153014974101405732) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361882121) (lf 3424627) (lf 44531361882121) (lf 44531361882121)) (node (lf 846776247694688404) (lf 783713200473751582) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 974931) (lf 1099008065611399276) (lf 974931) (lf 974931)) (node (lf 139104664576181) (lf 9002812842170206535722) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84122707067016) (lf 1135014319085289502) (lf 84122707067016) (lf 84122707067016)) (node (lf 34638576082975) (lf 918829987938271278) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389402717) (lf 7674701293364533772296) (lf 8389402717) (lf 8389402717)) (node (lf 17114816755) (lf 1062952873400696888) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 2617368583) (lf 2617368583)) (node (lf 128654538801323) (lf 105563317600280) (lf 128654538801323) (lf 128654538801323)) (node (lf 128106595131529) (lf 122605479002132) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 6567779561946705330196) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552868493) (lf 3391821) (lf 112711552868493) (lf 112711552868493)) (node (lf 32439284441139) (lf 12214599734) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750412365) (lf 116011630624816) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911023) (lf 846766893926121508) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 810743601981456430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023623) (lf 7674485120582419595272) (lf 2023623) (lf 2023623)) (node (lf 9298262528114529304756) (lf 1071954575231434800) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 86441664369572064459407374) (lf 95667175669776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551833759) (lf 105565330866230) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 7674485122781442850828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224719037) (lf 140753326932024) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9740205138888510980100) (lf 3260711) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062944631225090188) (lf 113260301500446) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8634004080183119200394) (lf 122606552809508) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255283307) (lf 1098959680723877908) (lf 8255283307) (lf 8255283307))) (node (node (lf 113809185431691) (lf 3440987) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339638579237) (lf 16913006716) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724066449) (lf 1099000916571226162) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248919761) (lf 9002947946860493013028) (lf 17248919761) (lf 17248919761))) (node (node (lf 117110136283283) (lf 878300893584719896) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279119897) (lf 11543511098) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711885001) (lf 6936723444023752441864) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 936856480001851440) (lf 2039929) (lf 2039929))) (node (node (lf 417827) (lf 783720902826508304) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 1004393985495842824) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1044912086343614476) (lf 1925315) (lf 1925315)) (node (lf 14093884496544902398014) (lf 8781587031169715273788) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1204363) (lf 141304358969537) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 86871619387416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 950357387305697292) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 9002749776382260445198) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3359031) (lf 1138699) (lf 1138699)) (node (lf 61026049810447) (lf 100067235512366) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793800333) (lf 1044957720237375526) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484331) (lf 1153025968144105492) (lf 16980484331) (lf 16980484331))) (node (node (lf 1187857) (lf 3244397) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 136353669906516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206549) (lf 1062972120357503038) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867109) (lf 8707709970787567370278) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10671546503) (lf 786499) (lf 10671546503) (lf 10671546503)) (node (lf 173731159187508) (lf 105564793684014) (lf 173731159187508) (lf 173731159187508)) (node (lf 1827019) (lf 1044909887320424456) (lf 1827019) (lf 1827019)) (node (lf 1153058410315186392) (lf 7674701316454277955634) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 11074084997) (lf 3293449) (lf 11074084997) (lf 11074084997)) (node (lf 15570616456) (lf 819749700382408728) (lf 15570616456) (lf 15570616456)) (node (lf 99135754527527676485877828) (lf 1004407180038225934) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 1071934784022183950) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3162431) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 113261777895476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929432590) (lf 1062972119015325738) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 61030076637231) (lf 1098968476816900132) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5435957257) (lf 3375481) (lf 5435957257) (lf 5435957257)) (node (lf 1098981675319459988) (lf 9150395795362336374814) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 103367511432038938879508502) (lf 630578718380752904) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104933028021) (lf 1098971775351849002) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118757524684936) (lf 107215270101046) (lf 118757524684936) (lf 118757524684936)) (node (lf 69823216672815) (lf 9371873826633658515502) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832804045) (lf 1153025967338799112) (lf 14832804045) (lf 14832804045)) (node (lf 68727329366077) (lf 1071961172301299768) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10134560903) (lf 3522847) (lf 10134560903) (lf 10134560903)) (node (lf 103915460059301) (lf 954846690329395224) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560226109437932765320) (lf 950367283447365652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257865) (lf 7231862348601457147924) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046280383705464964) (lf 3457359) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 92487031301390908245950482) (lf 1572922) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412305) (lf 127558314950704) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203773485263) (lf 1098968476816965668) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 1116988376643207214) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 666607515399782408) (lf 6510288981) (lf 6510288981)) (node (lf 8121147447) (lf 104457765847088) (lf 8121147447) (lf 8121147447))) (node (node (lf 999903581552459926) (lf 12886081552) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1144019871287656606) (lf 12885688378) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 827459) (lf 7231790286609372577804) (lf 827459) (lf 827459)) (node (lf 139104664395965) (lf 8560145037491505184828) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 84122371432583) (lf 3195179) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 138549069316126) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1004410480049553444) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 8707664924895688933396) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938927759) (lf 3408225) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538661834773) (lf 116561655005256) (lf 33538661834773) (lf 33538661834773)) (node (lf 696403) (lf 134154579509304) (lf 696403) (lf 696403)) (node (lf 130857723298000) (lf 1153051257985663012) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 117110136283269) (lf 954870333587488792) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638710399027) (lf 109962706288712) (lf 34638710399027) (lf 34638710399027)) (node (lf 761939) (lf 74770549178376) (lf 761939) (lf 761939)) (node (lf 13872496543863466164312) (lf 140751447654448) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1315106069256880132) (lf 105564660170768) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 55530505183301) (lf 74772361183240) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315726437) (lf 9002812825677532119052) (lf 7315726437) (lf 7315726437)) (node (lf 141304358985975) (lf 1153049060572987452) (lf 141304358985975) (lf 141304358985975)))))))
set_option maxRecDepth 524288 in
private def p34511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e2400c80b51aae438c0a781251af2281c509828f20de36dc11782d306820f2444689f3106622b450a81e906f12e261318b891af208cc4b4902b0dfd2e264b48d9d04be36b413182050412085411f902b03e6361c6e389251b9218b414682cb171222243368701105a209c4388b8f04321efc1a28dcb213a36424b4cd871b3a09fc4b482ad056235e46db90e58596429c86d496984fe361c6ce82611a8a081413189251aae053c092896905922224416887121ba35e411982af0dfd437613f90db00ae36dc86e821aa0b7004c057905aa1c7418c1308d45124a361c6ab814f024a0a2c50348bb927a22ea831c9251b0e418c5ab50e1a11a370286fc1f304fe086410d834f00ae36dc1588d56a1bb18b41598dc8a1b709fc0f983470432085c31680571b920ad46ab50d98d1a16ba86bc93d123d0b4685382d0a1ab0fd420ec4a10839434e024832f0425434624e84910b5d433e416889305bd43364a48892a19720141ee47ed8b5212a23f2c7e50b361fb285dc3f5083924ee036855c91932324496893aa17311e406e50b58d2e42c616590ada1462472852c8452147252c445509784fe361c146828b210b37246ab9073816a40aa837c27f1b0e17bc31f825d1b9202d41498d56a0db006c0c4492585e624946ce90b51b2241b46e58313215924964928d9c980b1c8c8134925980a364417989251b8e09b48394925980a364417989251b960c4c8428d60924b24946be8c051b22428c6d6826b1a8a028c33d906f05e6361c38882eb2156301e863824a980b367417d8dcb05f235848378925212e0b5c6be83871b5a09ac6a280a304da371c33d838b1b6e081c10482f31b0e301460390bb214a08cc6e285ff0d32246c416887d049609fc14282871aae3724033863f0d6a0d8c1b290b121721d543ab87d70f3e15ec0c550b9980a301c2fa87050fae20143ac86e50f26131e263855ca14b35f433d8d792092092c43e887f105a20c448d88730432176434c492584be36b485190b91b2120de41b8924a14742940b090a2a14b0bcc85250bd929221c2837c2f303ea07dc6be8d911b3a41bc12f90739b5a0c2c1868d6120e6372a837c1f71b220bcc83790ad9ac201240b090aca147428c6b050b78c0e0fcc0198485080a1cac34d50979b0e425c6c890bd1b3a42dc85a8d7d21934264863c87d105a431644482caa187246c34c50c182720312835c6e91b9921d64198874a0b7084c3118dc10c3a371c6c38d45094e1214835905a921b179441b890ca17f011410950b585e60be417d8d61216a372a85ed0971b220bcc85c8d7d209208cc6ce8dc505ea0be417d8dad1ac2372c0248621042609ac1368d451b8e028c2ff867b049a21f4416891b0d3242ee23c84852086370285ccd9d216f0bcc17a82f905f636b46b08dcb04be42d602490b38c42084a858c5190a42157422f90af87ee01a4263863d086542b610985eb05dd1a0e33d82488d031a0434185aea15735f48558d86a12f425c6b082f3210942ae824828306be36da842c16105d201248425083a1060622852d071214942a616590a790e2252444450a59b960c346ce5097a12e35f4837825f1b5a428e1858d9ca0df0bcc83750a191120b3284fc6210e22084c00a82eca13b1c443a85097a12e42746ce5099a13209246a2867b04de371a84ec20905e60c2c1898dad1b9609ac13687111a8a371c051867b049a21f4416890f123642741198dc50bfe1a5c34c87bd08f212143a88dc10eee423421a8650a13b08fc6e6909b8fae1e443a850979b3a0c4c84b8dcaa133028c123509785e641b284ac94b10fd424e1c0838b1b220c8c6d648a9929222a2848d0871085423e191905ea11b0fd402686230831422e285850d1b8242261fa804d0c46106a843c94910f922564a58894a10b06240c09083833212b62ba81be894f12b42cc84a6a10311c4254507f8d360324491884991f6212283ec84720f724f44635079923e41de49e8868a0eb182c101c035040541ce0b090718e220bba837cd9d05f20c4c6c88dcb20db188438882ef002a084a835c0b50c8e084c2f4861d04b241a615a86fea0cf210c06450658c3a1bfa831c28b051a355c6e480b520c31a2c12c505f85d20bac00a85eb04254176314864aa0b735146ab814f024a280a82cc1f500ae0a5c10d485592b6215208dc61b0fc5046608c80190235415e388832b0ea9415602a862b0435414e05d85aea0a31c44309874ea09f02d4826c68504b9412e31f867f0dc941266bc8d87050235f266cc5d1205d114e22984470ab9335e66c8cd70ab930866108c230ab9411e81181e5208b072c0124465885210ac117445f88ca151422f504387ea148430f841ca0831a2434385aea07f15e40de503d8af206fa81dc8ff0ca7254447246518ca6176432840bd839602f281cc95111fd40de2348488a06b11d426848078ba6157440385aea06705f40de50318ba2109c23684e9099540be21384cea05b11b4251502b8d160972814c77107c107062bd81be836f07042a481b6a04f19ec34b50258c5219f43635023833607240f246b5857608ba351c6a30d6617ea352c6a50d6a17ea810c2d706ad407e2ab8547013611825ecc56f06ea1e0a5e6ca5917b20dc45e6501d815a02c42d7501b8bd20124109429d83ea0a741c08248a0330584176501783e207fa80ac04301b9) (ReplayFast.packedGroup 6 0x25244a5886510fe07f42ed8b8ea0bf07f449281fb0c16372c20e8dc69b9b01942ae48bd925a22f2603c161065a41c25c7c0a5052e092a5bcc2990c5a425a5bbc5770ce21e725bac3f3090a10125b2d08710c9232e47d88ca96c742f44324b618852118a5afc1e915852d660b080430301127e24f85ae96af19ec34d4b338c6a17ea520c42b0049100e1f9850d0805224e14280a5112527f62f785f5045e006c178429d8cfa0a724fcc86721460b2a4b4c019003e08bc2f882f0927300346b78027007200d46e08d610a4205840c4441d8c3200346b78027007200d40188dc11ac235141fa8521083924960f8860d062e07f248ac6750d2d22a605081250181224e0f88246906715c42ae4831809614840c4482d801a35bc327c2f71b390cd60259042801b361c4198d7d03ea003419a864f1b5a20b46db8381219120b66c389690c9e36b419a800d040a08cc6e288331afa20c46a2826f1b8e19ec2ff90b505961efc4448dcb105a21f45c78d9106be20d638882ea9063361c19a88331afa028c8638335001a08144b488331afa07d45c7824b1b2219f41af82e905d6372400d85f10f430ae4117464f866a00344198d7d03ea361c136826b1b8e351433d80a3180d0cd60068969046637146ce88331afa249459983412156364419a8387048a36b4136826b1b8e35142ff864f06f622ac4578831106a247448a86990ca211e4242843521c1193e4198d7d166642ac6c88335070e36b46c382871b920a0c6db8969046637146ce87770ef6372c6e687d707ca20144154335801a08144928ab6801b20cc6be800d0cfa372433d906b1b8d00364b482331b8a00343148dc90c9e36b44fe833514820cac5b18db68c9f25a41198dc5001a18a46e488331afa07d44928d870c9e1e845ab82bb1aae029460347a18c9e20cc6be8d8705062d946db464f801a178c2ec8969046637146ce88331afa07d44928323065e0cc46c88d611b96056c3bd864f16660d0416f8893105a243c49c8b790ca1193e4b48d9d046637141988dcb0ef60c8c6c8800d0c5237243278db705722d7c3cc83e516b11e663cc85470f41193e6ce88331afa07d44929093068609241bd88a910f900364198d7d1b0e2dd46d6864f1b6e0a0c4fc8323001a36424fcc9691b3a361c3278db7106635f4141892516ae08845b0834320be3642327cb751b5a25a45bb8d9113f22ccc1a08b65106635f40fa8925065e0cc46b08dcb02b61c24867864e96cb24945b283e51b9927e64b48b751b5a2ddc6c88233124a00345ab82b7057227e40229065042500364b482331b8a20cc6be81f5065e0cc46b08dcb0e121804327882d10fa2424125800d0bc9193e4b48d9d046637143bd8601124a243c49c864f16f31cb421a908a96ef0d7c8474b7592d208cc6e28d9d1b0e27f419a832b1b9618043bd8a411b6e0d7c59982cb0c962234489c93d12252d8e4b4835f166636741198dc51b961dec15c863f16b22d7c117801b05e21c544148798966725a44198d7d2132361a520c9fd106635f46c382832126290219ac9fd1b0e20cc6be8d91070e290414183351b6d29066c388331afa07d484f433592d208cc6e28d9d106635f46c3827f050e0a146e48d570c7e019c1178b7507922ccc835870510522de45bb877b03d2372c5208335036d27f64198d7d124a27f46c8838716c527f66c388331afa07d44fe8db705060e0484fd0c7049127f64b488331afa24946c389fd06be426614382851b92355c35ac63f00ce1ad25c7c8331afa07d484c8b8f070e028c6d6826b1a8927f64fe8b64a12f07d4438887d0436001c12549fd96ae0f1c82f4969a13e20cc8248d791afa07d484b8dc90cfa27f410d8007049621f4416888912d1438e16490a5018121164a5884492d320cc8248968a1b717d4175509f9af218b46e49097847e41be3768dcca0c7079c1bc505b9b920af46ab4b8f906635f40fa909904960e1c33d8dad04da371a5c4c88110ea416250ac139059127fe10c89fd90e220b444489698596361a419c8331b0e27f46db89691af20aac4ff80af016a35140a78d57024a27dc1498dc9140b1a2c12b49ff93fa36dc4b48d79055628124b4c969106636746c389ff068a3644191832b1b5a425c6e58a1504b619cc3428dc70c0e1efc85a4a159b3a27fc1a28d91212e0d040f988331b0e007c05780b505e235146ab85f5024a095c16490a721b927fe4fe8db71066361c50a80af016a35140a78d57024a0a2c4fb89ff078e27ea50ac1f313fa36dc6ce8d87140a09fc1588d5721524372502c83304a927f650a882d10e220cc6ce8d87171202bc05a8d45029e355c092828f13ee27fc86d89fd1af208cc11082af0e0627ec41083b514092e2650a882d10e22e24419825a971336746c386850d16372437f8291046635e40f983470c5a086250ac889142a361c05780b51a8a355c1478b6f824a0b2250ac8891b0e28543458dc905220b2a50ac8891066361c12c8a0784fe0b2a4b4c83312d2281c30b8213008a27e41588a151b6d27e66a289251b0e355c0a7812513f1285650382331af225a413f8d9d21ca361a503c969106636744928dc5047e0aac11082af1b6e2d841a18b651b22427c3818dcb10521dec5b749699066418c6bc82331b8a25a412c868513e71a2c37f4969a0b620ce6ce89251b0e09841028d4512d2)) (q (ReplayFast.packedGroup 6 0x15e404b815502a602ac0718047008611742ac81b891d7241c47548db92b6236a8b0c79721da35828aec5d322b943ee28190faa2bf14cc298835a8a47140c291482d8a0620b28aec8190db6204218ec95111320c728adc5c30d5a1f8a8acc7670caa1e5a87dc73d21f5455e4118700a20f140c2e09106a2a306542ea81dd037e06ec0799150a2ab208c6e551538b861fa28a8c1732251453e2778cd8910f24c4443514d8d5a170c3f5514b8e7217ea8a4c503220d253e3c1836986d2253a8a3d12b0f0545168a1833b0e721d342fd514382fe05dc012514188da16ba89fc5ab095544f61448e2286d325444a0436786ce156c1b4513b8f4e1c8c89cc39b0f8944de41083eaa2171dc48855135833244ce2ba81baa217174c40d910aa26313fc3908512a25f15d4873506b8b3a1654835512d812e40f2895c653128144a6045807f0049449e41383f0a24b1c9c3c15123837e06ec01e90fc9b6f1d746db5121838a447e1ab911d8722228488dc9511165446627f83fd0a1d445e3d28dc8913f256c44f46e18dc2444288ad039127d444e21088ed92b623b429f51118ed61dbc2fd510f85aa0d5a293c5750a4d44364b088df9262237a885c7b1101d40863af8373204144261d183f0a20f05f42935105a03a0092881c7b30fcd440627984cea1ff19842fd869f0f6a1f8a87ec5d5079243f402e81e2a1fb17541e4906f105e072401250fb8b82149a87cc1730049217e461885ea1ef0d5c451c945114543d64808853928a214a879c7670ec617ea878c5d307a2203c2d681dea1df1ee43db85faa1db141c3db8718a1d70a7c7b950e98202132a873c5030b7e149a872c5030a4d148e2038522a1c3140c2914905920e241286fc16105d143762e983d90db6204a6b0c6611ac1433e39987430bf5432640f83d107d5428e36686d30bf5423e2bd81baa10b0dc41ab506f8baa0f24835c1a103bd418e2bd8d56a0c3072c07981dc914f230c453505b8aee4126335879e91cb35f447250438d0a096281cc95b12b1372e2e186ad0fd137262e6876107821fda6e3c42708c537164a8894e91cf239c3e2894512a50c8616b83209b832394468c95111a135e62bd8d789b6f17343d2887d0fee36464a78d7d92a225726bcc195037535be81c894e9ac31d942e986550bf61ee4366880c9aaf06640dd4d458a061d0482085fa93ff1cbc39d85fa90bb241c42e48bf920a241c4a348ab83321dc41b5487d8f4a1f12438c7650e8a21a62b9879a905f072c0ef41ff807207fa416c5bf080e1492321c2af20c1190632186410ab9193e3b8880e878b17d40b282ee85b7010c071420384a217ea007c82d05b6003c3278db704fe080c6c88d9d068621f443288671292252c45f88ab20c60f12416c203105a364216dc2db1b39177e30f85210eb10b6e6c3827f040636440068d6f05ee0b2484b887c801f080c6c8800d1ade37146c3864f1b6e080c6c8838b1afa003c1568d5705b63514092827f083b219c4a5888b05990b6e3278db7040636441c58d7d001e0ab41bf8dad001a35bc84f8d611b8e19cc30582db10d224f448f869908f209940a980e085b7361c0068d6f0c9e36dc1018d91071635f484f8dc70c160dfc6d68d610ce609fc858841c801f193c6db82031b220e2c6be827f001a35bc0f88d79069e003c6ab82b51b9218b44ff400f801a35bc6bc82031b22193c6db834f06fe36b41c58d7d04fe07c40738057058e085c345887110e625244a58865105e21f416d8d611a8a00c405081ff0bbe003a6b0c0af04ca096a5bcc1f107161a0a327c2031b2200346b781f10c9e35e415582b9056e35f46e48d5720ca220449e88691b8910761018d91001a35bc43e83051b960c0c6b081f103fe009c01c841d1b82371c82184790d31193e1018d91001a35bc32790491afa00346b7887d10fe21946ab8949057a2de46e45049840636441598dc90c5a437c438894910ca080c6c8800d1ade3716327887d801a35bc0f881fb03fa009c01c80350062182c3068dc11ac235146e38dcb0942410a101c00d1ade07c46ce908f040621944a4887110fa35e46e290851b6e41246be82b121ba355a824d0851b6e371443e8d79211e080c4328949001a35bc5bc887f20b5371643e908f0406361c6e2904913f137166e28d5710fa35e46c380b52056372414690a29b8b21f46bc908f040621944a48871001a35bc6c381f10516015c10d862d0c5637248378dc490fb423c1018865129221f40068d6f03e242146db835f20d627f44b490ab04ba355c6be90651b9241bc120506ba10a36dc847820310ca252443e800d1ade07c415582b9056e41ac6be50aba0be090284fc685015e09a412d5085a10a09fc85150859b0e423c8428d7d0506427a842d0852147423c6c3909f93f2080a84bd0a310cd42166c38291051e421282fc639212d24e63ee86190d75080e82f8dad040624e282fcd9d001a35bc184905e81cb02e42d740e181c2004c07248bb917621a284cc57b037924e60068d6f03e207f40fd860d1272372a101c00d1ade07c419383251b9635843068202a12f019c11750938ab606f2847cd9d001a35bc18783111ac2301c6e5508b8c3e1d425bcc67d16f141ae6e48d5720cb19f414f80a50495417e0068d6f03e2417a43fc057052e07c443f821b0bb217840fe8b65171d21fe0f8887110e6) (ReplayFast.packedGroup 6 0x493e20d861b095145664119158a49b0794085c10502160092925d2190fd540b6275902ca18717948615249903a1d943cf47338eca1cca923c095036d491640b87b124871d944065241812a06fa91fc76123b548f633385faa47719bc27d845f0482012c91cc6232175414619b9051067d48de2ad81be9207237c4815235832a06fa919c4d721fd48c6030823aa45f155c268522d87ae077a915c3770f0548a62d487eaa28f451c2895227808e1062912d18f0f8147e68fc8960a44712e488687f4a4432544120521f8ab6077a8f7c4ef23dd48762dd816b0e56144a90dc1a10ee20f5c1b552198b5212aa90bc2290ee6191290ac0410139484e3b883d71029484602e809ca41f006c0c0520d91be216a905d1850b5d48262ab879ea40f0f4c8ca520588de128a901c76d05ca1c62900c58d0fe947fe2fd91fd88e61b3c26451fb923a24428fcc8df097947de27f846308be107c1fd88ef0ca6143a8fac01f0301474e2f8874e833b06748e951f38f5a47c63ae87f6898b41042628476a2e30dd48b851ef884e132a8f6c471094947ae21084baa3d30264337815502a6117c02391e78156038a4a4c1a31291479681d850e91d307842ad85ad102923661fe8511090e236447451c78b661c9c8e351e38a22194c8f0c8ff0bad10fe2dc83fd087e14428efc19b004947763ae91db8f4a1fda8ecc5ab09a1475e1ee81e2a3ab01c422051d385c6059a3e4c61f08311d6638d86930f911d4e3ac85eb0ea5474680b91cfa12e0b4a8e6c4690975472e3029016a39316cc39091c78bae40ec28951c58336059a8e1c63f045d470683b9016a37f0f4c8cb51bd8ee2203a8cfc6150831465e11082c6a32b08841b751898d16096a8b9c04d0c46084a8b7c7b1101944068cf880ca1ff11a425c50fd84660db283ad0e1208f012c20c503384420d9a6b0c20d041642ea6a2c86d1092032a5c7c81d20b52dd63b4879c92b7109c22d4951807a0104292494b80c61572208c41121c125260ce802491ab121c25c88db11a9251632a90fe92871cc46a24733903a1cca49ec575232924de2db9188926b45bc8b94933834243f2498c5d5208d24be40e8d60925b0c648cb49278ba244020ffc60f03fd24562ff8914920f07cc5c748c38c122dd2341c1f50d0510060f8907485bf15d4819421783e6085a0fbc1f705bd0b860fb82e0843707cc10d421f83e6087a10cc1f30431092e0fa824a848f07d4123424d83ea0932124c1f504910fce1f98400880b0fcc20241fd83e207f225dc5cb0975144e27f85128a1f13fc28745d78b92175a3fbc5cd0fed075e2e781d68ff317343fc47f58b9a1fd23fec5cd0ff912fe2e584be8973172c25c44bd8b9612f2100c1f1040107ee0f881fa9173230c45c48f5920e23d241ec93d107922b649e88ac91ef252c47b48c592962312433c94b10cd24764a5891c91b324c446c470b928a1c2a29fc9450a7d24664a289429137251444d48f992a223e2478c95111e1235e4a888d69133254444c490992b62422479c95b11e522c64ad88b09183230449748fb91822462466c8c11199213e47d884e907f23ec41f48af925a22ba428c92d10a117964a485e492172524493484d92922132385c9370e152426499870a91f324d438545e59212179247bc90b0bc9164e47b859291eb23e42c948f391e6164a478c8f50b2514fe478853e91df23bc29f51bb8c5608760f9821ca137184c84d45238ae216fc29151b9832a077a3fdc5cd0ff52f663af8bd8a2f315ec8bc502f89de40ba8aec7b122b920be2ea882ea0cb07d483250578c42415a81ac5d12069106e1fa841a8e33141c38c41678a12059a295c5030a55149628185248a53140c294447787f211da20bc3f5082d10661fa841889971744265443387ee10ca266c5d1099913262e884c8899f174426744d18ba2134240ac5d3102920362e9880c9023174c40851b7833207020f1c5d503c507762ea81dc83bf17540ef480f8ba6203a409c5d31025442e1e5910aa1db1dac87650238baa408a8dac193037145663cd879922b21d8c87f51b38f721edc3698d61219e1e628d8c1a107a607962ea81e4a35f10a42ae51ad87fa11028d5c469090d46a623684a8a34f418401241e18baa07828d2d1150f05468e2db87a50eba46228d0c18f06b5467e3a387352145467634f9110a337156c0dd51998f4a1f14335871b0f39465e189831b1dad46560dd81bf02ea44a2830c5d520c1435e34c88c7a1ae231a8c9c0972323065481e518f91d62552468c421206e110446888d69b8306640de47338f361e7c3998d60887f370421f518d81e603e4012518b8ab2118a8c4c569129e1f128c3c17d226946163da87b30bf5460e2ce85ad0fd5234e4a288d2a3031aa434f85faa05f1b748174b8389aa2e0a8bfc7b107b245728bec787127e25664ad85cd12b21fda44bc93d112d45ee35687e49afb1eb42e683b50ec21fda459cd7d116545e63b4879ea2ef06542ea80ff02a6077403f808b22eb072482251738ba61b6440688110aae1dc41ed8103220143a62ea842709e243a28b8c75f0f0d441e2ba91068c9f17541eb864ea2df175436c8101101a155c880516d91b6233a817c5d5205d45ae06a8024a05f0444817451189fe14428b4c421088543ee2b990faa2cf205c8b2c7650f35441e3a591068a4f140c2e08526a2c7))) (q (q (ReplayFast.packedGroup 6 0x92a9e9c05727a54f5616690a501894f4e31593d185164f3e16693cda14e086a9e5c5d90bc21a62466c0771083233442053c981460a041254e79a79239e418a8ec2a7930bfc17e8e58a62b0f3498a53c78d861fe29bbc42109b612ea1b1c55b101a203c31f82b906c608ba77cc03b028a4dda753cea71df20c3c7e853c58ae6170439e90e0a7871b5421684c8a417170c90553c188ae1854020841aa77f184430c8796a77b159c26d85d6a777057c0598024a773159c9dbc5b70bad4ed60d083c903c54ece4b0896311be241425c852f0bad4ec62ba808b02f606e29d7c25704ba02bc13e53ad8082185422b8418a757098402280e2a7532c949cad39514f94e9e2e085c321754e9630d861f0fc9478627091e0a55f1a2c95753a3867e4e860b082f0a73f008400b80e29bbf00d401c80311bbd4e760f58a66a31302bc8c44e67860e399a502c2af1409046e2e08747023643829cdc9db03da289a45fc8bf0f0d4e660489397810a00929cac1e9146d4e4e56c8ae505ae2b129c8c01f0311206e40d83eea71f4e3c9c88ed30626395a9c8c311061e3a029c7cf911cf20c6c761538d808606229c5d2f5202d4e2640888130ede43ba9c3c66f25a14e162da85d6a7071f342d7538187a246329bfc5b509c2175a9bec5870a7d4dee086810700494de60239377815603729bac0af01b94dce38284c30df92cfe024852a967b2cfc3af8b3ca6e301240268524a68b13ac9a251018fd244043f34bd18b6e16d45e8536f90b6237c42c85cf01d6108429f858709754dae870936b21c94db635287e8a6d7012c0c0536989f619bc2315367844a19129b2c7a50f0644543fa5363a30a49ea9b0c4270986118a9afc01101b94d76320822ea6b7408c9ac81e5126216ac21784caa6b315640cf84cb26af11d40125355899e13342ac85ab03c920b62b8882ca6a715c423153518086011c292518da65e4632880c7b1233a44028c6d18d208b4cbc0f181e1033e41129a7d11110254d3607a80fb00494d2e046808100494d263d387c4a68f02ac08b53458db211b438184c90cb219942ab92988dc3203c3708810a68702640a953418c9a4cfe47d886ea3c30ff42d9903711ae478299ec7ad12b14cee2d484a2a673054c0a6849709f6498299bc42f01fa132a99ac1e914d54cce0f589cea66317d43aa52f381324bca96ccd7d114e4b62997c1c90336077a996d28d07e54cae27d8154a38b07248e25329838a0e6c3d3911ca64f0ecc0c89021038a229442e81d6a64b1ae43f453238c9a01dc990c83f122d47a627d91e8a63f07242d7531d8076037298dc46909794c6635787e8a62f16a440851df833e477a98ac0ff03c1447616b83b3223a4082989c18f031a29b2988c75f0eba2b72987c3cd01fe078a986c5470a9243c2985c27d209e09ca984c59d0b360f4490f930787a2203a982c3cd03c54c0e4678440a227172c88953018db61bf2810c19120414bfe23b85aea5fb0b5c1d9839b1f294836077920d03ad40861d99020a5f716dc96952f991ea255297bc2b504a94bd683b8846913b227419052f38cde13ec22f52d38e464b4a978c39b23454bbe357827c96970ed41e08b4a966f17c43aa4b35966e2cd41e183b916812cd659a83bb17212cde97683b507822cda976c3bd07620efc5a646378ad218da975c6af04e94ba607381d6a5cf012c85d4a5f8206054a31bc5630ade297a31ac6370c6a1572972c5b30a252fb6530856b17d94b8e3108754a573184c95c41f583ea07fa45dc1fd11760e7a970c76112b325642eb52df8baa174c1f152dd8b66451a288c3fd0a21463e8c7887ca34b1c8c3d291a50fed4b6e3c188bf917e175a821c12f05a525961349042914f229c4b2489d91d6227296cc3b520410c861cd8320a5af2f6496ad1151af94b4e4a7913aa1ef1d8487b895ea12b425444552d1884e13bc23152cf8136066481e52a18cd64a843cc85570e86118c953845aa59b20dc34c52cb8db6204a816c6ad205936466c887f6a5931ff435e86fca58f1b6c40852c58ed24a824acc95911f9062e2e186ad094506160c5801503094b0e48184bea5831c843c152bf8aee19ac22d51b38eca203c8d98812a57b18e411748d98ac2236295dc0b500494ae630887e4a56f0444268520da41a12fa95ac7ad07721fda959c2f907214ac610a823ea55f02bc12c52ad8dba4aae27584cca55313942738b7aa54f010485d52a587f216ba915c72324554a8e1fd84a4a54320a482d529f8db2132294ec72b22714a6e2ad81e4a53343bc40652978eba1e0a334c2210475197e32f86690bf54a561118238a527186433f85faa2cb207c8b251398f4e44e2948d07d07e54a3e1e590ef101d4a36466886ea517439487087e302f64a2630d84188f0b1d7c1b98784a50f072c08381dca50b10cc2ae52838a1e4a06895877ea4ff1e9c47949578be21d4245cc3911172255a93ec471095549ee3878750a4b3170439e9258a4f302ac06d527786e61e0a93ac55708c549ce21384c8a4e306640df526fa0c224f2936c6a3230a1f8a935c085032e06e2934c09b036d499e042819721314676354919ca4cb11a447950938a8e424a931c6ad09f21c12930c047082d497e2d584a8a4bb011c92dc61f083549662bd9158a4af108487f52558af6494e336879ea3c716cc2af84e107fa478a928c66d0f31) (ReplayFast.packedGroup 6 0x325c43f8c3c896f09fc33e9065049630f400382b7073b284464b437b8686335460e8247040a0bcc1348ce10c1607f443290bd06f609fc15882ab056630f464b8ce300ae28421bdc0af19aa0bcc670860b03fa21ac4578cd30aa615549d792df0bd217d42fb834119a20de41bd8777035606bc62b88bb17fa1ef43df8ce50e9e0cb48a1806106d90e16a02823a8687318c12382f3183a334c1348ce10c1607f4432886b217a22bc59a8343192e0d241a38cd0869309fc10c82170c5a015c67182b518790d0e66982f304d2338430581fd10ca42f443588af166a21bc41b81f10ba2174c2ea82af055a338c61e822106860d241c28b55076a2d121c2c5d10ba60eec1d98bdc869312d40ea8bef19a60ebc2e985d506920f9c5a94349870a0dfc1c186750b8e17541da87f30d8226ac2f286990d2e16f43df870b0b250d0e33a82f30c1607f443588bd10ca2fbc0f885d10b8e174c2ea81d5169a26bc5a48b410fe61fc436084b1096e339c1ce8b470bca337437c87bf1052337c5a58cd10efa0d0c1a488f911dd2cd605785d304ba40ac2f785f50bee338c63d8c9727ea30f41538c850036089c1788b35199e0dfc5d14c85875e0bcc2a98555045e0d041b58cd105c60de4012803b00862ff40d68c5698f717442ea862d0546086c0288057023a30f2631c247040a0bcc60e8cd304ea329c60a8865210e0a7467186e919cd30560f885510aa615542a181ff03f6249466b803519ca128419a8c56977f302c6318d391a4e2cee29093c0848f081460a8c85048e503459d827f18da19f48ca83a118f609d4637941118fa2efc33e827f0ba2175405582b718d218b4a0493d70592001c9e654118d7a09fc2e885d5075e0a7416282c1210e02ac0338889022a503e08f82c8a32b2cec8ca8c6f0d7a09fc63685d10baa0b1416080ab00ce045408f814517ea4f641668003000e223441e8c77281706bc03a5195967631b4637940b056e465461a540b967631bc35e827f0ba2174c2ea8c69058618b405583df0682086485e8889059a502608f811500ba04f45fa4c83a152086259dcc8316760e9c2e98c91279f19b44154c8387422cee63685d10baa31bc13a86e7191219f41438b3b02322efe61a80a527ae04c437a8c8296770a1c33e85d10baa047c06693d70592001c052888d186a21d408e806718d22846316821a848f08146428c15048e2cec5088c6d0ba2174c08f8c6f177e0e8413a823b0482412c0a28c89186a02949ec4bbf98da174c2ea8bbf216b0f8463e4bbf85062ea259dc247040a321463685d315f20e849e74a1198da17442ea8119186a28441428c6e942317442e985d516762efc0758a10848f0814642824721692cd62e985d5166942d685a8c6d0ba617541f08c6f18fa0a0c5cf83bb167142d663685d10ba617541d0823b048231bc13a904b00c2322433e8287059622248439065049630d404f811c848f08146428c6d182a42d4643824704e24f3e11d8c6f07ce0adc15c8c3519124656052812f27b11a9e35385fa848f081460a8c87190a091c636514b87be31f2123cc6f04e231ec13f823b0482088c8a5811f028a0b2461a8889014a421c9ec824719120e0415c8c7ca29717542e889df025e30d40558114a16b31b42e985d50d2642d463d83a118de452c33483dea29731f413f85530aaa17541658889210e1a0c1dd83b5232a2d0a85ac39904e932161028c1504ca09a463d8c8718de4f3c12890b504d2321c64285ff18de09fc1328c7b0ba20b2c446888b122621d448e914b19121bfc33a86290d32193423c843509fa034c0a58bf5087631fc20c89150c3e1efc646514b84fe0ad41578c3518d2015c315821aa16b09fca048c69055e0ab431c8c89186a19d41658c911112242c85a86c709621be464150b58596222c48e85d9279642d423c87bf191a184c37c8c8308fa31fc1fa8047229642eaa04d409186a502ca06cc890dda3242a05c62d2819502613f80af0ba2175415a8c890c5a0b2c44688750436014402a8115028a2fd29e7cc6f015e17442ea940928063224a058c69051a18b4a068c350232047408f8051279d503602b93d102625032a05d403191231bc9fa8c350526174411a8bf50256502c50784b1281b320c37c8c90a817500c6448c6f052609942e880d72816320c2588bb5177613843378baca81731dc5fa85550a8606fc0d78a450df20fc2a04cc6f04d2321c642940927ea30d4a028c890cea0a4c314940b023e0b34444890b0d8e12c4641814b0481502e6428c890c5231bc1498c870cea17fc2e8940d059a2234445940b0dfd50362ff85d10262320c165888d1116502e489891d0c9a1a6421a847909f950162e885d3280950262e885d5281230d408c8145047950266348c8518de501e09793d2a80b1a2c31f86e4a80717442e9868b0c661b92a00c5d10baa18b4362892b121621d4444821b059a014402b811f022a30d29ffc8fb10f54ff602e8114a7f7029414293d6a7f304e49f153f7806207ea9fac5d10baa02d4033811ca7e715ec3cf53f186160c3c77553ef94ce0d5651081e915290d4e1aa853d06a5096605a82ad04b14fb601983f320fa030a9f5c02b202d4fa630593df27cf41e434c53e58c524f829f1c0a327b14f86302934127bf00c480b53dda11a10640208240a7b7114484653d98cfa0a1c9ebc2cd212a)) (q (ReplayFast.packedGroup 6 0x114469293e527c234a4315902b055e326a271c5d1174613f21cec24700620bcc9fb886d10920e042718865217a17442a885530aaa150c5fe8ca7073a032423c8483090a337466b845109fa047c06047f1874e0e842e885530ba6150c0098253049e10642f3861f0dca1bf43ce882a873b027c00380a1187a26bc13f82b5055a0e7467144e38d2607e405f824304ed0e06123838109c6028c12182f327ee21b44248865210e42f401883a1096e0304385c0a3210e42f42e885d5023e048c61e811904fe092c2f0867d19c60aec64b8cd10d830d1c10c44e399c2099c653438185e6091c9fb8867111607e41d080bf04e20d0c13b813910ce222c1c08d35059a174c2ea827f07c2501468f828919410e062e985d5059a09fc14883e11a3d0d0e2e985d504ce04e41a18cc3059a09fc14883e119610d0e16685d10ba6175413f83e1209632c41448c9484e30bcc12393f710ce222c1388343050628521a1c0bf03f2090c13b80a327ee219c445813927b217442e98d21059a09fc140904b193109c612382f327ee219c44583a10ba617541f0827f1429091e17985d30baa091c1a183a109c60e0413882650fe2219485e90870d8212dc3858c0b197e347c44983e1189221fc8328ca1057234d225bcca7096e3352385c2710fe2219c445886f106e21948438265124a1c2c33d824b014a027c30582cd0d32047c23c80dd002200ec45d8bf28e172fec44982cd025e30ea360c2f30fe2219c44586c105961c2a3f8c1f103fe07ec0fe80350c0a18343f9470b97fa338465388930c1619ec61e81fd16ca1fc2360c92517fa329c449829b18790e0660e86c110ce222c47c8c1b05961c2c1c08c2a91f330742a885530ba615542ea854311f2308450383e091f30a0c16548bb8ba2175404f8003022a07ec08f841c8fe30a6c052824a89c71fc460e87f105e6091c01581fb10ca421c85e8343074217442ea827104ca338465384b719aa138c14d827f052a30f447c8c9689c719ec30582f3005607ec437883710da20fc43290870ba2092c003869908f22de4667832518ae33440d6807900ea10d408f84e309fa337225bc5d30baa12dc1f047f185e6091c01581fb10ce222c43290bd06860e843f888bb169a24962e885d30baa09fc1f0892505060a3c14489aa924b09fc2e885d519620a141408c3f11f2326245dc5510aa6174c2aa85d50a86306c09e82cd04fe0a0c1f08c208fe309943f88c2b0e162d323f8c381167630a4166940302560ad460743818ba6175413f940507c2305c1448c228687091c10282f30ba2174c1a187f1070200ac0fd886510de219c85e88fb111622ec492827d18561a143738c290c0a2cec13f86e50dd6189c4fc8c26924b081412383430fe20e04179802b03f6219c44588bb0ba217540578b4d04fe249408f812b023240ac6254b4580aa08724fcc43d0c9924961a1838105e6091c01591cf03f522ee13a8273059601c42e885d504fe2494055811d00ce27e414088bb198527e665188bb8dce08f21c0c7f10686091c10282f30ba2175445d827504e60e0413f89250156224c08e8bfb00ce0a045fb492584fe17442e98925209627e461d8281186d27e6142828b19292496661828518950e061c08cc3181a224c625887f194608d44928d32912717442ea89f8870317442ea86e7124a32ec604838113f2311a1c0c6e71a1217442e9887f193e412c15c82cb1a3a22241c09087112527e60558b44924b18144fc81fc91771fc41a1824705e622ec1348c2b17e21b9c614860503fa219485e892516772cec60b82af28092cee2e885d50c56086c0288057181e02d415a811c924b17442e985d504fe412c60b828b181e02d449248bb8fe20d0c123820505e609f405788bb10ce222c165827f167630344d7904318952cee057827f205526be2e885d5124b017408e48bb83fa24943058d0c8fe30d0c12382f30fe222ec4d7826916762d54165492583e207fc0fd81fd124a00d430287f38c161fca5aac0af05e609fc146829316aa2fcc624803b0c1619d416981fd023e21bc41b90b90d312d562e885d502324fd40a28bf6967709a417988bb0ba217545aa827f05262cec08c8ba3823e0b4a59dc02b03f621bc41b85d11892182c33a82d30d32313408f8ba308f213f421a86f91676311a5d1c5d10baa047c0a0811918892d5617988bb169b04f41664b4b8ba2503c27e49af85e6091c1a189af0fe12d2633e824a935f22ec4d744e38ba2139426c84e317d52d160a293fc935f26bc1654b4180ba045a59dc6050c524d040fe4b358c5219324d7c5d10baa09fc143828d052626ae64a8c3b11f3019c055811c91df047c06e48bb83e222344449077210e07fc0fd81fd000600ac01a85fd0bb61814306860b0fe609a445d8287049522ee65a8c55198e128429092e68fe72efc69847f18686091c10282f304e61c2c165888d20ee1b060fd86c103f91c2e13f828d0526305c9fa8c0e8d83183461786051852183c612802b006a2fc459d8c128b8f015c1528a1086f7174c2ea83e086870d0c123820505e617442ea8c1d19a633541bd8275194e3054432886f217a421c47d84b70b8e338c8328c3d015604740338051192e0a6450845c78ba2174c2ea86e70cfe412c3728cdf0dd6325c31386050c9a337443f843d187a2ff40a28118896f12dc67182b9057a) (q (ReplayFast.packedGroup 6 0x32fe0e2911c997715a48e3443f8ac210fa65ac19b03b932c618993f097db18dc5f649098ade45c2280c501121132561d18c94980716cc601438f8c3e0e3a1b1c06b06c5329e05793aa9947068491641ff8aca48720f8c1f103fd230e01988c29943133c266842f26ad327e3b7876b21de428c40848338a0620ca64ec4db084212e2262c5af016e13124a7c75d129e21f264dc063089210ca46ac46911a9326619f83370e221d3a64bc195037e41848944c95904a322639f87e4990f20a41f84c858a8e0db263fc6f902a9239e39588e698fb157c2dd872111cf239c2894c7b92ba37143e04c6f87420fc2636c765103e4fca634c81f18c70f3c1f74c5787ea17e42f685750a4a43840be875098ab1eec2d74bfd8e422ff2628c57b22c931360d9855c98971d7499e4c49a71e3a3c17b8e62988f16b43f44c4187ea0fe428285c12706438261fc5b312b130f627d8c2298770fd41fb857908c130de4d081eb12cd30d64d081e912e130be336823e98570e941f84c29802e008406d80e3031713e40c54c27a75e09d2612c4eb03170fd41fc818a98470fd41fb80970af2117260ec4f3183930861fa83f90b861ab42554c1d87f20fdc94f4c1b8d5e0e9c3f24c178ae6149260ac57b0a0a0fdc3b481990ab9304e0d0836e981f08141204c0d981a303c76e82fd1f71303e17b82f51dd130367688f8f06123e62605c0f708ea132a604c81d2485300e2af85d697fb16ec912851292b713bc4ad4bfb8d7a191c37e438f8a42106a1c6c38f0b220e325fbc65d24791f2e31986870bf51f0e3e185830f952fd62b491c897e715542a18099037d2fc605a92f697df15bc96a917097d707a45104be1808e186c86a4bdd800a2a2a5dfc1eb13a12ea636b86d10bf52e9e1f0822106d92e8e0f4933292cb02bc4b24b7980ae4f420f9c1f320a92dbe057825496cb19f412442578562095a5aac6bd0dfd2d362b691e0969721b441f8074967720fc4364a1583d62bca503c15301b926be56a8ae1076a2c8a4d5c5550a8606ea492c3c707cd23e630688bb80620284138820085470a8c44bcaf3112707a4515487f95f20eec56f44e389c62d4a426c3bb17a917762ee81f68fe719ec125470b94fe07a4593441d974e03ac50643818cea1a621a4d095059d0d0e2d0859526310a9e9fb824790ce222c25b4005854e001412380bf05e6081413e827306860e041a493f710ce222c20e8c3d096f04e4169441d81420d249fb886d109200c409180c0870b0484060434998de322461a829306910e063f980b5135e08e21a4cc6f16de222c42281250702275a153c247000a0a9c05f820504e50a9e13f824705e6093c1538205083a0ac415582b3070a31bc61e8c970692338a1c2c2b305560ac413f838502720b24446907710ea4fdc61a85c718d1107666a85d10baa31f49fb886711162dbc1648c3f023e04d408a805d18050e166448c4b27ee425c5b742a7875e00141f382a68703028409288a9018e009c014803308f22fd463f809925110d269fb8b630b8d0d0e373838485c3088411193a10bf20092153c5550a860a8c57981e903d628ac92089de854717545384271a5ea0302133c5d30baa0f7a0eac84901810016102800503aa0e8412385d30baa31bc1338c7d07c20af41588c8927f231b2133c3a103aa00146378271048e02fc1338c6d04ee4fe464486e7057608ea133c27f0baa099c12782ad056a321c6348c890cea18b41659401111a21d410c829187820ed45a3427184e20a0c148828918da3224a028c6884e3174c2ea8b9f16720eec5d44005848e07541028c3501420e8417985d30baa31bc151813904e20004002802f18a20ccc19282c9191a31cc44688890e12225c42681f705c203c41a083b322950a8e0ea83a1048e30d463780a10272438c138c5d30baa09fc14790b483ab0754179824727ee219c44581f9074202fc13b82a304e20d0a151c2f327ee21b44248865210e42f40188ca7096e1c2c05180c083ab0e04179824727ee219442690bd03f20e8420e82a3054e338c1a48cd50fe2325c0ea8c3d0fe70ab49fa41d58142014c09081d501e11fc602a8a108693174c2ea83e107be0aac1a08349192d0a9e2e985d5054e335415983e0854f0a8c03885d3054e0ad41578c3d192e0284029812101e20d241e084e387662f82153d403280a08f2151c5d10ba6175413f83e119aa4bb41518ce30d161b94a028627168a325a151c27f054e0a8c61e93f5192d10761c082f3048e4fdc433888b073b04d4169438185e6091c9fb8867111607e41d080bf07021a4c1ce8277083a138c04f80a1142a174c2ea827f07c226bc8158c3f0522312a20ec86711161fc409c87f3083a300c13f8291205630323f9c5d30baa0f8413f82cc8fe3174c2ea80b5049e2fcc09c83e110fe300a271c247017e07e41c08693074200c417993f710da212413b839d10ce222c2e985d509c6093c1f080c908f2120c24281390fe621fc68d8d1908a21fc243fc28f05991fc62ea85d30742093c1f08b4b051e34649d687f08fe702d46228c41275a11443f844e385e64fdc43688490062032417993f710ce222c2ca854308f2120c24284e31a460fd49d680411a5a1fcc21a8417083217a430f825d21ca09fc8a182cd00ba049462247f3a7ca4f84697862b20560abc64e44e3890a11e4271843508b2) (ReplayFast.packedGroup 6 0x182c0fe54a980e208faa53cd2d02990e3e025838ea46f151c91b54a58c46106a853c2cd214e085aa51c8c110f552860cc83de83a715b421081d2a2fb1d748be549f8af205ec02740fd81fa339a667c0e7199d519627b9464a93b20643d8915aa937040c36e892681ef03dc57b549982d2491a07bc0f7112e13e404a949502a9524e0e280e70206075c1db8aa2a3ef1ac413e51718842135422040f781ee2bca5f3cbe71127066489640f781ee225c8b88aed0b6e15a42e78af111262b3439084fb012e15e40c8875f0cde47da8b8c89701ee2bb40cc912d112716dc2b48af122e22baa07bcaf32926224c5768ab90e4615d44c985b70ad2519c566875f21720dcc96d893f09c2135c81c8aeb15de445c04b80f715f1524ea49807d145503de69480f6a92f1c8c85c549581ae2a2aa49c1e915e55246407880d0db60f6aa47c3cb24ed52364af89190efd522e04a8154a547241447585d70a1e134c95148e5a3ba2394898548988261292a1ec5bb287937361cc83e69a4f02643378d2725e501a60348dcca90f017401252c18ac64b02a42c4f902a9520e0128d2d01ea0532927d24f09495206048947f82f206da930c49724c151f603f947b9a5a05425d3cba706d51ce639c8718a8f313e40a854778c0a0802a3ac559037d51ce1028a20a8e3183c100546fa03a11da4a8c09902a9103e0338112809f103c4a8935126e2013a92bc4d524ad51b6110877107aa0dbaa35c169226316ec8985469a6522b5aa33c57519ad519606b8154a8c7230443754618b6e4b6e2b492daa88f1b6ca23545f8e4e1e02845c52521164392243c5bd0f8e16342434cd989f61c1207ec55b225903de27d86d919b2109c07b80fd08ba103c01251cd89ae4732426c3c1109951761fe945c942f284c1b98a16a8bb158c2dc850ea8b71b6436d8bbaa70f026c9c351af8ee646baa2cc26124fd515e37387e2926b206449a4ce78f62206467383db101d51560cc809b207d514e3a487370bf54a0e2b19282a8231d740e283bb0f5a50448f8895d12be446c48c877f061a0bec1c854518c8e1c6c3bf544f8dba1332a25d08d28961062a26c53b21fd29061fb8a40a897186c13a4bc786ee0dd45e346a5a30a1a92a24c8451075511e3b883d510294b2e3b883d5259551161108238a8871b7437f54418ee2203242bc8f110ad50fe33786fea87b05ac473543b840a500aa1cc7210f8950de111823ca24b1ec440c912519cd50d636d8814a8671ec440c9318a8630f548ae542f848609ca352c7e90fce1cd435252318db248c2a16c5e90d56097413b5423811a508aa15c6ab0c4209daa14c22104b9255e2f38956a84f3eec18a8ede9cf339e476b8f8906063a1245cc8b92271509663f8240a84709dc37b8154a843168c268541f845e10b431f84d0a83b18fc11f541b8be617e43ba8d3098ab17e42fb83f918a942ae8558238a28f158c8a3541989a21bc426554178156505223dc5cf038a1e9c23d541580ba044aa09c36f06ce1db4177532b812e4caa91cc04d2471164e29f8592a8231d743d683bb22f9503e158904ea5eb012497a53a3a7460ce2a06c0ab022550260b082eea80b25242ae40bb8176097294ac0812529500e040822704714fc63d693f0a8033d7417f8f52a7eb151c2a4836ca7e344548f853e1840a09f28cfc44f233d44c62b19130a7a3151c2a4836aa43b15242a3921d06d94f362f485f50ea131ee3d28c7aa37b0f2c8de53ab8bd217d43a753a183563a5a9c1c04721754d963b8881298f731ec8ee53578a8616ba9a1c711212d4d0674881a91b4d33762e78cdca66711a426b86c327661fea998c3af12b14bde26b9384a477026491d52f58c3a084a976c82107e14b5607e8152a4ff02bc06f527790420fba91ec6f702a146963ae91a4a46313cc266433b86ea1d7c48c88a317b20d5c38d82d5067548b636e8103099948962e88427106548761138024821f043c0125195a32a09028f2c221058147862b485b50e4e42d28e4c1ab18f9425684a894c925324a436351c7877225628dac20f04f9466e35085faa32b48c404e51718e4242d28b2c3bb23e544de1e59136a29708143345125a33a1fa288ec7ad09ca2562871c7a512b143562138c0aa1731d7c93b447b9b8a194c2de85630e42143c23d8ce0a16b13841fe91e50bad425e3108750a12b40e48ee447b88f61f0282ac4e112b1412e2f49330a0871c9c2894f99879e206a76ec3bb267935864a881b89a73196433290ee9a6b1d7c3ae8bda9a67081411c4d3187ee14142ae4afd9a4a135c57e4d2f8ba6140c2e087b1203934b606680d3004934a62ba81752369349e6b082409a4b13542708b169a473f2c7eb84851c1534862a0854f0371059e0c981669a3f151c8cd4d1d832e01ba52fc4f314bd346e2a6850705de0db2642c199190a06fa684c1510de20b12673c7b10db620644064ce58ac64492671c95d22360e42670c4ff0b7223c23c4c99b004916264c5802483a71d7446d81d30b1101f60be924680f701ec000807c8f031e04298878899bf1fec886931a99bb071493f4cd7833249025fec56317f9335619f83370e220bc2669c197010e06e2370c7b107b2203a0e9c1d30975046e3d8880f0dc2151c08d4cd183420f4c0f14ccf89f64d0a2c4c5cd207223b42c491f0998f16ac0ee45118b721442661c75d26c9))))) (q (q (q (ReplayFast.packedGroup 6 0xc1474c4f9b86360c541818f9a9d4700e401a8ea2aa2b1c240fb549f8c1a0c6c01a8200967700b459d8076968b0d145a2546590f6221491dc21b000e092a8f7c1a129a647b62d681e49d0715e45208025010e117265ac3d11035310608084f329d50d4e1468352987701749a34c23839207725f9c11119a12efe0cb80f903b9295e04b85790b7e101c41684f7293e11740ba8a41019e47b251eca3d061e0c0c7c94a3d9d220bdc74149cb82b605b24e4ca3d177e295a4e1cdb508763fc24e0c6130f1a1d424dec47309a126de00d801f022d26d6008801b031232d24d6c15f03991e1e3c3809728ca48ec0db49a9873652fa3c3c0971a5215e48f78c231876191c5f9807d19ae46446208787138627044e489cb137a4ca44d9478789a61e1c4c6898b1346262499489a48f0f26dc4d489ad136a0dcc3c35513931a262c1d9898296772cec0f84c4180420e941f881cd188147be04b8d29265647bc69652d584ea1fac3da825c917f15a445f4b3d8e461d7ca3047878ad216dc2eb890112321e1c3c08723167913c627892d4aa2302d412e550f8e465182a86c2410476542e030822e968b42f48668b450bc607da420c603087601ec42083f297931d743af8bc8aa130f4493b5507a9f6077aa82c955120a300aa81c195103e1d948785501a1e253fe2a394faa9fb15eca7dc1bf0376017401e93baa9f302d412a54f7a48e02548698238a9eb14242818188a9e71eb461f54f1a48e02548698240a9df129437b84aa9ac315d40bd8d60a9db463489480d502a953ae0ca906103ba054c0e49128a9d307140c883b303ad539e3d888190c9d53960298029024201da4fcc5ff0c5627e2a71c013022d45262ba9148a9c31d2c1d1917a809f15c402754dfa9be3b4c7cd83091f21537ea6f8eeb05ee3eeaa6fc2f505fa3b7a25ec8db207212f21f5c3c907d551363b387630bf627fca264e5f8db249125e3d03911b61b0c5e387f49bcf1324266842f02251e6e2bd879a9bbf015c145821a9bb3377c72f8dd9006e379a72fc02f0066397a72cce59060e3b7aa6ec6412509536e5d486fc99130e9c64454d98b9616d493254d78b821ec43f14ead9d5a3f6c1878f00a9ab057c0c045358a06141c3ab44b38a6a12cc47854d38ee2205225ec4bf097a14ec90054d18ab20772276c6dd09d9533e2c581d6a99b06540f15067890a419aa65c43b07e5532617482eb003617c41174e859d0a3a3c18b8e58a2a345440e48c96a5f71d9440e9254a5cb15a497d4933833240f4049893288231d042b98410a58f0f3c9634ce78abe4b92669c55f19cd14462b08510996b15e466949fd839232d205dc68f017525a61af82ab12d227f412e52a18aee4a82945c5c1251525164118944a0cf00cc83342e182c20b829b7c4dd26dd4d660cd9358a5bb158c96e51b3903a46ca947c771251d234626a88d0a45f48bc40954c788de1a42a62c32b0e221d5a904c5452411530e9e080410836187c3ce54c18d6213d425454bf8b6e157c47354b7844a08fa717c7a50f8d375e6eb81351c5d526e284850705d94b1e41092c6a33315dc8cc50e78ae6439aa26c6610f31410e2b49042978f135ca264a47978e291c1b98a4aa1ab13c486a5495a0a209025eac3b717a9524e1e191dca8cf16dc89d54318d6212a423780bb04f14a9628292a497bf1b645ef541183322e9a999c5ed0bf21d52973c0851b8121f62db887ca55b1ab427a84a2a557141c3aa44ed820613b4940c46d099948a635c87eaa2831c9c85c50438b66410a882c4a7095214849144d359ade1f1a673c5b30a1d2fa6284850705e12f9e23684eb09512f7e23692aa97af17448a04bcb882614925d2c46d2559043e112823a82130424087492988da13a493948f78e4e51723fdc7710796204a3d5c4f3253d1ea6213949a81ef225c04a80f7292a5212392d4b712b91646940851281ef03dc57941d38a9e065c88240fd885a157207bcaed179603dc07e91e115e103de5768ba501fa13842da8bcb01ee34d42b485d71202246447e9039113e215457c8acd1322263c1e08dc903220dcc85c87fb06b616442c687ab0f521c9431681d703a623dc152892881ef15a42da80fd09c2175c5e5889701ee2e9448087b1123215d42e084350ad22b3485c871b10324a2a5e5cce715712e96a33889681fb2e9407e8be919ce2f2c5f38bd703224b645ef51ef832e44b25f3c89717ce2e9607e8aeb15da339c44b80970af22be455c8ba515bd2f962da9332974b1d742da85691dba47bca0840fd95e62bb42b4889701ee073c5d280fd15d52e9640c87b10ee24b3ca18880d126a1af42da8ba517ca03bc26b931b1206175a938d0ed2145339e5798ce7112e025493852d18f5a45f2938c89701ee441c0db816915da478c5785093832605cc0dc4ce781ee225ca5f856319ce2be43ae9092a3df191c26b92d115dd424ea5f85cf15d6025c2bc927115da2bcc56f8acd0b7207143d68edd032235f426b895d12c62bbc670885d2926119c8f74ce781ee225c0e7910719ce151c2ab8aeb012e13ec231845d2126198c9734ce799ce06648968aeaa97f441c57854bd8f6220646e549358f6224d2a5dc09928c952e6872852b0ae2423264fcc9f101d52de88d8392a96b186c85d54b38aea49ac2928413004952c6015860b040152be6428239295b05840248188a957) (ReplayFast.packedGroup 6 0x15ac3b08bc70e361e0c49f90392b752f1e35687e5128b0e8c54547378ab615242e188230e7e456c3cb87b312890d7654c90e9152a261454b8a9b151e208c1ae8a8522a21cfc510856b178e2a4408084f30e6e513c2a485590ab6249c26587970b3216a4a2b544f83ba078c2ce85ab0b5a513c3f383a307b91cde39f882303421cdc0ee87990b3a25121aeca9b2b7a28842bd835d19ae2a1a1aeca9b2b7a28844c281cf023e2a241ae8c41152156f62b58bc7152256f454395bf2b830ed454455bfab7a2a1c54488a78ec2229c6be55bda84e2a2a5e3d2f711fa40e4add8a872b062a0c54487ad178d56ee6be8a8890c70efc5f2435d8b6a0b5c6be8963120a258446f895f11460ed43b084d708d24bdc9d985330a5e0d7425d81ef0b8e21d443150e9ab762a545438a9b151e15a4ac181a10eba16d45418a890f5a0ee46448959152213840808a8d03ba16ac87455bb952a2a6c5448a8f0b6a15a43af87ad076a256427091e9151956e64b088df24ad56de0c28e90a40704445d247378e6e480a929c76924a556d62d584a2914f229c842c18f05ae4212294c17d0a514b76393875f06e64b72ad9c04b233d56c61ec94cd81fe5332abdc17d2af556be0ca95ad81360702a6ec19503be077407f83dca40f06843b49206a6df03ac9b7536587ae4d9242bc1c510ae53a2859d37121654aa649d94dc94074f141fa95a094034aa450184e114014a9e33592a6a63f142498f52a78af64fcc2ab879908b6118c39e873b254d40b62e1902cab2b16ecaca55ab832e06fa32ac7670caa1e7a81fc7670ec64a4a80fc55b203e026c19a903ea5271c149498702ab530f341f755918b82140c9e2873d21f61e6443483f50c2a012c2a987670ec653542fd91852b21569e0f689d4ab4b0f241f755a381564052ad0c5c10ae61cf48ac559f83d62752aced07903e1502e016940aab371b34348528f87964d94369928eab330f441f741a5803a008c0d28d30913b1cac0b581ff06e22272acbc5730f3d56562b08512a0db010c83655939e1238ac14b8f2e91a30ff446852a587a24b1c86e921f8b5a487a890c1e303c2156c2d69306a203008401181cd25492e0e16b912096ff17043d8910096f72dec26d8b8296f72dfc26b8b7aab231a043f1551585f6545243cc0f1109e21e26f3cde70231563e24b919ea0b318549134b458c5619349ff9058918f15d4870415b82b62d1234ac8c70d2956360209288ab1717d43ab558993b21c8c4f65317886a027238ec3312165140604a81c085b31d7c38e82d90a0141262bb876920914a3694681f08a234c5c288558790520fba59fc04d167d4c6641383a52631561665185ad2425560e07f8cd0ab03477c2ae557f812a053293bc3cf24ed4dbe0c8876107824dba25fc42109ba12faabec7ad0ff1549ea938c02a5c31eb4970517b904e45ea8b0c76522c147c63b092008b0715a426d858d26ee236c46f88fd12c2175c2c191f08b1b15a43ae858d0b022562901c7b3240548069de86c311fa236c81c920119394c5e47188db24ad48be98b922eaaf71d1487355698ce255a2abcc4dd23d555de2e085aeaaeb1af43fc51518af64542ab9c09103794c160ca9304aae3139c4ac556f87fa3dda473c5bb0ac2239aab6c68908ed32262da84d7191155ae0c9908e8ffb0ee436187ad0ff9492e2e186b9249555a62bb8462aacf125c9bc54cb8652437aa05c6032995002e0058007068a07dc2f1821ca47704cca0542998c5a19f414c923a920f42f484390590bc2241aab2c21b27fe192aa95c5bf080e128a37dd52b0df5558e1ec8111102a16a42d684d10ab207926dbc5bb0e4236daab0c82125954066a4d90190e2e16baaafc09b207955760c98173211d556e08582b1265d55663938377228d555e16b837105d63e22aaac3a3104a0fc2aa9c2f71f5555460ca81dca6df4dbc0eb48b9838a22e26fccdf90266362aaa7d07d0191553609481231a7937de6fb81331b1151be0cb894a889751bc2d740638896018c2194b9f9a9e04cc6e74b93973e2ce41d98b92aa9706640ca83da83a7064c0e9542782024ed2742c1cb03b924b6742892d284d552618b8ec2aa8f0c04a6f4ed79dae0bec1888ec49daf3b5c1828f88a4e71b3c93955458af64122aa1c28d0d8d47e636180ed23f21fd2aa0c8db207243fc29d87f4aa7f1da41b5553d83320daaa4ac09102f2082ca4a553b8eae1e72a9cc76320314836210920caa6f0f341f4553587420f9aa80c3d1032a46e4a8081e2aa670f341f3553187920f9aa7ed4fd03c554be1e383eeaa5b1eb41da8ce385ae338c6be54cf9ece0f947af4c898d8611a49d993c691c31abc4118c8891bb193c42fc5ad194514fe2e788dd11c214fc42f94ceaa0f541ca66552b925e1edc60455298ebe4b9245cc7a705ae0e6c45c5527897a23f2a92c197010e40f294dd29b1029548e06880d9004954860d081dea5a30ee496854d989ae4e14a6c88fc97132e24483551f8eca204a464c61508351cb623e843907e5100e286840311921cb29c1c61527055476051824d8cf60932a8dc6b1094d545e83c8200941f04c42588a0e9f3718b45bc4eeb81b602b40ee4a1594e228544ef4e819dd63e6ca8b831705fa3a02a8cc9d9158607ac5354eebaa32546c77583071d89546e17f83191da5546672b8e5b0602398aa8bcf9b1cf6)) (q (ReplayFast.packedGroup 6 0x16564c98297133615d461b8bb1104e208462b85950b3a25fc87c4bb19336264c14b8bb10aea43e45d9c993052e17540ca8cb528360f246244bb19336315c2ba89830b3a1654984897fa0de25fa4d9c1a128d926060738cd092ff0654a0d497d81fe55424bcc4f901ae546a4bbc5bf18ad25d627a86b12a5525ce1eb91ee92d70aec08b45f38abe42d214bc297134e264c4b58971134217cc5fa41a5903e005c01181a510e206022f9c81f2b3106963b2881f0ba60fd42b985250b36203c98383cb03490aa65d9938f05f60c1472c429793260aa414b88291306041c1f742a992d630d214bc7ef12d626642fb85f304fe1b0c37289b3130225cc2ea829701ce0aa40d08bb1177a15dc4bf897d110f136ca9342a98d860ee413f85f9004617cc00e82f112f208bc3b087fd12c2221c15489751c4a3c4416b838712ee0e847904e2585023d5c1a28f62855317dc010827f04ba0aa471a8f34852f17dc010827f04ba17e401185f3003a4ed41788979045e389414b8f351e0a38d61a28f3c852f0a5c1428f0a92e725ac61a897293671fbc2f985f704fe1b944cc896b13652f0e7b983871ead26ce5e18bf5186a26ca5fac1e913052f0e36183b91786175400b802303420f245de8fbf030606ac74e4bc3931626843b087fd12c624141dc87ad07ea0fdc2b58bc3277a25644ca84d3257d25ae5fa896713264454a8180230bf225ac1a082f117ea26642fb80210be600744148c492b52041c11781170dca03b471286c3134d389671a8e3f068a389288acbf521f330dc4c15079879e0fa24e2c13527c526fea6f89b12a923b5a4d8d4df061a3b5a4b5cbf50af641e44e2896b137e2ec40f589b0a0f3262c76fc7691a6320a492a4c49804200740ca95a9022e078a623c52d11e130fe40f951e97eb264c414857b24aa156c9204bc3934216dc5e14bc58b5a1f8a4e6c7ad0f4e27325e1c5b307ea005c0118021003a1e249e289a497831d9440e90dc977b15cc3b48d3097771d142944bb98aea14925dbc3a127c114a62ba8528976b0b5c7c84bb3a71e312417c83031dbd2ec63b48baf8baa06846984bad8b4a16842ae4bab81aa2e860478154973b19d4305869720f24faa365c59d188d1b2636485e10d952e6e2e090e097331aac8cd48c19182221209fc13f087a01ea5cbd03d0af2462a5cac62129892e4633d93c8971b125c06e4b8b8b6e541494e4b5b83da279a4ddc0ab26be4d1a453c1890022538a1adc42107fa11a48b8916d0975041e08383cd1541041e4dd88a7079a2ab40ca835b07920f341e883af16b62d745578ab3130e275c555856926221eb42d9895909be139c2728aa9154a2a9c81895250af2464408381bb007a43e25aec17d22652d6e5ad882716ba2aca5adc3af15662d6c1f84b5d953e35f44ae8dc5155e2ac4a338a9c96b72a7c3d683990ec22abc4eb8a9d0ad20dcc67194cf0b0a050c4ac49bb86b60f3455689b9944607b44eb48a79376321c1e68aa1079a229c55883a528ad229e1e683c9153e0f441e6839910522acc6be895d1b8a21f443dc71b24a11e0e33686fc8eb31e643ac86fc86b726ec4dc83cd14460d6c1e68a9d07a20f3455983cd16b60ebc4538aa086b70f341ad83a115050d6e4dc83cd14462e2c1e883cd16ba2d6c1d78ab306ea063c2db85690ebe47743d2895f22fa256448c885311460cec3c1835b02d21c7c31581b1087a07cc43d88fb0c992e2e1e6912715612d761f883cd10522aba5adc3c9079a2a7a4dcc3c9079a0f441d78b5b13722e2c5ae8b91173a2e6c3d6875d0ac630fc5cc4b5d96ba26e45ad83cd075e26ec2d9855f172a1d8497089590f4a2e345d04b9587a20f345ae89b9171626ec5ad8bc3248e05a45fa8bc5171b0e8c8934b8b96ba0f344c3915096bb14041e68aa107920f3454f8b5b079a0f441d78b5d17861d843d68b8d0b66157c5c54b8d879a2f025aecb5d079a2a725c5c9b912b12d761e683d115662d6c2b18d7d222a45025adc3cd1556065483083cd130e24f24ddc3cd155926e60ca912d079a2eb44dc8bab17622eec26a8bb701ae2d724dcc19520c20f348968bad1372134c1e494eb01f22e2c4dd8b5b09b62aa25adc3cd16b52e2e89689b9127a05140db81bf02d2010c2bd8025176605cc5c684db172a2ebc96e8b8a971b2e5c5dc92dd17192eb62698195020207742d581c9099615141fb8c969757134ca4549bb89a605441e6819520c2040455684d302aa022c89689b913762eb449e84e1176a1ac45d584a69377134c0aa808b225a26ec49e8baba94a50b420d49bb89a6135c26d951b175526e64dc84db13752ece5d984db1779515e1e68a82a58732d41ae52bd84724af41204501832a14028bbc5c317ad456e78b94c91f2543a641395a4928b4ef421092c28e6f1cdc1dc8a888e6f2a1cac18a8286bb0d7454c8a9515361ab427c873728ae2a5c2b48945150a43a4510837715164c3c4138a890e0a2a0c32392d0a1d32a6c39b9061130a43a449e8a92a1d3261427c9177128a515c356850b1516209ca7587052b7a456c38081010c2618cc3aa85f50dc9251687486ad130a170cade89450fd156f627c86ad0b8616a43d984a30e0a1c0430a87caa8af13e43568823178d1cde0d08195150e288439b8a89289f0ed44534bc78cda1c1239bc985150a1cdc54b8bc721d3209c5454bc786ea) (q (ReplayFast.packedGroup 6 0x153c16a836d02e2314c01e800b0a0614240648ad50306026c1fe8ace82e30e64284816919aa2ad2004ccad001233144648ca902e2314c0d589ca82e300f419994f4801332b410a854d0a9e05c46298b4b06da32a41a295150012087410b862d04fe330466583e521952d2e2838509064a0bba0b8c1ab0a1a05c2464c5070a120c9c1774877868e01e4659803910da20fc5a58bf880f321b441f80791832232443788fb0a0621dc6578bf92782114465c925b0c56331488cc77b0c9532be0188b4b80aa48ea464c04100962fe4629805502662d2a43bc079183200c465b88770082012c5fc8c5300aa04dc5a54877996e306443788fb10da20fc2d185030b2e21dc65c862b0c9a10d4927841690ef140c9e088c917f210d402a922a80f321bc47d886d107e140c023887719724f044648bf9086a00ac02a81af00f121de28180470c56193432584350ef6496c662434783fa140c43b41f7842a140c2a6854f06de178c0fb887310ce0d1c43bc60f0c1632cc65e8be127ee30621a3c1f710ee22bc43988670a9a153c10a836f0bc632bc1a385030a120804013803518a60de40d3818283ef15342a7821506de178c65783470a0607dc8668865223246ec10e8cb90bb2080401c802b19664f045fc51198a06000402a820128ee2fe43078cb9278232ca2f1c2f305ee526c65441f7995e0d1c0fb9119043107de65783470bc64a2c65481f7001249ca945c54d0a9e08541b78be8a4f314241785273842e44661448ca48a0b00ec28285090156521a600cc5d035a300274cc54126ad2d2e015830f035a2d2c1004e638b7e12a2703c3112aa5008630c8534803b007401081129c07158488c4dc78af2026c6e3480b8aae202c2644cb19c0a380c70343db87b651041f0492d925a398c6588e5b06223a6276bcb2b0e562c7a4dfc9bf1dae537a920c19906d9380e23e8e02937f551c4df4e63925a32c4184830d1cc540a681483daa45f00a4915c13700ed2cce3b68b32a44705840c151fb886e3c42507c72128b925ae05581470986019c4b549158bfe18a448a91fb0c9914e61498a0e896714e42594841805a2102788c0391e212eae27b8baaa3ef1ee4acd51ef90424a92396c6090e5947661b9952889e3020c27851c78c162d5a2f9c5b50be5346e2848d1aa01b183c806519b828e559a8c5c145282d100618a8400a2e311cc93949c18e1a27028b6c2b3205510462df8410983b307400b4c25984a005a8b4c5bf29654506a578184a267157c951433b831e0cea882c5c1220916462b18590a24320a495051158aea4a2a886c56f2455346e2a78d1a91b316e446c50ff81ae47da87cc563228142d62dd929ca0e702649b45051865e01240c0500d807210127d4c7f51ec7443425f406ba5be08bc035893a9eaf179c2f887670cba565c3ab4f3d832a4ec48c64f35807649e2788c60f265a07c2785c3dd020e0f8a782c04717c212849a992889d3b182c80b4e59850a02943f94e55864e38d60b290709c4b27b40f68b269bc32b0c51281ed13b12f2e2df8bca9bbb17a4ac54ddb8026008405a90449b2b3ea475282f91f9d358e6d28d6305f2364a670cddd1bc20bec6ed4c558c164faa624c4ab09f930f62bc8093037130a615a907298430c0c18d830f1ea620d47b24c178342504a5fac1ab06f12ef62fc82ee976710d42194897912e29c2371c6e32ac51ffe1ec86e3022248bcab187ff25352ec6371819507b20444ab181e50aae47624ccc7b1103220424cbc57b2469261e0c48025032e24f24bfc20520a1216607b8a148b131d7c0c788ec8a63135c2da85310a76175c48190fe8a7f01c43239168852f16d423493b32a821fd447e85310bad062e4149536802f005c4c640738b7e305a00bc2971346268429f899307ea005c1fc85f90046008400e89710b1216c42da85b30b6e062c4cb8789134a259c61092ad104e30a44ca809d29c20e9403982ef030226246da8d9505fe35922c4c53f12e2264c4cc858903da259a2cac75d12d916264b880170046008400e85950eb61d7c3ae8589134e0f2c410880f0b5a328c5fa459592e20fd42ca92f3132916562ca89a7104207a4acc89828b2b136c2108569002e008c010801d0f5a07a442c89591306261c1da95830b1114fe4c989990b2a30f44d08569132a108426d853f134e1d7442c898703163b744c1896f832a4c3a0c5c5b50b6e265c0c589a490b31d743d6896d0d861604911453f987a26542b480170046008400e948f0b121d7ca8480170046008400e85891306544c29f80ef24ee261a29fc1910842172ca74853f10b24df49bb496d8ad21eb48e34595934243e44cc896709be16544c9829712da25fc8dc896f0b3a209c62b83f5002e0fe40108997133626945c589892a6a036ca77497f932606542ea829713320ebc08383c901da506c2bc89950b06269a4b7cc49132525b6010801d104225ba2cac5950af226642348993052e172c87c85d5176225fc2ce81c318ae26842b4896d1336338447f92f69763264c4138bb292ff25fc4e6c3d1237125b63d687a7134e32d44d24595986e43e44cc899308f213f42ca89cd12da008400e8195176256a408b4bb189b2078c08380ed1ca925be1e892a5022e44824b6c3f512de25b426b83fd201927364138821139a142c23c85c50ac613fc28289830baa31540e194d91341) (ReplayFast.packedGroup 6 0x422c0b483211136254c3e24c93834e314e2d6859b03be4cbc2a4936a86ff069c38587b70f6206143a98c5305d60dfc6498ad927263b5c1b88f9099271c8c1bb8bf51f2231ae56a82d715c10dfe3db82eb0f621d4c38587a3156e2b145608ab50ebe0dd439089371fb63e44400837f1f81314e2d68c5303d2328c5354c538e1616b462981e9194629ba629c56b0b5a1e8c1cd943d03d2328c53c4c3983d229fa5fac37702d61c9c7474bc383da27b2385c7b115ee20843d8870b07de2bda385c7b1178628e457b83d10e152f0e3d889a515ce2bdc5fa87b70f7216b43d189cd14fe30e41d783cb10120f3c1758adb15622f0c5958bf718d92f0e16b81c5264e408465f88a10732446c1cb829f050a2f0a61cc7b115ee0fbc3d8882115ed21a62d6859b0ae621a43cf8633128530661878ec697f320241f74bf58f622b1a035c64100d52f4e02b862b051655925e7c2d71f392e162ba908a96971ad47914b498f6e15ec0cc88ab281206ea530c7b70f722fdc8bc4a498c16545c34c4a43a48e225a51fc2b129f1286613f904e919304d406541ab851a06aa43bc293059921062d992da8fe3429416641bd851a06f23d0c6090e111c76424813901951c2633a84850d311b065438a9b0782299a144c2890d81180600c902a880704949e943318c52180488c42198c1a0802109c63f0f4106f61a281ab8c5a08620adc2871691002e143867d0496220c42490c080130024635800b046e002463587f100160cc4662870902b632cc65c85030a9a1504655879d0ef606f4109832f18a614344f38095035629820dec00918d61fc41988cc5197232ac3bd85410a9a1e740de8c1902b632cc2d185970c3a32f4255848504122e12109c00918d61fc40058331198a32e4655877b0a8215343ce81bd1832056c659803f0b46165c109826d197a12ac5f4848519520bec5e743318a0e140c2a685410c420cc42014709837a306409c8ca488071d5c3aa87d70f3d06f60058ca50a0a30e4201812f0379100e0048c6b001600fc3f8826b0e3a33140ad8cb31972140c2a685410042314c655879d0a1a0c4c3bd8bd2837b0024635800b007e1fc4135871d198a32e40ad8cb30c06140c179832f064632ac6298ca90ef6143401b870913ce100c0a58437196d056e65c800918d6002c01f87f1194a140c2a6854f0a8242243118451196e06f41358505217e1c7461c832304620264662879d0262056a0dec503001231ac844800b08a232dc91c8cb9007e1fc465285a30a9a153c2cb8541183212a409d826d22e61c741918231013233143ce815b995632a41b68c930ef60d1450c400b801632aa028c8cb1246245c9e5864c80172fe43f8800918d6153c2a088c918a606f40d6815b197221dc0058c19008a09ac5a580510e3a29241898cc48017056c0048c6b0a82140c2a5800b2472422427a8462801732945fc813510ee056c65c800918d61fc44648c53035a15042a781bd0a9632cc2308841087612145248cbd0626002c662487782b632e45fc800918d61fc44648c53035a15042a781bd0a9a0cc4662879d0ef60814521415b97f2002463587f11192314c43b8c190466056a464c5030a12153c2a08049065e23220adcc9300aa00a46528135035a01d441c8a3f17d232a417c815a97d3141c28482ee947f1fc40048c6b05e60c8c0ad8ca890ef0024635861717f21fc42a6854f0a820114135821321a608cc1918c53037a324c1b68ca9035a0d1451f47f18fe221dc0048c6b0a9a15041028231046e32ac65c8be9065633143ce877b152d2fa66498cab0a9a153c654836d068a2a1a3f8c877001231ac2a7854104162fa40df87f097d32fe46558877001231ac2a7854118a606f40d6947285a301e414682d09397153c2a081be90ef141c28482ef10ee32ac6548cad001231ac2a6854f05ea0db44e5823117f12d2e281854b0a8211842318497247121de283850905de32a4656800918d621dc5fc8231192632ac1a282f5156921de283850905de32a46568877139701c40048c6b0a9e150465589cb18a606f40d68a249397140c284854f0a820124464c1bf030d21de17a8caa8fe3140c28481828bc718ac6ef42a7808252d210ec6050c56193203cc28d0fe100260048caa80a3140c10e400980f2329400482a718310026652800917f206bc09e8bf90056329403c81f9048221dc65e94b110da178c41f805100e921de01580790a062f84659860f040221b441f807b08721bd465b45e383f207ec4358867115e222c1bc82c9068209fc95e4009994a01e40048c930a0a30e40978235197218148e781fc868f0264070421d886a10ec21e8cb324c232da0fbc053025601da0b8d3cb0c9501e628382f3061e0bdc62994091951008602194f480171f740104009842a00241798d1b0bc50026281834710da20fc004860f0c1618343028cb3197a331465c8be1278230645fc803100aa04cc03b8075086a06b41c78c52801300241a28ca90a0e0d0493c4009801230641a38865217a08540fc8239194a01e410b8057001501e6145800b8a0a30e2004c34700f232cc01c886d109221ac457885110ca433485e81f703f221dc004800b195205c41a0850317ea0de462981a7007a488a0b8c1f903ee0d1c43290bd219a21b44248079196600e443b886b10a200240058be91951002e1a282150a9a)))) (q (q (ReplayFast.packedGroup 6 0x5040958dd6979f179c8e94bbf8642535497f4bb58376064c66a4b938b5a16749924b858b8648a25afc56921712d467d88ee316a20c441878fe5180e3a4a5a8cfb11dc60bdc7ca480f8eca06944074b49832a53f48dc4b47874241e2569c09529ee08e430b823e955f13e40ca8107265e20bca764a638d6225e406b84f921fe09e484480bb1cc5229e4db88a694c3004410592bc939b4e640db46958c121a5449749c985ee0bec78049759392277c0f681e716a10ef65c9897507620ef45a3497597aa2d0a359c6b3095525c64b889751eb20bdc75f497586220bec75c49719eca3aec1828f5292a720a4928903f0f3d130e15a805d09860524486492f8c1200cc1f9490d816a045a45bc72f0e3122d62e184a8913715cc20d48698b7e2f5a42fc5730ab920262df91a88fff1fa42e180dc8ff704ac3e2c2850692396231bcef91b6915965f686370abe159453147ab855a05323acd36b03091c2e2b2943c8aff24b4a0489be896b1edc3dc90a3269d1096008920e87db1ac406b84a887973b8417c8ed486a708a41b74321802647d216cc195177e469a00ec3f7002e307400e86d909a1069638581a505b20d4c55b8a2915c626343db83cb06422b921e5c3cb291e2b2a1e7c1eb13b90f2e2b48723104216dc3d1875f06e642e4a3089371282134c1cc8dc50f821a4c1f688090e010d4e16c870b0f6e16b42d483cb084a0bac2bf89cd0f560d4c3ac85b7079e29b456c81eb0ad2519c41089db12aa24142eb8a870f0e2b3c26d84e115a64d1456843cf8b6e17241cd85a90f460b5c8ec8a7d038a0ecc1c881eb116e27ac42e94e901ce48c458c80ef155e0f3c36d8fa119de12d447a47ab87ee005c4c187ab186d1d66592946914f515fe16c81a5079628d43858425144e476451b881f05ae16dc4b887b707361e8c4978c6914460ec42bf8c3f07a2287c0e28391116225343ac457f884a069451382d9079628d438591d9146e207c5fc4425a91e0b621e5c2d913122b0c1e58ac50ad2208438585b70f4634e41f783f110120e6438186fd09a61a4c69a85d687970b640d28a2513120d4e3db8321925e31b216cc1a50e1616b456f8ab914560c8457a835310020f2c566932905b10f2e1a983cb100206944558a2a87970c8457a87b70b5a0bac651835990b229c21a9cab90e160c8457a872315be0e6c0d28a2b0f620ea43db859b06a650245c2835886a71ec438583a9034a28ac55c8adf07360c841a98ab915ea1c8c2ba83598ea640221a9c1a514562ae456f87b10e160d4c16b8acd11560f5c66b8a1486a72ae456f839b07523e72190c1a51456264c19083530f6e29841754353864206945158ab90e162b7c1cd89930f620ea45308bcf15990c860d28a2b15721c2c56f87b1075216b440083210f6e2d24175432191562b3497e82d9a37229c20d2c3210e16069456f839b0f620ea40d387b70b5a225c651955715990696190870b0f6e1e8c2bf81a515c60e6c1ac82eb05b220241e883af155a2b5c53d837105ae07147c78391116a3d4c451835285b30d6416c8321034a2b8c40f87650e16174ca8f89a115ae21a444e8b1c834b0b6440f81a503d2566453741a5834a0d6616c83cb103e0fba0d2c3210e1615fc16c81a70f6e0bac21283d10f8a0dc416b889d034a07b43fd835913ad1fee1d88f8a834b06944cd47c585b2262c1ac81ed13b51096212889d0ea307a45364425903e1d940d387b7084a06942b9892f0f3d17f60f689dc8aff31a416c442583d229e2190c2d91572207c6318ac3266a069c2e982d91572207c3b2898906420f44a8f8869030a1edc3dc87b10b5a328c54e8989156e0bac55a83b11d3e3e945fb81ad068a1e646df8f251eae542a190c2d91572207c5af8a6b07a20c847e143598f6e31a442f82eb103e0f44a8f90a30f721ec42d6938103c24c341f6951122c20eb4069942a86432d7c5358ab706422a741d8885f15690c865af8a6b1572069c2d693151bc10b661908ac306421c2c3db87c5164a2b8c391837705b2217c1758bb515ad0b6616c83210f8a2c94571870b0b5a1e8c1ac8ca315ad0d661cd83770ade063c16b875f07624b4c2c2911e85b31edc3d887510bfa1c2c19087c515c60e6c59283770ade1c8c4ce899f0b5a1e8c55687ff162e172c42f8ad7031e0b5c3af949725a624fc4a085850afe227c45882d90b1237141ca8359084a1f0c33d890d28c91f163e283210e161edc3d88b2514f62b8c0c6932915ae226c4a989570ea2184c3fd485b83ce27a23fdcae3038a26843db85a9104255843fd8aad0d7a1b641db8b1701de075c42d88df152a4a4c269920d26362c044ba8b0c92a71f14190870b15c62c9453d932915ae0f2c1bb87232ac22ab41db8fc091370c843858ae3164a0e6c2b787a3287a2c723e2c32115e50dfe0b58af08643069c38585ad06422bd456f8ab923b22b34651889686430c8499a885f064207a45358321158a2ad41ba875f034e1c2c1bf87a307a2314c38d8dcd126d0c862b5870b06420ddc0f487c52a1229b48ec8a6e8f8b1c2c39185b70b5a328c4c18a6f28ce25544a989051232175c3c084d30c8e1ec4410928f226e1c1435583ac8643069c2d6832106e22b6465193a886430c842d68ca3034e4ea2190c70b15ca0e6c1bf85b70f6e1ec42d687a30b362b640f48a7d07a2324c38d81df0a92) (ReplayFast.packedGroup 6 0x40b49d28e688ffb1ff436180ed1ec525b60d090f0896b12d464f40cf88f2033c58e47899466513c56a40cf9616033c57043a5952631bc560436fa3262bfa067caf113363b543c48a79019e3e9459140cf819e1e2453c83c91daa06644cd91b903c653ec2a3836f074a2c845a48b1f12662bfc2db875d1756279c273896d04422aaa3c4c0cf0f12523c5914789874a2c8476a80cf1dbe2c7c8b281eb12ba279c6e2946715823d2c54940cf9daa0e9459087a70b6e266c56a80cf14f2430458f85690ebe47645608fa5032a2c8c4d78959155e279c26f84e7162a2bfc9438579232254940dd803d02e61e22557c99b23262abc62090bea1833b540678a7915aa0e9459085b72a0620a459189af247e25746e2887b1b8731bc549487b958221ec89c40cf95aa0e9459080cf1d0e2c7c9948dc3158142e63af8569076616dc91f8edd03d6258c26989e710ba53a4073809502a5033e56a83b31daa0e94590899b25f62c8c671923f03d62b044b1955d13ce217427c94e901ce033a76aca331daa07a453c81a121722c8c3b8882121e142e676a83a5164228cc0f48a790b6e42e458f875d16b62eae1e4899b2b06509c5d58aab217f2c549008afea1733b5451981e914f2406e1e495869dab28cc1d28b2115aa36fc6498b1f23b22b045ad8dc3a0362a4a649c99b1052324c1e88dc2992720a456a856b0f4e16dc59189af247e1d844ac895d09a6371464383990f8e1a4c5e343a5904e42e476a8a3319260e9454950b980d6279c0f58a78a14b4cbc08581e2a117036410792eea0f32e2425d503f98521bfa1d2c827074a4424a9b903e819f05440a980cf22513d2e1d08f4aa0db13e4358897927821c12810d40906d9324e6bc8997007a15ec32a85d50b86309481094f5031207248ac879b0e76324a81fc6ad0b864c641d287b50f6645ec9718c269cd739ac13b50218d5a325280dc6b101ae2eda807c8292a5d40360d28c089f5f199469c90a329a53e9641095009f4303648da4f99812208e27c7c4f5013655a27c2c30b06324a5a7aac4f5287d3d2e3c38979211243fa3facb550fe93cd6067916a97572eac8c64f25892e09f2787c11105893bae1e8880e9dab01ac5ad4cb3879232ca671c3bb038a1eb46714e8783d6279a733c81d1b8746cc4074d738db60f644084ce38736338a4a9c66d12a533be04a9234998f0e846134c37a6e248825ebd28d20192e762f0824a86ff0dfc5154b6d93fe1f92516c4e114591f860808e7d09e61f845b5c153007605425b4ce7d2696054a5b3ce671e1d2b4e2418cb094af3a1c76c83031f15281636c8939820213cc26689270b5653423f0c101004a4d6466393368d531d7c45f42578e1a1dd2035d127104e3b5c88483a519de01ac2e18c2509f2498c35687010c660fbc04a8ad3291619940a982b901aa033c01091850d6a019c1e493bb17ae0472035ccef074a295c4138ed70f7a1aa403582568fa702bc16d406b904e3b5c1f786a919de0e948848c3721a6012480d87050dfa179c56994f509e60ae403586e484af0fbc0d3811f012a2b4c1208665208e1f4c77a8eff1d8235cc30482d3005a2234445883d123a01d4813869700a63adc33982571c411f4e3e982d3111a41dc0f88dc318aa403a3e9cf831b1a182c62a8b9d10de3e1441b8a05204e3cc2354c7e10fa63bac34f83a512723b5c52b8827222a442467792f502d20fbc5b389c90d52437a5b3c3a516da2da45b591e316cd27264e48f931daa0c447d74cefa48e3b5a52bced7012e06dc76b932b19de209c88480d514ae06240c9912c99df3b5c27d8cef104e4a9a677ced70f0e33ba76bce5d1dad3c0686f8c529393272477083051fb53bae00b8e7d0ba204048804ed78f7a4b0c9f74ebf9e0a117a75cc0550c564c8a756cf4b0526389a73ec3f91cf93a7e5d482c08d8f17642ed86c69d270fdc1fc84c9002d2db61d18b6c9c0703bc58b47e78fce17ea5c3c2d71f252e062dc8e0296fb2ea481546338e0218cc38247e78b821ecc39a87e696f72dec5c38b8109c22df273ec3f71a36005a5d4c6dd002e2ea273ac62104664ccc825905712922ccc1b64e6d9cea39b47394e75a80239b6736830b05f23d52736ce7505ea39c2735c14f18521c02734c5a927864612731c28b1e0539764138c2a9b9b140cabb4d358eda34d40124dbf946629e40f48b1c9a6b0b9c38c4cc5998a2a0268dc4f3099533be27d91628d531aa43e987dd074a025456994f10cb248dc1af8719230131362bd8cd68f3715ec32a89ff289a1e6a1b1c1b529ea3132035c81b1f32442c3d885d3074a0e8c923809515a648dc1b1916f00d61ad4109857520da55fa665c01b00220622662c1e9147533060859044997f509c00b918c997b010c02282a8982f088460b4cb9833240cc110941306de058468f4cb780763cd47754cb3904a0fba657c0b903b932b60a281dc995711b49e1452b8b8214aa654cca91cd63cfc1838f32995332a473682f91e6d32a618982fb1cd11cbe92887dd0e5d28f60b281cc879728f41e58e64994b0f0c5504c9388de482a636c013272131a617d8c7098c700f40c04bed97d22fb2629cead18a60c441898e6498a73a4418d8ee0987f3f04743831b1db130de30b90d28e5f1cbc39d866d29b530661dc83bb14d12fe65fc8c191cf92fe617b82f91cb92fb672a85ae97ab)) (q (ReplayFast.packedGroup 6 0x9728f6c3c50b5d47ae5518adf07722be28e9c3f115e546f657a872121a518de72886371c25436605d90d896e71a343dd4b319afa2dcc8b28b30a36b00ec8ca51a98f4a1c2a8d3c575019d46461df923ea31f3b9c17b8f96a2f705849c64e8397963a0a891c195224502de05b8dcc852b0a54797517381ae51e242cc1cf10b145c66da81351c2545ae236952aa2cf20a492851639052494a859c03d02993b5e1dc8ed699bf13bc859922489b31b0c26c80ed19bd305e1e68c16a0eb0f4c0ca906b1ac241d260ac3c90baa305262bc57518ae53ea1a9c77306a545862a290e4a2b32524912514f844e08f28a5c20504792c8e1048b229697401c5a58e50a29302140db5139834a511a89bc5c30d5a40b44948be724ba1faa899c215047539f600b81011cf9449e07391cca243086ca5186c4a23f1be4377880ca23b4a2413e51198b7e45223d7c6f9048109163d782450725445606b94848acb06848308564a0db51f40a94e6b8d6241b406b8e6a9b87119c6e1510b8f4e4be489d429789ae0a5a5c6c04717191bee40e86fa9d2718b4aa14ca19d263282884c5ff07011ace2e186b2926b01ac49a45ed87ee17b2880c32521bd1f4e13287d2a1e300ac8e5492f890a24ba45bc763116d0cae19593428e5b00b439650eb8c0a4f7a869c0cf15e12f2e2ba8bcaa19b011cac750cb89de45c2860c6d30d9a1b6400b85fa9cbf491436686d31cbe005c4ff4b8387662e0a85fc5b3226530861798c208df73a4c37d41d38aaa074a2c4c56f0b1105ae0b59558a1731dcc8594a419482118a416c82d0666148a859c5570eda47fa852c19516b9428e3b59490a01b09f413986a104b9172e80685caa0eb06641e990a4874b1b0c1d24e8389ea3a0ca9540fd8ba21dcc07e4f63a6a24dc413b4e8388e220b420384f502ea3a0a66cc4691ec517b62f685f919b13ebe1eb8fae96ff20645bf501f832a49ba08dc3d90235302e6058cd0a01b14dc3fb4661903a1d9433087450e62428c806501b80061fca0d1c1a3044e0db276fcfc11db20c147c54b85874e46145c247418af61d140be957b177606dc68f8ede8cc315cc3a086610f2d3e3e34894c70b3241d487243ed89f20fb27b1c4d523d52f2e0bd8bca8d4f16fca6386a721653d2e86792509dd70abc3724c098db2302276fd3ad0f39302e0ba817b02151f8660587e09daf1b0cadc93c69dab05d40b34c9f8cda327c3ce4e9f8996005a743c5730e7a459a1adc56109aa0d6a52fd24702e60254a408a5f02a6005c9a645cb8b964992611cc230fc139a62bc93869ccf1d9c3b18b989b87039c2664dbf8aae19b47c7901e99b32ea41fc92b7002d26be0ca85d5250e21ec4d78024993f1d9c64f4caf8d86549a443c6c3110d32563b4953c989b170c93641bf832e01fc0df40bd829a02f4046934b23be308a4d7c9af28dd30ae0889280909f0f4ca9040f1909e03c2289d18f0a25304e114823a969319bc66c46b78db2453a353c6b70d4d1ffe35783a7040a4bac9778c27015e1ffc2f78011045e3e62591c5e70cca543221fc42109aa10fa590c1792ae515961b5856504812c7e9a58238963b1dc41eb8c12962b0f64371932f002e3302371c3d90dc604442ad81e28f7320443dc951095ff38ac8758f2e9027204c408855b23d92b868158c29195d123e24784990b5d2b5600d8193250900761fc801c958320741eb93651cce1b6400b434f9f123c541a78fb0935f169c0ee499b8022081c04692bc90f74a1c08680248d3f1aac332870489e31b64279810126a912fe110914b2066196433282e50bf6094474f44738d621bfa1d2c0ed097d0dbe0b9948284ab025411f40cf89e2266c1d28a79032a0dbc6bc8997169200f41e685011052033c590879b0f6a1a7c64a8c6d0312057c0ee89b70d9e11cc3488c2b04a9033e0678b0b06de0e9453c84f115c2266c5a483c90a02279ca818b2315aa1d843d68b1d09ca16d44148107075e35f45f2895912ba2c542b38dc515fe36fc43d436f874a29e457080cf16162c7c1b78b21196a43a40358b1d164626bc98889e70b6a15a488e436f963e13c41d28a7915c2266c0678b0b0b7a1e9c5608ad50ebe2c742b48fa5164626bc4ac84e509c20dbc4f34ac1819e2c2c2de8b1f09e20e9453c8ae113360f244998b1d15fe13849dc8a9311fe37141f3913b07422b021d2c3a5163a01ac743489388e61a421d2ce6915c2224c41484f1189a2b5459092fb1646338c1d24893963e2b8459084f1163a224c56a9329158242e459188211b85224e59087a709e2033c58585bd291e224c5918aff07761d742b69055163939a64f381eb163936fe277912099671db41b54c9f8cda0814a864c93a6ea09d260acc1516912eae279922c96b7022ca3f4863874254c23c4c76110c513c657084f116b62c846df8cb5164632cc3c4955515812d6e58e8a3315c213c46df8c931b7e406c2784aab903e3baa4b6c1a5237913c658e84f114662c8476b8b5a8acb0b8c9a544f195c21e9c58f8a33133625b458e80cf161616f42b28aab15aa07a43af8a79104226bc59181ed12b22a4c4f384d309c2135c57f8b15020213c44fe947a95572c7c519882103d22c8c53c875d16b6033c58594272b062c5455583b917c925b658e8a3315c22c7c6e18ac107360ddc39191d925ca468c6df8ad50eb625b45914aaf89d6) (q (ReplayFast.packedGroup 6 0x3fc441f93eb03f6183480483350e1120fe08f886d107e480403d48cd823e0de68e781f0835307546da81a91ff20de4709811f1eea3bb44668487922e121a466c11f0056474c270872d81962124243c88f05a50de612081a91ff236d49228f751dda075408f80df0dce401c06f924f1fe22a340f89285167506a60ea811f1b6a3bb401580df090e384c1bc8fff21d621b4424883f0182001c03a8077138606a430d90471d350de606f81d5090e384c6da8eed005618441bc81f103f63fc482387099d360c3c7de4379823e21b4424883f0182001c1bc4487823e493c0a38e510dea4a847ff41d59b6a3dd477680df0e12384c09a89d5090e10d40ea8ff10e5a3fe448b886d21d619bc7ff472d886a113c3964487a3a6278c2da80df0d26278427085671ff2175c47f86f50d5e235c6e28fff13da10ec24347099eea36d406f91d30e1210d44668ff90c6e278c26b89e5084e19bc75f48cd9dda1bd4396cfff24f243c2384cf751b6a037c3848ff90c6e49144f047098dea49747ff4385889e423206fc0df1c2640148e98f750e123fe42418a8f0e021c1413c827d070a4eb47f886092516136c58486dd154e08c46148f23051639421c2c0df1c2640143848ff909062a3c13e87050c2e0e1408f8db50052032c423907b0e5a081c33784191fe11c2606f8e13200a1c246da88cd27b63fc424283f115d923361c287091b6a052472880df1c2640147ba8eed04fa00c454788a9090a211c7f89077275a43ac7ff470989a60e1406f8f750e1213ec06f8e13200a494c90747099c2600a408f90051eea3bb430591d0870b3dd406f8e13200a0e147fc86370906278a1c2c3851b6a3dd406f8e13200a233413e93db1fe224bc38448cd870a36d406f8e13200a3dd44ea8a8f024a12149148e511fe213f49d69372870b037c70990051eea00a409a922113c627547fc8485245609e47f88435089e3ffc2ff8eb9070a3c8c27786fd1ca2019c157890c83ef11f457d40dfa00a3dd40fb8ef91ca2037c08f814b119a3bb465387c51e99233680287050c164a6a06fc1f70076038406e80af01be09d20fbcf75200a36d40fb8ca7008a3d3482f928f0e0a40147ba8db503ee329c7a6804520be4a3c7fc811f04663c8c02a8281119a0b3421a888d111220f4843901b00ed4a3e08f867b028e49fe9fd8e50a0bf037405588af8ff639420fbcdb5200a3bb40158c5510da219c41f888b03ee4a3c08f81471ca2014c1bcd20100e907de6da90051eea3bb462a886f11f621b441f88cb0056038413a80af01ba010c0238e9b1fe21cb47fc8379200e1bbc7ff89c3043a07dc791896b1ca10de66da8c5510ce222c43788fb10d622bc43290bd0c1601e49488f231ca20de47ff89c316690de6156905f06823ef418781ad06f107d60fa8865217a421c14c82351e4540967768f750076052c953927f20494a9e0a58269204b3d3493986f51ffe1814812843508a22cd47f8891110ce07d2812c2870dea3ffc27e958d095e3fc4812946303e94a966da8ff113864a8e016860303ee4c8459a52a19dda36d40298ff113862cea942c865000e09a4843815b1e9949e63029278a4bb3bb430286eb200e493c7f889c3166a244443381f081bf037c11b870481bf3dd401d814b28b23d3492e843508b2037c7ff8e51014a04bc2f0525d8076052ca2c8f4d1eea401427e925d1ca208dc72c8fff250a220294dcf75275a3fc401c929aa53b11f4788529b825e4742466d08d248a3fc401688cd0e59037e8028fff0bfe3dd402280ab028e037c1308f4d0cf64a5c791896b0df94a5e140862b0c9a4a4e47d94649d2701e4a518e92a52304ac43b528f9eea3fe40a082d28bc349bc166888d1112244c843824b0bb61784326526f850249ba944c0c109ca032248bc029109220fc48b80c0870b00a41c2944903ed4a1643a85e324df08c4791492f886a48a4304892f24de232c9459289024a248c7fc80a31ca24a147a6528da1d649e643788fb24f14a2e019813b08fe4a4406552898066553c1f9528588b2130c7ff9109200d49e659a92738dd6401a937c033090a24bc83e80ca83ab384c7ba813500663bb40f88b3b10da001c0ea526d826e11fc9f652659eea04e4709526383e23bb2930c15b200d1c2680286091eea00cc27e925d1ca20494454884b106e1c2480386ef1ffe47fe11891fea4bb08dc9b9525b9dda183c9c580caa4a73fe401481350c1212140658847109641ec41b940b0e123ffc917c6ef200d245e003922e84b304d49f18f4d0d0a00a421d8603166a3ae448889171e46219c41f90eb29ca3bb4728826304b1493e30d9226a48b10f421c8fff20b23fc291dc48308fe4014ac68ff091830a1c0ad88c1204948c609e8f7493cf27841fe89e6a1234244060522d850a3d32915c0bf200a09f4242920ea453120c2428ff908a23fc2910c4832441488e80384c31ca10e160508384a44304dc4f1520da41a3ffa907d08d1fe118c621a84fc80b718c402d821aa41b178c7915201835e3ef28ffd3d31e451d0e3a190baa3eb180c59a46018c02084a554cadf15f20ed45664a1b81da2bba4facadf15460ec4566441d8d1a544207bc0f715e903a64fa841d01d203bc50d49f593ea2d3c0768b38876f0edc5594637827604c40a0863681d703a40758aa896970a0414282871695039634280bb01ca) (ReplayFast.packedGroup 6 0x27c728812527a9002e051800a83e7016c06f849b1c2612547f880331eea11e4931871d10d9016e0f98705200a07cc7ff85ff1eea016c02880df08f208747098217200e08c4791862b03523d3426184031ca1085e80280df00a2016c0f98f751ffe11e410b4259851a0b2a10ed0051ffe11e412c821c868f18845d442598bfe3dd423c82311e4618ac0d48f4d048f098495782b303f508768028fff1eea401c10bc2311e460a34858910883e7016c0eac23700a1056609d80311a8a43aa02dc15900b61c120d4c67b05024b34a324159a00a3dd402d8ff901be3bb43058479014e3c8c030900701c239446148f4d0cf60a0434c891b123e421c83b87f300063a72070c13105162de416690ad279501863058381051a246c48f90bd20ee28440008e9c80b7401477680df08f2016c709827d0062018479180a71ffe43ac9f4886d0cea19ec42490071e9a032404f864280c300c47ba860b00a2037c23c8e9d10ca21b44379087109220dc5c88060814f08d4028406191520e049118f4c80b740147ba8eed0c16014406f84791a22345401d849702963fc401c805b1ffe3a747888bd710ca21ac43784350a1642f4428883711f644249e5869d0d32401c32587bd0b7619ec33b86790eee1c847a694392012130c4a689550ea6394447988eb05e6178c8988f2302b205b403081a70139016e7768039200a3dd43058d111a2a191c11a8f231d3a3c445eb886510de158485e9087106e0e0480380e11e9a0a043f9805b000e029c7de40e189a601c46888d15015e130c728828b00ae377c02d82170c5e110c46788ed06a245b47f340c380520284a728077a892030a028c05101c236d47ba80df08f206a47fc814100ee384c014872c80ef36d40d48ff90282037c23c84a104de3fc421c807708be2a3203bc02d04663c8c02a8077107220ec85e88c500f20fcc80385d92312086c1408f4c8353037c23c849509363fc4709802d026a032c423887520f6502c7ff82331e4601e491740519b6a3dd40288e130052037c23c813501962124447839c81c707cc9ff89f880a3401402880e30e021c140708db51eea08cc0fd8f2323123d343fd82811ca20af454140e39eea36d40288ff90282401407080df01ae09847a687010e0a22bc0708f7504663c8c14089d7057a0752028d00501c236d406f8479092e3fc430481a901c63ffc4e180512815038e7ba900501c6401c1198f2323123d3433d8281027a07ec93f8147057a27da0fdc3e9151506a606f84971fe218240708db508f209847a6867b03523ffc86b940a835303841308f4d0cf6037c06b8f751b6a038c80381a901c23dd41198f230502275c0ea82bd24fd07561f489de835348c46da40a78cf61824432886d10de42f484388cb106e085c3f98683080a1a6c1a6834b014e02a42dd87a70b25038e24b8ff10c1211e41c0891b123e42f483d807928163c8c1198ffe81c336d47ba80df08f23bb401580e101c6384c09a80cb108e212483b888f21d63ffc12c813527c63d3494882cd14323942071ceed08f2126c2508ff91fe210e478840e19b6a3dd4776802b01be11e48028e9d10da212407088c91c25038606f84791eea4014776860b1b6a00ac74e886f106e219c44580e11ff2050434c82cd0ce619ec13f93af1e9903866da80df08f24014776860b00563a74437883710da232c24b8ff128163ffc37786990cea401a06fc0e31eea03847fc8637043a037c04c89d481bf06a40fd80e101c6037c10e84351c263dd40ea8fff1ff218dc1318f4d0146178210ec1fb1c2603847fc81d51ffe06a4071908d24763fc421b8afa83f703840ea81a901c6037c137834703f5038606f80e30352038470981d51ffe3dd43759007046218a4791828d043a047c0a480951ca20fc444b80a11bbe015c0e78878843b08741f889de843b038c0d480df24ca0386137814b01c107560d4823701c506a67ba80e301be474c6898d171dda06a47fc81d51c2600c41238ff107ea4eb430d82a72b1a01047ff8571086a112430290eb27ca21b44379007109223ec33f88a9251208743268e51013e3c8c31386b50bf61db4a0242479dda00c431b847f24b507567ba81a91ff218dc77680e301be3be472881d51ffe18140fd8435068e09a47a68285014a0b3444688891226421c5ce864c83f73dd47fc8fff01c63be472880df23a656347f8843715f62bf438186dd12ca48b455241d581c63be47288eed275a3fc4307929a83533bb407180df204a384c0d4843508b23ffc302928c8353038c06f90251c263dd4ac68ff1048e498a071cdb51eea06a40718e1303aa3fe40fd8435026a121a12cc6e7200d07ee8468ff108fe10e457d41d583aa13ec6da8f750352038c709813513aa04d401480df04c607ec7a688430146421c375926083ab36d47ba80e31c26037c0d4908d1fe207547ff86eb04b2401a0fdc2630182028c7a641d58dea037a071c1a91eea36d406f8ca704de01147a6939f23ce394407181d51ff207ec22f8f05247210a4306867f0e05183630e87e70d7507ee3738233200e3c8c33e84b11d25075607181a901be09bc27d80e081c73dd40d48ca71e9a037c137804523ce394414280e3016203846da91d303aa3fe49228afb154a2eac57e41d5a11a39447ba86eb200e4a9437a8ffe835336d40ea81a91eea10d4776802b119a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc5c78aea8f8f2074928458b8e8a15cc64f406f8eee2dbc0378af2848b15c4122458989f2292a122c09920e619bc232914a80df1ddc0378b6f15ed01be3bb8b6f06b21ddc5b78adf00de1e9c1cc824513be4294869896518fa25540b48905036e300c04d858789ce2baa122c7a707324294869949918f901be3bb8b6f13262a2c5bc8a2b03da277c0378acd07ae0684ac288dd231a2b84069820f284501be1cc875f15162b7c515837506d2434c0c78aa307620d040f689df0f4e264c2db8569040a01bc0b4817f02ee4634122819f03b64af4696815100e2134c0d890f50bad09164c990610f8e2c7a037c399145607b44ef806f0a921564502907315de0914575406f945607b44ef8a8b0f4e1d7c1cc8375126e1c6c1b490d30762264c3e388a515d60914577810103ba0724037424586ea0ec43af87a70b6e17249de84db084223f445f8589113e22c446d86490b16161c5058393048a41e2452ca2b03da277c04c866f04791f1e1ba83410b6e15a410a8a0b1142229444f8dc5120a24fc3e385d712121a4c26986470dfe1c1435a880503c501be83081dd26961674a53916100dd2de63bb8b7907b22e740ca8bb1002e2e0c8dc85ad29fe50d25cec77716de2e0c07f829897070f640f081e30b5a156ca1a4b7986b22dbe1cc83a1166e2a6454a8a9715121e9c5a792470742261454a8fa51677567c533432f8e361c8459d42db8742491c04a832f21564af40a9814d003213e416d4b538af24cac04b952521263cd21e7ca6f079e2b8a5a7c16902fa31f40674b4382d205f45fe80ce967744640674b3787422a5451081e92a12299a46ac1ed152916e62f38b368ac70ff42dc88d48ac315842b14b3982d243ec1bf4b098f4a1eb457348d58842235257fc769248129360e28ade94970eac4bc90891cd50da639085bb25820da49a447fd8eba1ff2509c7ad0725274650989d0948f291c5e64a1d949a35f45254a1394260ddc50e4afb958e2bec5954afd94d60dcc5364afb86e62b6a553c7ad1dad2a96552954d173d2a9609e812f027234ea52dca5b027204f46a14a5b9be604cc6c1484d94b604e409e8d3e8e4b1eb439244e3949a0ed452542918522138c5ed4291909a0a4252ecda5027a3d9252dcd7f026637ba52ac3bb07822b2a51fd0d522b12866528882d149d28469978cc085230a445a14a0b8ebe4682192c32506d527de2068cde91a30f041b991a48ac716e446845138ac61c842dd8512938704c409d8d3a826f04dc6e7497594ba296c6db8a5492cb16eca1c494f969e2d4c3618b38907f16ec3908563129d19f633e883e9297078c50a46c99112242c364492f8a8a155c9df4917861e3eca396c5490e5923360a28c3a9197058c174426984d228aa41fcff31b5a10ec7f44797907e232c48b43f98ae61cc43cb43f787ee0fe474f483f919a374a308c611107d18be31782b12a3d245e71581271ed923366f881311c1d232e09d81251c8d202e1b8807486970d2c6c08df1026e3db2216c4c9101610b494c483fa22220fa464c66d0475231616b8a0a915f46748b748a98bde5442300c2ab0c01180e1308b6e843b087457f40a7814e180c6c048799996499a421c8431f6d130e38284c30df9217e152867506a1210e0d68e96907f34e440648399ed610e494e46038c063db202fc05f1295121e243959290131674ada46438c86374c0948d408fd31f9c3f447f18ae615dc84447ed8b361fb23f3c59b24311cb60ee88968e3b06dc44b47098b3a497a24fc493093d1aee6008cfa8d3b019c48646838baa25d233ec67d1fd610f46d5467d886e10e46d746798cee3b1417c8e5a8cef0bdc1878e7a8c87048c0998d528c6f18ac302864b267e4f7a317c41d2485189e281885e8c1b18ac3254603825a38aa22cd08d101242221a5c4590695178e0a387048bc346f457b45d99eae1e622c9c5d52b01143613092ae83cb477c0f2411d816a076c08e4487890e389c1408e22890f0a147314459828204d470740a7814e36b40988d52888708ec31f950c881f1a2c31f8eea880b46d412043f58e1e2dca1f4c94906d90e7653480eb13ad0e063de869686a318b489040cb808a013425540c7818e000c065434d83222e0a064c0b501910d2e6a0813b00190a6651589df04d307b4579425b9a1e341c2868c5c848f421c14c421d9d5a0a1c1428e4c8437050c7fa41d5ab3a075210bc867111607ee09782cc83eb18a43168f1c83e7182c9f38c5483ab182c1c04159886a106206fc43b25450326156840e814f05040958e4680b7047c089405181460322005cf7500163fe40ea8fff02b2029c02d805101be11e40f98e13027607d47a6926f01461fc406341f584c62fc48ff8e5083e73dd423c84a11fe208c430184371e46091c3158f4d0c9a49bc4878911217a231410d800107e505667768f7503aa3ffc0058ff900b6037c23c815883ab016c37380a78016029c0ea8702814f002c7fc805b1eea037c23c8eed014e3ffc0acc1591c2612848fd8ff0814f3bb40058ff91eea401c0f98e510262029c7cd8f2283e7002c7fc8f75200e016c02880df08f2029c791828d03f6384c25081f31fe207d47a641fb806204ec3f880ca83e709a44b282b103f5002e02d927300b607cc02880df0936384c24a8ff100663dd423c800b1e9a1a1413182311e4607ec146825b147e) (ReplayFast.packedGroup 6 0x13cc522855903361f82522c10120c2308a50ec3c914170eb41f34a05a11a4472172c2e5196528061d085e9042227ee3558c268417082c19f49f18742081413a8bb7015e3d54337931d181d271e2f885f52a1a1bcc61349878742321a4bfd0ef29a61a2c33f8274915f206445740c38242030a4bdc43924d9176632e85d88f2b1e546e5497587424e8a4b7c3a119a925961fb935a8ac713542b1493986ea282a33bc3090ced18be40e862e926f17fc59a411d80ca047234ec2ad0d390fe63b183f891d70e8484d433d87420cf219fc3a1067d0ce61d08338866f0e8419b43ad87420eb21d4c3a1075122de3d988b680430e8401046a78bde1a9a43dd4f5177d20fe4c381808e5f208c397482d874245123d4c5e91f1d1e6e6ab8bb48f330e844bf433b87420cea3cacc25155d1d062848ad486c700f41b1469590461e6a193c32717d9013e02794948cd7013c64c45f98bf234d2331c3a1211517b61e48cbe8b17121434a410b8222005c0854589879a161e1d083e68acb0e841f844e3874254c21d5c3af22ba27d21d3d48116290e8e40c87b107b626621d0c04f07460e9c545404f809e2a641d0804f15ed0cce35880d709f21c2216dc1952a0d013e02782da864b40e4aba404f809e281216dc04f15e505fe537806f83d228a2027c04f15be0e84544804f85b605fc02785b71516264c0378a710776071442c8a1515ea1d04aae90d30abe0c9456687611afa064476e896309a62174974906c864b434c2bd81990ed2418c8db912d02d2530c57591e3126d01be027817f0f4e01bc1cc832515ea0ccc4ef83ab15ea15a43ae87a70b6e0e645668aa91afa25644ae84e709ca37145758aed10fa20b48de43ab8ad216dc8c390d312ca31f44aa8169120a355c2eb85790b0d0cce037804f105605fc8c990a515d6162486991bd0be62bb2192c17f009e1e9c2db899322a2277c0ca806f0e82557484790d302f20ccc2af8325159a2aa43b0895909ce137c2728aeb15de2bb443d9030864b15ec3368b7482ff013c44b817f05b7013c3ca417f809e0a64037804f075620ac0bf87a70b6e0c942b58af50eba0b6c07f958322e62aa4576895909ae1384577902f15d50b6e3ae85b707322a8c2ca92b509a625744b18dc5120a38bc16d86930b162baa192c17f00de013c1d5882b0f4e16dc1cc8a590eba15a42b284e3143a25644ae896309a637144828e2f064a1a4c527858b8cde1c122b2c3ab009e29642b4875d12f605fc037882b0b6e0e640d09583148a0ee42ca92b512ea134c4ae89631b8a241471786930e0a18cc192858b149e4bdc3318cdf14a50eae1d5804f05310f960698b1e87570eac0bf804f0f4e16dc0378399145615ac5548acd0ec235f44ac895d12c63714482887d05b61c6c5758577193e03fc3d4917315de135c57643ab82fe013c03787692b060eac3d385b7145615ac55191eb21a60f94575856511fa40e43fc93c70d7a24e4577456585b6300a1f2c3990cd615dc8cc8b77129a255438d903911d6143c9e383fb12b62bba16dd3bd09c22bbc16d8aec875719b42b24325a77a13845298a5105b704048b9417f8756013e1d0806f009e05fc54d83a10f4e16dc1cc832505b62a5c2b48b4f07ca2cc44ae89631b8a241443e85d7065e49a450043e58f4e2d3c8c38d57019e15e44b28a8d129a255481c890522ca300c27389f0864b0e843d3839905b62a5c5a7924682ff013c1d0806f15360e841cc817f05b60c9454b90a5019e06543d38b4f12ca06ec4a689550af240e44828d7d180627ec2738b70864b0b6c0ca83a10f4e0e641e4906f064a41ac2d58cb7152e42940678195169e1c844b281bb12aa15e448290bf1402300a16dc8290f3105fe4b789c705b5013e1d093ef074201bc54d83a1009e0356ad38a20809f39f41d08b83009e2a5c06a85b707322a1c5418d7d0b2a25742698dc51c5e1a4c0bf918d07ca1c143238bef144105fe0468a6081ab0f342f6404f874216dc1cc83c92b0632fc835883f019e05fc0278a9701aa165454140d5a0de16ac1e4906b197e509c2698b7b01aa522241fca97107e28825c1c8292b4a0e841cc8a871afa25746e2887d0e36459a5bcca8103d627ba5b7cd7d23e62b623ccc66d27e61e641998d1e94d329a40f589d6864b066491b8325036d2dae51d81ed13dd2cde15e86fe963f13ec5d045edab5203fc2f6904516d6023410587ae963b40e48b293a89497167489f4a19a0c239f489440d58792035465f49c787922d6c65f483f8f4a472441f479580de2be22fec5fd14511b7e3a88a2686b30d6457a458b80de0e6452c8a1912e90c8e0f689de80df01bc1d08a95064601bc1d08b6f0b16540c59d466794fe07ac4f6458b864601bc5b78c510666491a037c32325f601ba191cb3715e60c8c44b45658e8a15cc5ba43238cce162c515877124360c8c1eb81ed13be264c2b24667912e162c90d83270cce4944037c06f15e9199e2c5921b05ca2c741eb81a106a61dc403785d3138e19c43338795175e43bc5fb92130dbe4aa42d38ca2938f271c7d748a5943e07b44e9458b8b162294502c3a1152922962c58af28f8f30e451c458b966e0eac03783a10b162bd451581e9178229c22c5c3a100de0e6457b8adf15ea28ac2db856b0b16434c0f689df0f8e1c6c9a4895511d6143c1fd88a5126f25e457648a58eca)) (q (ReplayFast.packedGroup 6 0x17bc18f417d95660b7410283a116820f345ce83cf0f4e0c944f48b2915ae2c0453d8d7d0ada07144ae896326de194c42e948102fa2c5ca7480e7174a2c3452c8a0f0d26033c5a185750f350c9655982dd079a0f3c3d38b410b6e0e4c19243cd840a0e84852953318de27ec5284393973a0f3c5ed85690eba2dbc4ac896310ba161c1f183cd0726276a1e6c1eb18a90e4e4e989e129d2138426d80e713c62e944f2432595660b741d08add165a1d7c5bc90a52a66164218fc6472a190b7616e8393105219b4928831f03420f249628c15148a54fc8388b95002a465218fc3931052494438d866d0bb20b745598835064a26845948ac315c62ec456b875705ae0ed43b08a35210a0dc44508f8b11320f3418f81f92a190c962db83931052494438d85d905ba19b455985812b0e0ebc1e6950d16d6321c3d2839904da21f437e83251299160641487572b5e49541f789a712ce26344ca875b075e159c3e1439385ba2acc1c989a113d22ca45928ac30eba1c8c2998ad707922b8c5d88649146a2fc41bb910d25a64694661893f0b0216f41dc86bd11b62c3455691970d62480c7aa80e7162e55e4580464987920684891882f265e15d446880cf02d2144a299cb2506e614cc571439387260b741e481a1156641bc0f1882f20d64cbc1f38c17073219242fe89b91bc22dac1dc8955178625b684a946692ab2f344e7837713d519269678c57019e19243d288d102d252fc63e8ac491a327346ab464993de2ba45648b8b160d0e4e55982dd07221e944ec85b713ba0654aaf88d10c920ebc1c98ad916061d842b39570872715a41c991a506e62ef2324d1b907ce070c1cc864891a32b1455a8bc9156e2aec2b483b50f87139c99e464987262b64a968ae487271c8c8d1887d06e62554567890509a10e4656e8ae918022b2216ecab305ba20a433683931762192453d8ae3038a2ca41dd87a5158626843368ad70ec20b5c42d839124aa446c733895d259119268bc885a87272acc16e9587075e0e4c1cc8c86872720a4928871b10b62de492a87a510fa1d6c6c842dd9566234453d899d13d2267c5948b2515861e943ae872315c62ec41dd81c503ce459451a895d12be446c6e2891907220e4c9a490b50f860b7433d85bd019e1a4c586896d160215b43bf85ff0c92430a468c8d1156629a41e383cf149e0e6ca8c4a6991a22acc42d83e719720e64527cb9d16f229a4a8c875d0e4621f44a69039256a524c53748d19566293c1e0cad714f62ca45928ac3222e0f044688b8306e6257c2b688a31602457c3378b7095fb29f457e8b9e956720846378ab2968319bc5a04ab39042566455949d993b227a2559d48f15664bec42d4bfd867e058419c49dd93b207b42fe8de1193228da4ecc9db13ba2ff44ec4baf95ae29ec5948ae319c62b0a559cbaf149f293c0f5951914de29f48ec8a6c949f2acc4ed44d189ce4ee2217c4d10ab210bc49844d1a06a13442d581e482fb293c0f58ad7175e1d7c1d0820502fa164606785bb0b21293e4f489db0b6e2acc3af83a1040a16440bec57502fa1e6a2c8c205019e293c390950d0c8e16443cc4b47968e06949634b8b89ce2e2a64cd1d9144d16460b485908cd705a43354c938776329263fc667164d31562738a7298a31d74390948d23b931262369418987716948c2863d0b2530e62da92da93f717a410489fa984f36340978d5a8e171e9c3854751975e05fc9d4875123b230e24d1cad9146e513c596498b9342268c4c6898b23b22692385c39b0e150d363d6834c984b0e84009820f01a640321a6c7610699308e0f48a6d1502513c5354c0f87361c8c8d18cc497f7069c5b581ed17f530068ec8b2c97fb47644f54bfb93d64b5c4ed4bf18ad615bc5924bef99c6289a5f6c89d14d92f6e1dd83b514d914ce1da92d90a66469254fcaa1153e0ee456e4bcd93de27ac4ee958925e227625e1c1ed146d2f065978adb158e513c51c4bbf95ca2b9c5748ab70e46468a5decadb15960e6c55a4ab393da274c4f589dd26522762550caa107620efc5744aa195420ed45594bb595ae2ab41d88ae297632c9c571839b15852ebe53d8b2715ae2b8c561932916492eae2d5859d094a09bc2514ba3892a3c92532ce2514c92e867128a38832306441e090f7222d2e7e2b491a4973b2c944f581eb14f92e3e5e18a38914b07ac53f485b914a2e8c42d8a34914b229453d4b7b970615a40f48b7a97072ca456b8a35164e15bc4684b7b9476289c4688a3896ef1bcc6098b9885db0bb44df4b7181364ac207ac0f5019a093c684497f8bd217bc4bf4b4fa2860cfa4bbc963120a14424b6c9771d050846410896c840709f413c821104052d0604d8c0e966b0f8c2c34b31874205e41079099067e00ec867825104e50b7e2ba82df16424e5a105c17904152c7e434842f22e92b56aa28dbf24a1144627093b8887f14445fd843e955f20bc5a081e294c30e847d04a59992609f2529cc032076339a4a9c3cd14211d5e0ca955f0af635e44148c870bb219b4698895324a256a41d6950d0ec60e3c3108e6704d617ec3ab86fd0d12147c3678c4894a3271c3a789748023004400d883e87e30eb41f84a4f8be22f3c4ba49cd939a2ef49e84a1987924cbc0ca8a190bda06dc0218049048231fc1f748698a0621a2522c57322c5207e36a86cf16d9203e40f880e8fc3) (q (ReplayFast.packedGroup 6 0x458c2b980cf09fe16ec0ff88e310aa041c53d8ae3031a0eec0e28cdd03ae119c073900f1a36380c556426d94f62b8c5d88ad706e20d3200ec01d04d906fe00e80f500de2ca4592856f14f62b8c1dd83a4803b03d400e806f020e01ac4108c1d291e1d4492886610eae033a07ac01d00de28d200ec06f020e025491b8d31053e2c940df8399020e491c0b4801d00de144c07a8bae853f0074136c06f165106fe0838095246e34c49238169003a01bc03583e7164a2ca41e083af11ca03d68d38cd680df041c035806f158e16dc03781bf020e289407a8ac90f4a09b455a8ab7266a56942f6958320de20a41f28a9d06660ee416e426d80de06fc512856b020e07a43b08a6b0fc22afc55b83b512b2136c26b867681eb01bc0df8a252a124cd2037c1bf020e01ac03780f5165e2c24136829f0fc2560c8378b1b15620ccc361829716210a7e083806b0f8d09b6083806b00de03d40df83ea81eb041c035806f037e54243e3406f81ea01bc8b18573019e20a4ad2839124a21c6c2db81bf07ee403c14f406f8722041c07a866d105201ac2ec81bf00de1f84ad48c87002e02f6a86825f04da09ac5e386fd0dca1a2405e81490d6a30ba037c72b143e33143958bef00dd0e4608380f5105249440df9509183a523c33080cf0722287c5f68a6e872303d4a47882924a2203c1d795090e3606fc2db86df03d222e451440f5820e06fc262851f0f3603d4ad285ed01a60234103942481eb041c0df84c50a3e1e6c3f0801707221f0c41783af11320fbc997930f01fe03d49a5819f294d20be2b4896d234a0ddc514479ba72a287c5378377181d147e083806b098a06fc0e78cc5272a2dec391851f124a0e6443e894d163a05fa28fc723039e16dc0f4829e898b041c03581bf2a12523c3cd41bf820e025488a806b037e2f4491b8d310f0e491c0b4801d156e20bc55d8ac713122af416e91e3075e0eec0678f3d14d50b765628abb15922af42b4875d0f4a41520dfc10700d6025491b8d310f0e445400e882f037e2b9c5958b05162226942b4875d0b6a478427080cf1dba407c53f41bf820e01ac04a92371a6244543c3801d105e491c0b487a5037e286466b8575019e45044d4822115ca29bc64988e4837f041c0358095246e34c488a8787003a20bc4c581bf05ba0ebc44c94cd17b629ba16ec10700d6025491b8d31003a1e1c923816910b60b7480f80ce837f20bc3d285b714aa234467188a511422efa00ec107012a48dc6989115248e01ac2e9950924ee208400e948f034a4bb44068b2313364404a7a92710ea6147c28c8175037e529c9dd84c491a32b645678ad10ad24c4482a48a58f4a0dcc6e48b0312ee2c3a450c7a51b9206444af8963060224644828b5f07872c0c2888b0e853f288c5148a1f14760f0c1cd87a7269207144a68855116240e450992b50ff214f414f81d6913b20845a3456f964a041c2b7856d146a1e1c5804533820e01ac59395090a662ca244cca9f15422b2a42dca7f14d62bf4540482f965e2b245968ae9160e2c4c2db913b1ade1442171c20528760b8a3e1c9a315c91e6e0bf87512752287c9948a268eaf2b0c5718a35164e227456b4023802a008c0b083e88e57308c0bf46a5946207a453b43f7a66a1c2c0bf439787ee41b2171c2d505c60e5c696942e8cef2aeca5d8abc873b20d488182ea85eb39e433b830b05ea395a075c39d01d603b453b466b9b1e0bf46b546678b821a92324c5a50b4218d48c245fda30a4db20b5c5b302d517de77c90aa8b2313a48b545819272191c89941079cba041a25fc5f712fd0f261dc83a586ee46920bec2052265041e0be8107105231ba0bec3a502fa2c9c08384e30ccd0e960be8ba102fa2c9c08383cd0ccd041e083817d14ca041c0be8b8e820f041c0be83a5164e27b41e48c1511490f265738b2f13da269459585690eba199c1e49123126632e42ba8b051562033c27383b929e50e96a47810782fa2e84083817d134a2c9c3ab8666820f12fc1d2817d16562b1c57d8107019e1d4c3938fda897f0e940be959918fd0e961d2817d17410e9641084bf02fa041e2ba89a513da2b6c5978ae718fe35f40ca923512c20c7c16d955f0376024446f8107160a05d41d28025250e2c6a25fc17d019e2b1c414875313da2b6c5938b2b15f61d7c2d987271eca050c96d43eb97822b9a1e7c5f10cba1d9ca9d43c7a1b209721c9c9bf21be24b218fc0852b550b7616e88e50ec22b6216ec2dd23b623944ae8ac51606194c395959485bb16ec56e8ac9165a0dcc395914683cf2084637417d85ba0e8464382dd07420814559817d072626844f48b29164a0c7c3ae8aad15c627ec95a83b912be258448c88df078e28d45f881e714f606841e483eb05ca0d4c5bb85fb176e09d4129868b13e22c0420283a50c8e1be458b8c510efe4d54067871b021a2d3a1e3cab307262ca459282dd078e05f21c9c17d05ba0e4c271885a87270b74559817d0726138c5ce83c7840a0e842c39187124a0ebc06789fb0cd623921c9c9ef03d6138c540431f878e12fa0becab305ba08140be831f16522c945718ad7146a4c441da8d7d031e0dd496b895f0e36228c192d10f06710c7e559817d05ba2dac42d87a50b6e08141d085fd18de0f9ca9983af2736271c91f876112ea25744af871b1b8a24643e08bfb0d2628dc66385690efe) (ReplayFast.packedGroup 6 0x36e54a89d5273a2a5406d8a870317005c54540db952a15a45448d7d12c6241454a806f13aa07b45108195250e062c9db85d718064e1454c85b115262a3c3568bcb01b62f9a0c5ca9513aa07b4510806f09ce39a454640cf952a15a44ea80cf151e13949c288fd20722a2c00b8a87031656ec54d418b90422a2a076c6d91055033e54a806f13aa033c546892909d21bb40f68dc71441033e54a8a8b13aa139c06788271531033e5458017150e1d7c2b485b7276e240448c9497150a0e844108a9b07ce1e94998406f93aa2a549ce89d5019e2a4454a84df152a2a2c00b8a871506261454480ed153635f44b189050316300c3de8a9300de17044a981951ac1062e00b8a8715120ed43b08a99075a16dc99e856903162a5a076d1ef1515033e54889d504fe23545108a9503d6299c07680cf152d03b64ea80ed1516540c60a8a8915362a1c3d686c30ec23ea4ad78a8c819f27545488a83032a2a2c5448a950ad2137c00b8a870ebe0ec40f38a9b196a0f4454c8aaf23b24edc54288ff16ba194c067946b036d079e26f87ad0b1a47e20dfc2d903b24632067c0cf1515064622484550ab9063671c8e490ef6393a0bfc5d5142905f63b985f12041047611481990ee617c4883836d281244d2083c107024a04c470241079c7a04ec6e840d58b8206646b0406f800a4fbc1ae80d4802f01bc874801680df005c0358106802f005c0028a98802f523c08e806f019e001454d817d074254c45338a89002e0eec6438a97293223920bec00500de2a6c3d2811d019e2a14544870b13525264510411d8f7a001450e8107800a2cea037c00500de0e84a98918727dd03be08e8a81076e2ba205ec7a5052d01be52287bd000a08441d68a89150a2a5c54d896d07720eec541953314cd00760f68a20802f00145338beb000b0014083806b164e005c1d08c87000a0074a478b290f4a041c00b886314f626841d08b2515c607141dd91f312ba258c88d885d00de28d40c681d701ce24948b98aad161a03bc23d8b17019e13cc0a880cd040a50ec1719143066d01be002801d291e2ca4083801710c629ec57183bb164a47cc4ae865307421e1c8c389251602298c0678a0f16190076002801715ae01bca848589130e2ca45da8b25247e257c48c88a3017a28d4102801c817b01bc083806b002e261c1e6406f802e0e84643800514f62b5c00b8b2515c601bc44e8b29017a28d41ba92d703ce064205ec10700de22740028ae3164a29ec56b83b3165248fc4ae896310ba53a40739173161a11ec067807d002d01be00b81bf166900762c08908800b005c1d0810700d60014a84858909c6261c44c801d16562cbc573856923e6258c482806f160a298c9bf8b10803b00140839509002e138c2c4889907420f9c78589870b6e00740bf8a63017a05f43d288d1247e1d840c7895f12c62464451890507860dd45ec835703cf1c6c16a8205067105f600281072a12005c4c384e307420f9c2c48f0b0b6e00740bf8a63017a226456e8b2d16262c1c1ba851109c223f4354889f0c8e05f449c40bd947628a451b80bd0b2905fe0028107002e138c2c4806e803b16dc00281072a12005c271858911320e841f38f0b1cfa261c8c990a5003a033c0fb8c41165a2b6458191f11631001600b83a1190e0014083806b15ce29fc5958017074205fca478b2f22ca258c0f4890514721e1c8c38925160a033c5318c0309c22c420bfc005020e01ac3e3810700d6001453f8ae715b60ecc59589a5002e161c0f383e3165e47cc4b1885d29d2039c1029247012a4a540b994a6823b30646498a6e800b0474a47810703fe4e542b485b7002e0e841f38925075e33143d2875d23ba25644ae8963120a05fc0028a6314e6144453a4005820e523c66287a50b6e15a43ae895923ba25744b1890502fe260c2698017074224946128a01000a091453a92f714ee435421390b9129220cc693417f89a6041c0bf8017074224940f48c3504da298c05e426d820e005c1d08925184a28042b48245145e11ec97b80cf0d4a42e451f4245802e0e8408380d7290a25e4358917304f2115c81f41ff823a523c08385b7002e0e843c391870b0e249453180cf075e157c0fb8b2d14fa2b9458183c3161e478c1fe890109c205a44698edd036e14ec8ea41f78abe16dc39081ff0f4a1d7462891dd18f625644ae86530a1e10dc0fb41ff960e17cc589411d802e04740df8107272a33143d2875d0ad216dc1d083e7075e1b7c8ee895902fe257c4b188a310ba081487f81ff143e4c4c96b83750e360c920ffc1e929d2333c05e41bf83ce005a08ec1070b6e005c3c381e70b0e0f8c1d7811d037e2b9453e8ad916062dbc3b0856712c63b7448284db078613b458c41bf823a1e9400b81070b0e0ebc0f383e30b6e15a43ae895909a6297a08ec017020e161c0f383e316b6269c1029247012a4a541b740f589f211ca05eca2d145d01be1d0820521fe0914693401d8742035c87f84f912f21ac48b98459211209e408e8b5c802f01bc561806f020e01ac593810700d60074a8487e1002e03d4414866d0bb2321cad295a9017903d60df801d020e542403780f52b062ab4592856f16520f2457141bf803a041c03781bf0a0228d20dfc107003a01bc07a8a19146903d600e806f0a662b5a00ec06f020e01ac07a81bf105219b4904801d04da)))) (q (q (ReplayFast.packedGroup 6 0x2f1c37f881d0d0e1b9431e876707da168c41482070fe2164a343c0f301f21a2434384a4910f434c5798aeb15462bbc4438af88cbf05cc92344a58baa4c7c012865f009a1292457c4e30df9199e1e986ae802f199c00b40f581ea005a452d4c1002d228e4fd801691432c8c00b489d9756005a44ccc25002d218e9858016897f12fc00b47218e42005a42eca61002d0fb61f6801690b7296400b48539746005a36fc6df002d210e5028016907f280400b4833a2e6005a417d115002d0e5e1cb8016905b3d8c00b46818d02005a330c661002d1ffe3ff80168d3f1a7c00b46638cc6005a3ccc799002d161e2c38016905325e400b4827a496005a412d2d5002d207e87f8016903750c400b480fa976005a3e5d433002d1f1ea2580168f8734cc00b44c5898a005a3cdcc1b002d0d0e1a180168f0f4bbc00b426f84de005a103c207002d083e107801684d709ac00b426184c2005a132c265002d036606c801684c7098c00b425f84be005a128c251002d093e127801684a7094c00b40d181a2005a102c205002d1a8635080168d631ac400b427784ee005a104c209002d1aae355801684e709cc00b40cd819a005a069c0d3002d1ae635c80168eff06848d745fd8bfa005a2e5d0390b95035e06b80168407080c00b47638076010c4218db08eaf39444028e428ea3065459081bb063e05cc08587379d0a0092399c5d90f391cbe57182d715ad0c967db877b1ff5091e1928eb11d6a0bec7594211815a55420e2d0bd048d00760e2801c837f08440df464984221922333c2110ccd17f610885fc84070844101410984220422217c211085d1cae1088c3a8e4b084458f47218422548a385c21126f50b7e10882de8dbf084459846c18422207a357c21114211ab610889f68c230844308442d842210b2354c211115d1a9e108938887d308441f445938422164a0f2c21103c91a961088f4a8d47084483a469584221a9a340c211170919e61088c0a8237084408d46778422407a330c2111ccd197e1088f348bf708445b645ed84221a522ecc21121e5175e108872e8b77084492644b5842212d22d8c2111e79166e1088b328b13084441f458784222e622c0c211188115be10891808acb08449a5453384222dfa28fc21128a5144e10891de8a230844aad41d38422074a287c21129b51406108916889db084489244e984224872271c2111a7113161088d2c88f708443e5447384222fda233c211192d1166108920a886708449dd441184224d8a1fbc21123190fc6108865e87df08448d943eb842249621f3c21112790f96108918487c7084439943d1842227fa1e6c21122850f26108882c878708444a143c1842244421dfc21121dd0eee10889308773084435143b7842217ea012c21100490ece0c981c08763064c41843ad8c2a09ea1d2c181030a012c5cd43919e02272213ec27d002d01ae5a8806b061a0c247784005800a0ea21b7cec11ece0bdc7ad435d86ae31d467f830519d10d5e1ab8c6919150d5e17b831119e90d566828c9105ee33e21a6c199112d0cee2bd879c86670ccc70483051bf90cce17b83111bfd0cbe5f491ec864b0c9479f82f71e6d0c9618883051e650bd617a83251f1a0c1c7ea432585ea0c4c17c8faa85eb3aa473f82fb1d190b8e7658ef705f63b6a16ec6af002d0b6e0e1952c85b31114219429f9726005a14bc2f50cf109d613a8016800b00141d6427b8b364cea13cc211257509b603f8011036d091660394090e2e1faa008c21100320042114c575042b0b6c108c1e9132507fe2b3937e83ef238400b41e9800a005a0f3c279002d06c613d8016831711bc34084a281b715a462540cf89c246b203ec75d0abe1eb40e283bb22ca25744af911b0ca624648218ce51f0a4aca035ced9062e3f0200ec3bb0e4a47ca00bca8b00d6007400b8a6700fa2a6c39b807d15365704035401786aa01ac00e80db1516033c00b86c0819f0ebca668a191131005e00b8a9480fb01f403583af141501f603583af10362a2a035c07d152e2a2c414801d00d60fc203eca8b152a005c543801d00d62a642b4875f019e036c54d806f23ba25744af86531232214c4519497150a01f45108375031e0cec49c890902d2085432394a9036101f654a8017150e15a400e806b1532525c542875f0b6e26145a9832f151a1dfc21b850f00f9036e00e8a8b00d620841f840cf951e2a2c54a8017150e1d7c2b4801d00d62a648f48a8d09c2144403789011536246441094970aca2a1203ec07d152501be2db90e2803b062c54d89d5152a01bc54684e701b62a1c3b08567003a2a0c1df81e9003a2a0c06d8a8703162a6c1df876113aa2a540378a8d09ce159c0f38a95019e2a5c4c285b72b422a620f4ca930b66079e99e8a888317275454a80cf152e07ac533818b15562a2a0c5ca9513aa07ac53383a1019e2a5c8648a8a81b7062c54a406f819e2a5c2bb806f084e036c54a85d113aa26140f581ed14ce28840ca89971af2157401e8509135d036e0678a97152a27542ad81ed1442036cad68a8c81b7007454180cf152e1d9454d875b13aa2a545458a89256a258c48287670ec626142b384e72772300c9c28a9915262a3c41284110e7a313200eca9513aa4e740378111152a275454593050039033e54a89d5130a033c06d8a9b03ce299c0f68a212a022a2a0f3d59f1529) (ReplayFast.packedGroup 6 0x262417688e0914b156c4a54841877e47dc1e0880c886310c468e433986722382181c75d10810a5e14b8e7885ff0c0c17f8c59062a31c217fc2ff05fa313a3cfc2370f3d1aee425865b8d1619fc13a430399da31e41818c5c8b230e6c56f45238a461f542c845fd80ba00922c5c5d90675153e0f489de89ef1a2c37e44a589fa1c02004c4f7094a002428192390a9e19bc11f454f8b4614242cb845101121c8425444f78012140c91c85a30b2e2f8445244a583d20024118804d094a348410294f4894b140c00484a524710c360f48ade81e30a1472c812b00a603c44414009840a002212dc1e9053100260f480090136026414c400983d225b427b843504b6097c004854f0a82152c23086170a0e140c338875484b715042a584610c2e141c28185970b1625b4690825b061a2ae22c5c5350eaa1e4432d85fc861b0c34632830b19fd0c36186831918b5096e281825b0d7628ca2a7c92503d22394283850907520bbc3de854f1316263433d858a931b30446168307183d262e6308d37060e33ca2a7cd2b18be0c1c67844f783d2152c2a084f70cde118227bc54b0a8208dc22d814b01360a62252c5a70b4a168c2a785970532225c27b906103ba03e4252496d809253d2199c96d066637924c4c92d17fa05844df88e0930f3b0c6398112930b16f45934939887a3ae219ec33d1d022382152c2a5127124b619f892d11c1260e1e6896e827f27e4990813e8edb3f943b68fb092d738640948d66852b0a547b4495b8076010c0db492f8dea09f246ac6bd19411dee26b91aa8df717bc2fa85fc89930b7433688230df910b660485a9103a1b6437d84c9125e10b22b1c6930ac51db63bd8fde8d5b432c2818571244a03f43b686ad07e2256a456c46f076d023604683f687272ff41c948338bd220ca0bec3a102f9008e00f80228aff0bcc2bf40eb823e03aa42bc1e929b9212e9d78274908f1974609426783d2099a3d0c71716e51a9e01c94708d3f1c441db43ab87562aa22b0c5cf10ad10b621686a686b704f41ad81250ac1080e2c382028d0f1a1c372460794362a8a219c0d906ad049e4db8380820f041c6f78e29024e3d821b2c05d04f104b6096800d06ca23546a74357840e09f209bc12d001e23541ab8d4e825b04b409b43938afe0e4c17389be880b1ae425343818156019c012437d8cb252da1b2c35717aa00321abcbd513850d063b4833a86630dcc56642e3909e0f1a089c9b1070225b4132824712e232f415483571da60bcc0898ecd1362099412389711da62494767860706ca3abc1988287050a3b4470d896b0d6a0b8c11a83411ad2050c0d782d3111a222c456891d180a0df21b2c281066342c43d04113924a3b3c33d86070ef60cc476881131d5e0a04306862b2525044e32389251d9e044c08f83650f8a386a1b2c1450481044e32389251d9e1a7c32884350f42246c8438e591c3602ac15d806708661ad48578113048210141b1836523711e864928ecf03d2409c3de83a883f722240fd469f8cf6243c4889087123a396434c8e1b08f2568a198c67b0c0e0a1c198890f122223ec843891d1122396434c82cd1c3611e408f95a287030d5c4d889251d9e3b4c4b883811da21a7c76687a1096f20dc25b47a18cea3b4c30382a90d321e8423c84831d9256cc171469f866223ec25bc891096d0e064d8897106ae3b4c4928ecf0c0e0e04766877b139205c437882e282e3120c09d80c7108e212c489883702e10e0637689c886af0d5c4b689b1124a381c17b83111eb204e4305803123a10d5e4d881e907520c4417b89b1124a381c4b88265048e0d5c34f867b0c160e0234fc60b1236247c84390771cb24fac71b8ef91b250d5e4d889251c0e0994123867b12e232f4154860b03d20bdc188835708f20ea43de85c3238e246c48f908720ee396480b81f127d638dc0018fa71b26466c02e824b02b6124c21982811f5a16bc78990410f9e1ecc31f869f076d25fe83b8e9c92f325e418882f719ed25e664682fb18e525b6199896c90f334041828c768baf2fe452b43eb83d2095644b857b03d2285466b8255075215ec1d0882307d6175c32a887892ef0684465496d9bc60bec6f44967877e20523bfc5d50efd257e21b8d9c830f15ec0c34959803201b42c940bd95f22bdc5768af3017a2bba4aac6e9242620aa46ac131024e34f2096c12d11a904de6eb8141026d184637386f30c21254e0f48a1484e309c480b4951834a193a4a6c06726b925265f4835c9287250c7308ef706263b6a4a1c9431d4a0c447454943861e0c6c7e7493d83d2225a499c6dd1e1d24c68058eef060a3e7a494c4e509c22782492c1e905ba0ea243cc879045d09563368254921305d401241918c3e530c29a8190879f179c1e748d989f6254221fc46911b21a4c21f48e5874223860f48ab891ab2f546eb81211be90dc65158ab906e22b32468c60916ad22e628981dc906717bc237845887db0fb4419480f8bb2189a3f8cacd15f228ac55c944f15bd1a2637f93cf0e01191632283b687db0fb42df8829101e42221f6c6b109f20fb434486fe8d0f1964a0e43ed81e603e410380250d0e1b4c99781e907da040407383af101e160e5798af515d62bbc2c18af88d0f1ac427c86870e0a1a2611b882e8d0f13e434380ff02021b9406b8819000a206a1f6c6b1020203fc07984f90cda)) (q (ReplayFast.packedGroup 6 0x114c1b0823882ff00bc1e588e482bb025498e405391660e3200ecaf915ea2b7c00e8a70805f014c017871111d500be0f483a900a60e840ae90df02fe014c0ae8311005e07a41d082e911ca206417d83ab187e0f7c1ee80ff13f905fe029815d07420c4401781e911ca437c37c89430a9e0bec0a18ebb184239ca0aec1e9005e0574029817f035a0bdcaaf829882ff00bc1a681e902ba05fc3e787db0fb2014c0c585f505ce091c05cd01d0171091e17c8247050a009217cc2270472021414c428581aa0a62123c2470532256c7cc942904ed091e1d08189004a452414c418b805e0d340f4815d0f9e1f6c3ec80530cca0e84a0482ef05f20a64293801f002a059420d81bb0a863a6437c8659076e062c34780dd04ed06b62bc829882bb091c3e787db0fb2014c01781e9074223941a69403035a057444b82f90baa20641428307098a159405cc0b904ed0c1e2ea801f02ca0b8c6568276850b08e4a22835f23d630fa0d6c02f0fb2014c37c83a1035a491a123c7d900a60c4401781e907421be40d69247095a23920d6d40302c250240ae84c50bea025413b814f288a54420aec16116b250241908c63027709dc2fa944504b9014e00286ed0f9e239401787d706ba091c3ed813b0fb209dc80e82a9062207a4332865900a64054a6383b70e32151c2cd88e505520d74123901d202a32f40b483a1022616bc2498b9b132d044e0af94d5063e1c82029c6590cde001440c86ed0df21f5c472813b005e1f6413b8cbd048e0aa43e787db062207a433283a101ae416408983b70e32151c2cd8b9b00a64e340af887a822709dc472835d048e407465e82a907421a4444985ab0b1205740d6809507ce48dc0a9811301ce03fc44341ad91ca0aa40ae8897060e07741d780e70b0505f614282871c7d05460af938c8277239401780050fae1f3c3ed831103d2199412686f90e3a1c640a8817d076e04ec9e8846682fb239431c836708cd054638e871904ca239415483a10f1e05441db863902fa4fd418981ad112d0546472897104ca0ccc123835d04a21a3c0a883e08e3b23944b882650666091c1ae871d0f1e166c128868f205205462d781d902a204e42a7478f91ca0f7415882fb020e1d660a8854e8e3b151c472813b0b36119e17d83ab1dbd04ee472897104ca0ccc123835d05520e84128868f04a616bc0af89ad0eb2119c2a791eb027624c2274c3c1102909b613684c4870b15e42b88184862307a441183a885ef058c1d082f9119606641d24113848e2e9c1ef898705220c4408982f71de10d3647283a112910be647282a907420be2189c195294106b60cd81950eb100be33681e9069a081c017826b046e239437c81ad070a06dc2568155062512b657a837714550e160d083a102c241442568188835b0d34103802f074208dc0d68161210641421a6c02f049a08cc135825f046e07a4336882b0dda532c0db838485f3232c4bb834c805f07a41d488230f9e1f5c1d0802f04661994135892504be08dc0f482f920a206140ae86ed103219bc2748385870a225a274d3f506da1ea42cd43858742291c1d583851ebe36647008f3b138a3efa1c2c3dd058603fc189c84d0a9d0c1e997889685f70cc457a42f983d208dc1198819190a239432383ab15ea2bcc56f8af9159a15a43d6837322f90bd60198609090a41fa126c819000900be4728925000a1f5c17a825f195219ec1358927014600bc11b81e9035a093440b921b15ea2b3419882d71ea63e446c78135046625e45b3424d835a4714472825f000a1f5c654826b124e028c49282f50fb60e8411b81e90c8e2bcc57c824d15ea1d7437c82f921a652e42938b3f21ca22d43f8847109d10be639385b32506358c6ca860912f509360f483a1035a08dc3c781b70fe2068487e41ad846e01d60f4871c805f09ac492825f046e239449382f51952028c33d824d1102220c442908720f620f44248837005e01d46af8e8f1ce600a409a90b7018a3a2423c8483070a3a2a03ac8e5124a0bd412f8ca904d6249c0518237134201d417d8d5d0052265203acd63005204d40628479090612146ca83851d4100be472825f195209ac49380a3124a0bd411b9067005e0c1c4d0831305f2364c09a81ad00ea08cc02a8f12860f23941358927005e249417a825f1952028c11b83071ac63d947e48135018a11e424183851b290c1e01780a3046e23941838f531b1e265609a80c092f30a049eb4927933e3382123c979048d21e6a2f912b20850b264ca8a14848f21e46754053823e23944b883a10622291c08981a7012a231c17b82391ae2332c77e8ef3005a08bc13f82c9111a222441e908700ea001c02987f31c3e0ab4123487b905223941d087db10321f3c4c385d510ae061443d90e102021514493498787be0a4476f435781a60d5a2ddc5130b750c4618882fb130d26864d0831305f23d624d0ce7705f639c24cfc99f1bfe0be4704499f86260c1c6fe499d816a02ac13b40b98172414a4cdc51113f9265e4728acd15ea2bcc96e90d2932b03dc4728a7b14f229f496e8a6c8cab15ec32a477f8fc61dfc1f247e79b961ae43f342fd85fa3bc41808ec685fb0c5c17e8fa2932736f448a8dba931b392c23e8e4482130424650498b852e0cde19b88e088231c3c208811d0ea91eee3e687ba92db1b7408884ce9297072c08281dc85db) (q (ReplayFast.packedGroup 6 0x13dc0f3438d90321f921b7c1e9148628521aac3a110690d362f18276866716745e24091812235e41f5432f8ace01ba048c32f246e0014197801d0caa024492885530a9a0e8400e878d0e7a1f7c1e887dd0312057c82086fc865f007492a43238e6a1d1c1db431d8ec201ba188d3f51aad0be67b88ffb1c96501c78f42f580ce503216dc32929590b260d68575063d0aa68e0891e849b11f45854247996211fc5698fc683f3012413b40db8a96141c32240d5814619ec17a407d88ea009200ec01d000900be1918a2a803b206406a81e9112e035403e824303d21f5c01788e507322b7c57c8285003a54b41a08acc81ab01f412181e910320354029caa911ca0e6456f8acd15f20b5c0298d7c81ab175403e826504be1f643e787db0fae23941d080d507a602ec06d8969069a25c41548333017216bc09c81c903b2153c859858881b701f412f802f047503560d081df0b5601f46ed932f0baa097c3e787db0fae0e8447280d504ba0cbc9e882a9042a0e9206ac07d0342078c614881904be07a43ec87d7005e560c357829901aa0d0437f84d301b507ce34e823c82f70abc11d416b84ba17bca86407d83d22b7c0b587d7005e23941cc807d050a29c450a80f7102e0d0457c952d159901f60f48af302d601f43ec87cf0fb61f5c1d0802f032a07cc4ef81f902f6134c26f84e509ce1bfc5778aed15d611b436a92870d9e036425184090a4626d42fc83b682f707a401787d702d60d0457a807d03e6206457c875d15be1eb44ef85d515e609ac3ec87cf0fb6036c28188c70a4e05ec35180b902ea40548f58aa3092616348fc8aef0e4a1c2ca0c40db95f22bd456f8af321a616cc06d866923d507e60f481f313be05ac40c8acd15be2bcc472839915f22aa4a968d7d0ec2070c2c2858f12c246e4aa888df07ba039c0888aef09be12ec297933c83e707a456f816b11ca0e6440c8af903e62b3416d885683e707a456f816b00fa034c1fb881915f21eb41d780d715da2bccac18aa30b023224577416b80fa07a41d08299112e034c06b83f7075e09345798adf0fe22be457687ad2b062a8c64487e115dd01f603e87d904ee05ac41181e915be07e440c8af90f5a2bcc3ec87cf0fb61f5c01788e515ea1d740f9824721a6410c65d88e309a640e43fa42478332231c2938b3f0c460d642ba81750baa0c7caaf8025208e072c2388dcc83e72bd456f88e507320bec1d58acd23e60b5c18e895c82d71f6413b8819127a07a45158adf15e61f6c3eb88e507421fc457c882315ea1d740b590d3167e07cc2958b9b29aa0e144278aeb23d647cc4b1890503fe2bb4414829883e71f6c3eb81e915e623945158af515f21d740b590d3167e2b7c3d683a10fe206840f994b915da4234a6a86ad109e2bbc8f58c89154501f63ec827703d21f6c3eb88e502d201f41bf94b903e707a414c83ed112d01f60b481e90fae149c411881900fa239457a90d30e4e2aa457c8af315be2b349f88b5e80fb1f6413b882310321f5c0b4852703d2239457a81f30a9e434c57c8af315be01f43ae8a712b060fb42c091eb15462bb45f28aee83e71f5c0b4852721a6208c0f487d702d2149c57a87d904ee20644728af915e62b7c2d9945521122bac8f084e715da036c20283af23d61bc48f24077826a01dc03d41e5840a0e8432d881d0da61a920bec2b303c905760ae83a1124a001447294d7030a2bd45158bf521a505761d0883511ca12b45c38acc8277140c955401182ba00bc0c58005027623940f48c07112e0d543e887df02d224941d08a15002202544e59237017226b40d685af059251140cc8ba70176091c13b415d805e23940c580050276301c1aa87d10fbe07a41d08311004240741b7815d030a12b4285852102f90576472802f0316001409d8c0706220dbc01083550fbe1f4480e815d035a0be4042823882bb062c1888021005e2394002813b180e0d543ef87d1203a184c1d08755271a17c4386815f03e608e40ae81b5013645dc3a041f383160c44010800502761f7c01788e5180e0d543e883a1271a057c2d7901d04ca07a44928235071a51144be82fb202a3b847eb8f411b4e11e433d81f2871b08d49c6815f209655441ae882f0b0211da1aed38d02be40548bb88a686230bdc188802f11ca062c002813b180e0d543e887df124a0e8411c803d29ea02e41ae8025010a06021aec3a1007a53d43e887df02be16bc4cd80ba86232394017818b000a04ec603836f074207a4309823505f20d74290831086bb31b43aa904b04ba1c34370944505560bec5548fc286232394017818b000a04ec603836f06aa1f443ef892503d2142c28180b9035a12b40be42f9874223940f4818b0276006400d8ccb044e20c428582fb02f90bde49282768277062c01788e5139205841d08005124a502438b87e30b82062401e90df22f631b409d4285949a29c2123c1e9126a035c23b956d20960e8c94a8897035b05ec484417d924a00bc7708fd71f962f5c0f884791a4611f443390150fa63f44445811f1e821bbc0a3817d0599062e01788e518a605fe0f4817f0c260e8438882eb0eaa44d444b892502fe184c1d0909d0fbe1c441758e550baa1d545f482ef02c644d400f82e304ee1f4419380150036062c2928571035a0c1c04e41ad87421c44177816305d6395411c835f03bd062e24987c9275a) (ReplayFast.packedGroup 6 0x14089881e823727f449e4113800a0fb47b8893d000a069c27c8ff5200a11e408f80d71c2202546d880f11ff610f403d883b108a031a078c0050dda08cc80082d11e3d036e2a680da81bf001437b86eb0dea052c7f88f751ca23ffc80380df1b6903161e88ab8812300144964059800a26fc19c4053800a09f201bc00503cd00862ba935103a500766d08d9b090a34fa008d0d129690016010801102d206dc02c826b022624940f48037003a23941d0805312a206bc1f68005095a1ef470580c516924232029c05904d600440b48113039e24940f48037023e0084029801d11ca0e840488a471ece3f5c6d38f411c1603c472080ff2682289c0bf8a2305ae0a048ad4091802207a44728b3900090166089803700b203341d080d30a2600440b4892503d2014c00e88e50796314c72a835512a206bc0c5834d03b9004608981e9003a0e840088091035e2544002837102bd0046089801d0742046c49281e9006e047c02988e5027e12b47eb8f411a063a440c2850b002209ac1f68e0b01460f0c7e580050c46147419a85170efe423209fc0370226464c0f4811b2b060e8433b8925004206dc09f89fd01ce00744a88101110d046e08d81e911ca0bec0ae417f814600a4848951c82bb044c0e7892503d200dc0108053003a2aa47eb8da71e823f0c1ee80ff1ece3904078c0a501e104fe02983a1271a07e40c4411b83d2239417d8113006e0e8400e8e9121be3e4c9c9811b0cee057456f411b803a07a401b8113000a3a4408d89f51f8623941d090df1f261cbc0108da7124a3f5c0d281851996069c91a8547101a084c78b8c6b197604fc43c411b8742007408d95b10309057e74395b6822707a412a80f783d20d6206ec1e910b22bd205cc1e915e9014648181fe806f153c010801d006e04e40998d8c806f00dc010801d1a9604f46fd403784b609ac048801180420044120402183d202e414c80b903d2014401b8925038e00744728021139228540b0800501aa0cccaa84021817207a450a8051004202ac108402180a200dc1d081b5017200ec80a811300a200dc1d081b5042a071c048801101720084aa8805d035a1d4c3e8835d056e08ea05cc1e900a200dc0e3803b003a23941d0814501ae03342c4815f02c227f44e4889715da1c6c04880971daa03dc5398af10be629ea01bc1c700a200ec0f4801d11ca314c1e58e55006e051406680b91172225a05cc1c7003a23940288037028a314c1e58e552aa20dba01bc03703d2092201bc01d11ca071c629892500a600dc7a08d031dc2092c7eb4037924a071c00e88e5006e3bfc1878eaa806f07a412f83a9038e007473280511d82323c0298eb711ca314c1e58e55124a00ec3de87df0fa20c9c05c80dd08f2123c2498ea71dea00dc30488d11236247c843907b1cb20fcc7108435086e484477d809102fd097e00e81c711ca314c029830f1cde319c125c67b000a1f44305801d11ca071c1e58c53124a014401d87bd0fbe0c9c05c80dd08f2124c34d8ea3055109264d58682838f09ac028c05100a600744728c31186637b402c82371bf638544928e17038e08c46f541c78bfe19ec140862b218e51940d487f3049220dc47d846b038e1a5c30685bd2215035601d80ab0bf903164928053003a3f5c7a080d51f95014602880bf00b3014c17b4051817e249411b807100a60074472823104be01447a78cc9199a3d447988f070bfe18ac09c82d3111a222c4898875108a192c32683730efa1de48dd8001000e016421180c511da120c242930280a302fc12f8231124a08dc00e88e504963e047868f830c5619ec13285ff07221a6448d891f124642f448988490c960dcc8dd800100a1092e1f38281124a028c05f825f046e007447282772026431c12585db0c560b2c641888d06e6244c306427784ee0f9e4928231046e00747958f2d0bfe19ec1328391096e1a621c8c67b08f2120c84693db086a404479492971efd099600e823104ca3dec793827797220a0486342658cf6182401984850d32248c424805084bf014c00e8f671e82249413b82371fa63f5c2ff867b04623c5c3159297035210d423c908d1a45014e029809104be00440298265032a0b8c1c8426580a6024412f826503d2285404a814d185200441c842e39852078c1598ae080a7001412f8925003a014c3d882e32486004437e42e385c624f400e83a100a625441f3825f11ca40ac19083ca85c7001449e801d0742014c4a883e704be239408d81850795014e49e83eb05c607a4002825f124a090c00e88e500a6213c1998e5507950fae0f481af127a239425681e9035e090c0298af515be2a8c57c8af3034215a4968864715c20e46492801d0df90b8e00283a1030a07a40d782e30e6a1d1c190825f124a00740088b7d0df90b8e00283a1030a17042818321127a175412f8925003a0ccc171839087cf097c1d0883507210f0e01988c320fa0302138c03104e10e665768af511ee434a1c8c01d11ca0e841c843078aa218f41e141af874202440d783e7000906be1f583a10122061400e845307420e6412a80911456239457c90d323522bdc5798299003a06141f58c670342418449290491d222bac0d791e31aca2bb42b285c307da0c1c8e2445386e23a421f5c09106fe23921f3c01d2b210f462c88af6875717c42f583e522990e962a392748747))))) (q (q (q (ReplayFast.packedGroup 6 0x4644db80350c9e36d45a582e9027a28244628f9c821b001472c87fb110236d443a8231046e4832078c00503d21b6c2868c291c26394409289de80f7001471182311aa5015e1478a0c8073001414a8f08806b001402e88cd121a079a000c053006a0004002827505620ab436d825100ae08f401c803b1629015e33284e309d100e60028275055a02bc36d86ff047a4ff4275931c8003001401a82750db609fc02987ef005600e4155807b00023dcc7268f2100ae501c7fe4057800a19bc33286f91fee038423c847d244e3fba000c0050cea015c70e8e230c5a0d44362800112fe24aa02bc0050cea015c78480d51e361be40fa86c5121607ea06ac13109621b24166407b800a401c7288f2300af015c42f4039806a1b6c01c88af102100e641080350db600e440a85ad03c2285201cc821114900d600286bb000a014c0f48275015e00d401c807b142a25cc0b5407b919a07ca01cc053006a00ac3378039000a1be486684fd1dda401c7f8847903a900e6002827500a602bc01a81e9142a097433985f509c6484c01c80f108f20bb4002802b05e6035403d8ee881e3001480a892c80f300141c64039800a0184029803500f219bc2718039103252f42524039800a09d4057825d0ce600ac01c80f105e603547fb8ee900f624a46928b0081e34f3412e40d5800a00ac33a81e904ea02bc17980d500f611e44dd931d014e277a06ac0051d7a3b9429c8e1d119a1a743e1407b8c164f9ca554039800a1be486684fd1dda401c4068ff108f219d44e0803905e6292203cc00500a607a450a8275015e09742f7868d24265432030c81d0f0500d60028053006a018413a80af0db2097405d868d137a13342ab87af101901860028275015e2f7c98e4035800a09d40f4805301561b6420e80bb006a462c17a8de7047a1be41ed87b8806b001413a95110ce617bc20e86d900a612bc0869213045e01ec023803b047a01e40f486d9005600d4030814113bd01ee00286d904ea18bc2e9870b10b614240e4883310d24eac4c4407980f21be47ba90071b6a3a4c7914079800a36b47fb8f1b1d263db2030c00510723af201ac0051b6635dc6b68d811b5611f4030402b83d203c4002802b200200d43789004806b001410d8f70805700ac0f480051b623dc409e80f0805707a40028f7100563d2414380351e3e0714862402b800a00d40158f1e806b08c401a402b800a00d41308e11005642f444482591ee100ae0028f71051a18b47db802b0512171c7f08e4b056204e45064035800a09f413a8f71006a01ec0158d0b1a1a057403c8f1f00ce0bd408980d50e420e046d8804700861d8c09e8fed139e06540dc89e3187a15d44f3411385ea4cbc4b4813f238a1264ad14079800a057413e807b00f236c40ab918a80f3001413e8f71006a3b9c03c8b630225055e002815d00f63dc413e81571fc2267413a80350056342c686813f09324c720abc005075e055c6d880d5265e462a0aec00504ea3dc403d827f055a0ac478f8fe1215200147b8862d05123eda0abc13d05a104fe05a81d9078d00d6002807b027e36c47db817f00ba3b9c015815d1d2e00d40c5815f02ae527c10090030c1e3fb422b93c10082485428a827902db064c0dd4157800a04fc6d8807b1dce3a5c01a817f10d621449d0815701aa09f20abc0051d2e055c0b6415f800a062c773815d1d2e00d403d813f1b623edc0bf805d1fea00ac7fd86050c5251dc470886b10de0cfc42888fb0c9a10d421b8fed0082187c20d921504f2142c0d3815702dd05760028fb702ba3fec0af886504ea001409f8db1007a01ec0bf805d046a09e478f815702c23e5c1a28f71035621cc0c488950bb9057e002815d1ff604fc6d8807b1f6e05fc85e82351e3e2384002803d1f6e01ec0af832d1f2e06f47b8418b800a09d20afc00500ba2ff40af415d800a01ec09f8db11f6e05fc7fa8ee70c8e1814314818910de23ec325864d064a05748014189800a07f4773417f800a0174773918f061e3a5c01e816102bf09e406a81b082bb001421a8437071e3fb209fc0051ee200140f48ff5028203c601589de80f700147738e4b1ee20a4c0788db100f63fd42589291111a222483b890b0d8e4faa03dc00500f5044e00290f103e23fec8668fec81e30014078807b80a609d40578e4b1ee20a4c773802b171a01ec7f640f1800a014c13a8f711c961af40158ff5026212c4078928113c903c6057802b263901ee10b81f080ab10d41c7402d8c261a7a015c02b000a00b40f38e111ee207a402a8db1046208dc78f8ffb0806392c09f84c280ab001410288e104120d5c7b88113023e0b4c4468913107a3edc02a8ffb01e2401202ac15f00f60ddc328402d800a044c0158ca71e923dc408f82d3040a2234470883d02ba19bc11b823320b236c478f8fb71fda0a0402a802d1016429a0aec0051ee2047c169888d107a244c015820511c2082402281131ff605746d8815f0ca201ec1bb8fb682bf001421a843b08323fb20aec005028a08c417c402b800a3dc408f8ee704ea09f4057815d1ff618148e8802b1b6202542b2814502350576002827d1dce3dc4089811f0cca19bc91383791fd904fe0028f71023e0b4c446891306ae044c46c88431fda04fc37c86f102923fec8008db1087647d209fc0051c223fd40aa847f046e2f8c21b8ffa8227) (ReplayFast.packedGroup 6 0x2341bb839d07da4232172c1a107ae0b92062c1e907ae068406282e593660d4c102883f05ca0d0c1db43cb8db256121ccc1e909ce136c4ef84f105990dd6566837514550c6e0f4831b07ce2bd218dc27705da0c3409f83990636434a1ccc26b07a10c6e0f4856d0eee45fca7389f504d62064566875f06362ae41cc872705ba238c329827d113e236c4a090850f0a28ac323955126e6039c66c82cc8637206418d86bd0da61b3436c851f059a158c109431b83d22064a7383fd22fe1ec4354916f00f209f42ad871b19a6238c46d81dd01ce336457789350ffe0a62176c1e915e50b360f48aee857307a451542b583ea20140934295a5f60a6213fc205048107ee279882305ba0ba48ab402983d2193c9098955005107c60f48aa2830b00ec01f805282bb07a457b413f83d22baa086c97505d9000e0f4866d0006043437e86d70da20a54062410d83d2000c16e80c4800719b408688e10eee07ec093815d04fe198435086ab24aa0ad40d4800304221b5c5d483f9030a0f2c0f8869f063604fa001c60520ba243c488908710ce056c00191ca856b181484f816b21d618dc437815711f60abc82e821084ff05740fd8605024e062c37e82af056a055c5e98130821b09fc33686fd0e0a1b5c3688295057200dc10485d924aa1074093802b0352096c086814702610ae60f48261055e0ad4062812702ba05ac0ab8403026109a60f4826884ff0b74330826f04c607a413f837f24aa1074093816b04b6225c0d4811f240e03fc55480a327b20b3409881130422222448382b902ad10760f480c487e708ec157818a86ff0dfc1f5c66d24910dfe1f388e1103a15cc2bd81e9030a03141bf81f087cf0b7472f807887b719841c885d887a307a457643c3a096208c6ee43b9832e24ea1d5c1e910b10ea67e28fcd090a32c21d1c5b9086206b212fc18504bd0e86239858a857f089415f4005800a0eaa1cec0050cf90e4e00287e8872300141d142ff800a0bfa1c6c00513110de6002898a86ef001435d42ed800a0bb21b9c0050fcd0cf6002833c86bb00144974359800a10ca1abc0050ed90d56002839286a3001437d4203800a080a14fc005053d0d3e0028dca869b00143ab434b800a1e1a1a2c00510350d0e00284be86670014413432d800a1f2a193c005103d0916002824480d700140354325800a0e7218ac0050afd005e0028016861f00148a6430b800a228a17cc00510c50bde002885a85eb001442942e9800a1b02005c00500150876002821c85a3001432142a9800a2d2a150c00523050a6e002834e852f00143ca4295800a17ea147c0051cd90a260028b50850300144df427d800a1b2a13bc0050a6509d6002882484e70014882426b800a52f2132c00509d9097e002829684b300146064255800a0d0a125c0051095092600292b8846700148aa422f800a3f9210dc0051fe1085e0028fea842b00143f54213800a1f92108c005200d08060028fe283fb00147dc41fb800a3bb20fcc0051dc507d60028f6883e700147ee41f1800a3a6a0f3c0051f1107860028f9483b3001474a41d5800a3fca0e3c0051f6907160028fba837b00146a041b5800a3c520d8c0051be106be0028d808357001472141a9800a3d320c6c0051e7106260028e3882ff00147ae4171800a365a0b7c0051f6105ae0028e1282bf00147fc415d800a3ffa0abc0051e4505060028fbc827f00148044131800a3942093c0051ee9044e0028fe681e300141f283b922a5038e002846d27860c8c89b40e1800a09cc24d82748193001413940c381ae096a053c005014e3b6c1858ee4814f001418a8916814b294c869409d81ae254a03dc6b9031501de3db90a280af0f941df882a806b00a402b8035000a4bb202bc41d00ce03249098039915208ba01ac001006a08dc4ef8603000a0d2c37c91711ee900d620e8029016a00042e986fd0dfe206411f803f006a0174a0a84ef09d61304385809d242614240e485af0072081486d951080733b542e240298db61b3401c9511000a000436d86d901e2208437686f1100a00e4286807b103a20643cb80291c8e015c7ee40298db60004286802900ee001436d802b0906275c052913d0ead029600280e1051e3c62014c0050db60004286807700523f7c02b8e4880ef00146e980571c1900a6002802b0bfe000436d8231090608140b888e113ae00a471c818d142e0cac45589d080530014050828f1b523ec4014843d06ee01da03dc00500563dbc7b68f691be2120c03d8e2b0f2e029478482311b0210f406140a58542275a03dc005005617fc6f88f6d0d3a00d47848d81069600a449c4039800a03c440286f10dda1b6436d80010056079c022807b1ede3db42ff80a5024e00d401c8f0901c63602052c0051e5e3da47b68e2b0536275c05382311e122d1426e84e728b501ee002811301e2201437886ed10421b6c000802b00f608c405380a50f8a1d5c1418a0c814b001471380571e8501ee002807b1e8e389c7818f4502624f4a03dc005090e079c022802b0cf604fc78d807b0ff6388a03dc07b014a04c49eb413f800a04fc7f98e490262241c850413f800a00ac33d85ff0c564a5c0d48b89086a11e472387c71319044e00286d90db6079c07886ed000201140938035047d03c600286d90da61b6c000802b1eea082410283bf11c203c47a6810d1ca2)) (q (ReplayFast.packedGroup 6 0xd4402082f686a3423404c825a869b168c00484a28663196428742b588be04fc198834d056a361a1a6c437087a3612198c45f027e3df46c484391ef10c16aa882b885530aa411e42fd86ce076a17dc5f10a0e1162117c3d109ca0bb20ebc85520721fe43fb86bd0a7a14dc0eb8dc311e507e6102841c83c30bf411781f9060a07820c2c25105f505260c28149046e062c15886af12a5049e32c8665024e0e32193d069006d0ba61d780ef206607d2035c5d7066a01aa0c3c161030e1e745ba953884fb25ac09e812f1a9904a613e813d025238c213ecd59025e362a0c3c573030d09b609e81291c65034e001882305ba09f4193873f05d2034c0668bc70296051c45c893d076609b2174c3310b860b74411866d09921c1417484fd15aa096a198c823064e1cec1a885ed04b50c9e41182dd04250c6e08f8952862715e409f430b8dea0902180cd2912790bee350818a85cb09440c5421b8a3e1e6a08dc11b098905ae15088b91279057e10d816b08fe057a0b7cfc102de0c047c542b59eee10ec7be41bd88c204fa0d8c4f5027d04ce09e8133036106be0d78139037904866c18df3024238b2091ce331bf63b047c3812311f10a8e029940f019105360a682a285531eac15682a3954a153a14dc3c102f90a660ca828c852b0064055828c852313ec09f428d93fa1cda10cc3170431087e316821e8517264c6dc4089811204fa142c427027d09c619a8521071e035c453838526c103d620780f50d39099626b82cc848f091c1d441e983d227d2124c1e906f5015e0f48056845307a4142421d83d20c4a10bc1e9095908460f482fa841b07a430340bd83d202f2105c1e9066108060f487f083f707a434441f783d20dc2076c1e901d907d60f4829083e707a44a741e583d246f2074c1e901d1076e0f48aa883ab07a443f41bf83d247aa0dac1e9077906ae0f48ba6835307a4a08419f83d22f720cdc1e90545063e0f48acc831b07a44c8418383d2263a0bec1e91055055e0f483e0828307a41ee413183d20f7a093c69f06f1044e0ba85bf035a1c84840410d8aee226a07cc70f01f21c1423d870081f307a43e6882a8013140c004908881cb169409d82330a69000e072825b03d2208c16e821301ca1cec13e8053006e000c11b83db09861cb43cf400385ba208c0fb81fb06fe000c33684c907221a1a072c2dd104619b41c885ec81bf07a453840d583d22be2046c1e923ad01de04b813e809f30a4345817d04b900e622f813e806b026c09f402f8d6e0002015c4db128900a60f482dd0db64b2c8b7917f04ca4c0403b876f0b3209241db8251108100060f4802906360c340008ab906fe02e40ae8acd23b22bca000c02900020f64015802f03e2226410283270072013c4fe8035011a033491e8052811b15943d78b68809f17dc17c403986ee1b9c2214035805227f44b7818310e202e40628f671fb20a4c720402f840a33bc04a8547048242ac32f839709c6447a000c31b000208140158327023e00a409f83ef09e202e401785b1009e0fda017c1e915e6081406281e90ace0574566839914560f4416685b70ebe4ee40c784691872108447e88ff22261efc38f88db11ae122c8e69233017e028407386bd00a609c440986f7190100ae0f48af3006a0fbc05c802f13be0e9c015402f83d200ba01ac1e913be0f640158295017100ae0f4830d06362bcc09f815d09a2240448c88ff1b8a16dc3d38029159a0c2c2b382050eee1d7c0f68a2b0056092c34986b10c221f049ee871b0a521782015c5ef0bea5434a28810c800307a401c8299011a00e401583d9005207c4000803501aa081417c86b1215602ac98e40d5840a062a01ad04f006900061ec83af02620d34000408d83d200e401583d90052096c55180e707b203544028001900208742e995510b3a169c10280e5000100e601583d9005200e4073808d03e2035440e88050225035609382a905260a2c0d482110c02055a046ccef012a151c2ba814d02a6554499c85ad01be081412083770df2203201cc02b011a00e404a94810cbe41840df8b6902621be413f403980560f6401481f101aa03e40cd80b9018a05040bf880503fa0a1c146818d007206d20cdc81d03ca049c154862f0351035601480d4811b07a41ec80292a96076c04680d5826203540c4408d83d200a41ec954b03e2067c2a4808d07c6044e05c80c502fe0a4c0fe408d875e20148e182b50516055a015c1e9005200ac2ac855b03360654089808d13e9044e014811302de035640e80c50171023636d88150f6e138c1789367077e0834086824106f21d3430c8185030500ae0f4802906360c3401583ef01720234062816f13ea1b6c99781df0b5a20542a3875b0ed60bc40f480c502de079c1c5818d13ea077c2ce815d159a0da414d90d3055a088c61b83ba818b07a41ba408d863600a401583ef045202345e780c5040a5432062c3ef009e2c52046c1e9063600a401583ef0172082c1ab8b1513e900ae0f486650cda1fbc27184b50df21bb437988150ed60814086818b0002014c3a7808d015e00ac4fa90ab03e608040fa81ab05260352015d295265e260a014c2e503d20d4c18d8ac1018a069489c8951242600a44aa86f10dda00ac1bb81d507da423410b847d07a10d4e0f4813f06362b0406283d70c8e0b940d2913912a2484c01489550de2) (q (ReplayFast.packedGroup 6 0x5ac103871b0362007c26985c303a60cb427581b503460dac1b68221176609242ae41b5817208440da422782d601ec31080690362081c1c5801f116e208c10386210d720d3c0788655072619743b380d10dfa1cac49e416b82f605ac2bd826882d701ec03486210b720f9403481b10a86150400f86b9006e123c0a880b902d60e3a0dac2ed21a60c0c06a4197861a076c8f980d482d71ae401b81b7010a0eac39091c501bd01a60348575046501a635c80691736125c01b40698b86140c03d86210e6a1cf4119824501a2125c29281ad010a01a40b586f9032d05ae3e681ad0d72170c41688e10e7a01ec39a85030456089c1118323042205ac03683b90b2606d41338cfc832f08cc2e1824501a2125c29281ad010a08fa0b5c775100605aa034c1970d720d3c07885a10c9219041d186fd0c7601a2122c6b9006d08ce134817b8d72035c01b40e5a4d609a200fc1b105d638d400f82eb0b861ae407287b50f620e94122883520e2006c0b1817b0a4a0a5c06985b920ae00b45d98bad06c208ea0bdc0e505d641c40b188350f6a1ec41d2801f0e22187c07886490ee62eb431e86b90df9039617580e5091a01540bd8dcd0baa0dba0bdc2eb0c3e0e2c02682f481cb007c17583bb02f6142428185a301ca526c359917b0e424b9c134417b84660bac35c80b902f6415c029848f0baa0c961d580de82f7170c6038524803f0bac3888355003e1d542ba80c384d20eea00fc2eb003e1f342a185410c4238d435c848f00a5007e1aa85430a821c442e186b9053e0c944199071003e030c309862100f609740bd86fc81870d3c35c8755074e145406143558d721e4c39e873b0af641c400a838b0187030c1c942eb8b861ae4002821305de0bac21883550166151437c86f1242d10c60d885c30d720914872800505de005400d82eb06aa0e2c19980d70862370413444319aae047a215c2cd01aa1ff40f8435591c210ac30b83548857082435c82f50c491066049841888530c2401a827e884f0cd40db442381fe1d6220dc70b07f910660438024882f093c4774179825a0cea0b6c1690f31022eaae802502f2022c0db410b832a252c189816d212606e40bc88ef021605320b6c19512960c4c049808702da009210ac5990b520852014c819005110462738b16881f076409f440d892a0562084c6dd02110a8e081875883f307e4151440b8202054a1c3c18b094203220b9c387061902be05788ee82db05cc0b644098362101e35886fe88070a141b8929e87fb11b41df43f981fe33421fbc0ff07c60f6447443e1825a0f8211bc6f3046e014a1f8c29100710fbe0ca83e287db0404146407f80fe022c0ca80ff05190f9e30f838a805f040401743e387b203fc0f143e186e20a141bd43df850a133a1eec1d7050a04fa1edc11123610efe14284ca823f047c98b43bd823e18c208ac11f0229045e08f81168233047c08c415582aa153a0a9c1530a9d023e047854e85230a442a740998132153a041c0830a9d01de03b854e81af035c2a743bb89f2153a1d9c4f30a9d051e0a3854e8297052c2a741038206153a07fc0ff0a9d0206040854e81f703ec2a741018202153a079c0f30a9d0336066854e80ff01fc2a7408b8116153a1d4c66b02e10e9e208927a852b004c14a43938b860e4a1d2c70f0f750e762da877a84e71ae4139434d8b2e0d321ccc01513350e5e2da898487231ae445a407985ba01e21c7c4350af90e2e21a841a870b10d420b413f88c604fa1bdc45b027d0dd622e813e86e313bc09f4369889e04fa1b3c451027d0d5e203813e86a7102c09f408f811e04fa1a8c449027d0d0e223813e862b111409f43098cde04fa04cc099027d0bde32b813e85d3103409f42bf881204fa153c44d027d0a2e22a813e8107020c09f4087810e04fa049c093027d096e2b8813e843b10ac09f41d9885204fa0ebc577027d05ae2fa8694829f135421f41458f4a173c0eb84f312a504d62a59420825b19c409f41258686092a04ac0950a9d0006000881d0eca416a090c14112c902de09080b7025604d46ea40b79a8604946aa40b387ca15bc10a4021804219bc84640218c4648e40108017012e08fc31f82dd0df900863119239009a4e9c84685710012025c05b87350e961f543e6823f00422d8423183a506461544059901d14821bfc2a8855920820f140e4827703562ea423240b393e600da010d08d004202ca05bc097009a48e48468623274e008416e80b6823704b4074c14f0a9d02de2b8821507ca2d84059c4fb04b5008604b8021036d02c601b82790299008691c908d0ae20c7c010409b827a04e46a34021a47206b4883804d0c464e9c8468571012e40f42aa80210136053405980b6813740f42aa9235259e16a42d687b50f621ecc80c83f1043a0ba45cb84fb14b6153a010d239211a15c404b9235207a06b4883804d0c464e9c96784350f7a09bc13080cd26f202c40108d2f048a153c3da87b307ca087417483f1057e08fca0f91c301d20a2c09e8e2c812f046c04b809b2119029e05381451cc20c240ec40978236010404b809b0f9105160538e8a812f046c0208145220e105c1538096828b046c0a2809b2b19051608d8041028a025e04b82f6828b010420c85eb062a238208dc2dd00820d4c1a880cd028a05ac3e48083023505ae020816a86a30d441a5435385ba) (ReplayFast.packedGroup 6 0x58416d88e1030e060405c85750e46057435c80211735009e01381708067090c003807b048205c4310823f0c7e00cc01b867f0d3e009a019c00700f609046bf826f1b4200cc3e28d508067001c03d824104de368406b823f040e09fc6bf814707020aec35a8d9d03e20f44141847d1b32366c1af8271238a01d2013c1731b1d001e6d18d7f000e4fe469f4007804e36746d18d7f050e090c0b88bff01ae00cc1378da101460a74032906502b62d946cc800701520e240f883d1059e03fc15b8481111a037c6ba88750ac2087a051cda3050e0d22019c0b30481009e6d182431afe0a1c013814706920192013cd7f048634fc0648037014618740ad8883109203040638027006611e46cd80cb82b20a42059c24303161bcc6d340a79ad605c418b83a9005a369203dc6ed1b4d01a637c8da680cb35446bd90651b45016e3898b72809f0ef437c81bc803f04b41b883dc80371bdc11f82ad006d005e032805a800b17c42f380030c66196437f90c10dae18f40be8017094e014c0268005071616fc1a240178c66000c2f885e70cb21bfc860817d0c7e23242f38cab0cb21bfc36b8633000617c4860817d0c7a18ec2f7834d008a035c068800500c609a4053857b0aba1a1c2c981b306dd001600181d706f60d5c1e74003800a196400186b90dfe000c002801701a61ae41c882150b72101428a8273082611c42d1863b0c7a164c1b740178006001465585e70b861ae406b80d900360bdc02784a3003e005c134404f800a000c655801b03b20bdc06986b9042a124c2dc825b06f5006e00180050d72036406b85e701a6170c1968063003616e409d80f904d2074c2ba804f0cb21bfa027c6d70c7618f4053855c8037035c03180d901a200142f385c3065a000c35c830f04f6196437f86d70c76006c395801f82d609a200dc1bf023203ac0ab8e52800b034c00185c30d72006c002830f054202cc3f6827b082a188c30a80d100f61bfc05c804f0649006e00186b90036007c202839108de0c8c1f3804d00a5007e00d80d30b860cb400186b901ae02e400f86ff00d21b3c368842b0619029e2ea811901d63112034c6b90006007c37f80d901a2035c00d85c3065a0c8c1f3880900d240b4372406981a602e419688e12886018c18681a30e22415ca0480a6803f184c1f2834f0dda007c03486b904a2531a034c01f0c26034c32380d70e36170c19688e1005a0edc38680cb0172036433380688197034c32380b90e36238413481a900d308443c0893f2072065a00fc61307ca0d3c37680d30036036406880d70b860cb447080030d72007c077815700d20c8c071824b023203ac73a82111c7501a62e180030d7211bc251805506dd018e26e8410803f184c1f2834f0dda034c09d801b0172035c2e1832d00060c3400f80e30855007e2ea834f01ae000c2e186b9078611bc41984a30392015428a80e50e41006e18480030d72006c37f86d10646007c06b86b900061bfc031807b055e05bc11e4063803e036406b86b900061c143e685c3069a09a401a831303a600e409f84930aa216bc0a881b8803f034c47080030d72014c193811b013200d410b81068037170c19680030d721bfc382801f06461b942e8902d17ce11b41fe8353057e1a7c1db80d105f60544031801b01ad018e8e2841a8037073400d805a803f000c2e186b907860d5c9024017806a103a001c5c300060eec17a812f002e2ee41344017825e007c00186b906b203c400b86f901961f3417a84eb0776018c03482690a32142c35c805301a20d642e1832d08f2074c0d68085047a50dc8a780f5045601b412b827d011a05042ae8bd701de3462097c01f00061ae400b86f10df2032c02984eb0b860cb403180b911c21c6c03484d3036a08ec1bc866904b203d49c689fd075607ca078c8e129ea0bfa00bc0030d72014c06885c3065a018c47080cb0e3601a4269829f069e09542d287b3078e005c3aa81b50c2619a200bc7470662005a04dcd290a01018e41180cb0e76007c45b873d00062384078865504bd000e1dd806904c2000c065809b0d7201a413085c3025e12ac23685ab0b3e49f41038621003e09a4042802502ce05d42dc875500c61c341b1416f806a09a204dc06904c204bc35c85c3095611b404d8647065a053407a823e813701a4130812f06e61be404d8df6825f081c034826101961884470801f0d7205bc0f5838b21f61454103826102f609a41478231040e098418881bb0422064c1b28139025e37420bdc6b902f507ae153836702f709a4058d26b0372064c058416f819601540d8416b862615d41c5411d97661572065c1b10776238400f8281061e1ed435c8215293a0014034801f0b8609840658209066602cc1c5816b049e05ec08e852704d104760df88e106420474108814102dd05ee87383a1064105ae2e186b9042a032c104806904c20ccc1c5816b140602e20b5c0050b860824059830f0b4201a42d286b905420f1c130833307f61e8ca4e801f09a615b427580d5059a1d74210822506fa01c422088cf20721fdc1d782fc80d3007c26985c30d7201ec0d8806902d6527410a82a1061a032c104817b07160ccc06888e101a602e40d1c56d05da434c06a85b303d632ec3ae8595267a037c0b481f1075e47142dd416b848a05ec134822711c201ec31080690b720f943aa870d0276)))) (q (q (ReplayFast.packedGroup 6 0x26b4170801111c2026c1444011833e0f24008409b91c2107435c806a812b024434f85d7066d016e09b80e880af01b40058069000e061411283b7012a0aac06483870136033402b870f013d015e15b82ab0192011c034838702b20f7c0258225076e141c2ea805700b5027e11283b70e2e016204dc04702b2002c4778064812b002c00386af008e010406482ad016e03a203dc105049e0b1203ac0070e2e1c3c0f0833880db002c0348007030a0ebc110822503b60f044b340698c36185437f40618566062a02dc04711de02b422540178a26005a02bc51b0a3a0242026c33d067e1c54177404b83162f840644019832a09a2005c00b06d20d9c00ac0070481002e003800b002a01340c540158016001c02380c88017012c003800b002a00641cc8015009a001c17a805300ae0e140a58300803309742f482f502b1002e02580070016011c020835d05524134029400b8096002c003804d004a0bd4010805302b2467c0a585e90bd6187c11e825d045a0bc419e40138026006402d82688097004c025405b85320c6a025c04d000e012c06680528097013402b400b809601340058057800e0bd4010400b800e015c866800a80af012c0268055800e014a026c61b081900ce0ea80de8043014c0c58047015d007605a801b80ba045a005c14b0481002602e811e800f0074134801d0066001c00d82050042015c0fd800b0cda08fc31f8055009a188c086800901ae033491c8159027e15642ab855100da018401287310a360edc1a38307238607241e281aa80af001c019801d04de015613481548037002c0268623021a0faa005c00b040a238400e80210c4605f410b801b213a10740f3893d24360c3416b818e8037238410b80b902ba2384391841d0389001e102802102ba238400e84d300aa07dc00380b905da2cf40c7400780120074019804d0c460434003800b0f2224f42ea878b04d208fc4ac801b0a26164c32083ed05b1006e06680f30299001e00e893d0baa00cc00e820500aa07dc003804d0c4604343bb800b0042057447080090df21bc411f879d0ab610740e3817f038a07f4394905d11f6224494881892336006c4a64055809a188c1028021003a002c02b810d001224f40d080550baa030c2ae81590629015e0be86f1034a484c49e40558ed21dc40be4033803a00cc06193da8067188c00e804d04d202640ac838b0b7e24f406b84230689002e1028021001500c61368c26805b15742d7880700b5007600e8205005a01a40e083b1036d00760168075003a125c24a8623009a05ac0d8866d006e0e2c39990e704a60b22005c41d001500b6102802102ba238405c872300ea007424b84950c4601340b583bb03620e2c03480b10a4237e409e81391a91007603a8623009a00c41c5802d003a44bc089816b063d00c61848205006a01d4019802d000a0074311804d02d60084004813f0aa20874382840902fa015c86090ed00f6127c018803680670074311804d02d600cc01a812d02f2155c09f403380ea00b400e8623009a05ac1c5912f063e044a016c6b100e9007603a86b1040a008401685df0ea60cac03a80690c4601340b5926b003a034404d401d8e120074019402d840a01d40268623005a0e2c02a85bf0e62499c04a956b0e4100b6311804d02d600d4096802c812b001445684a880f71c240b2872080eb188c0268159006a05ac91a8623009a056407b8035025a48dc213833a8043000c0104069812a0c6c311804d006a05641c5808502d6065414c81bb02ea1c8413c86b1006d019621180ff019a27f40a98083004901863ce83430ab9012628f830e80673b54012403184c230a408d402da8ea04fa013c5d90535007601b80b50235001e00e800700d23672003cd7f0286001a00ec01d1afe001c0a18d9c803b001c120801d04de213200ecd7f1b3e368412082050412081c0038da70de2368c0c68183004e00b41de815907a212bc00e826111de35ec04f88c0805b19d431485ff02e211e4001869902ba246c48f87bf0bca244c6d2870720ba1ddc84b4027830606346d08da30cea18a46bf8171040a17fc48a893706e21ef43df890f11f60b346d285e511221c1c16590970d86018406a4007804e34fc00380c71092223c1698d7e800f001c6bd802d04c636840138d3f08f2120c00e8d9d0c460134065402d804e34fc02986b1047200b41bc805900920cd44368d9b1092031c23f830b1b3900b60038d7b004e014c3428d6b1afe473c0138d3f006205c487582191b3e369431c802c804f001c6bd817101ae427c1308da11ad6090403d860b1b4619d411c80270f7a1a5c48f90770802357c0198251009225a46cc8999037d01266b583a900b21a9c19a8d9a8067001c6bd909f1b420984120807b1b4619d46b5860b004e1ef434b8921117a08e431c8171014e0e7a013c0071af6427c6d0817102ba1efc13082410c8e369c6d2879101721e044a389050df2367430982390c72035c0be8057004e1a3c176856907a2138497b84030599009e0b887bf0c8e369c6d2879101721e044a086530df2367430983c1014e0edc34f88e106f21ce40b48335226209346cd400782e2001c03d8d9f048200cc6d2802701ae09bc6d087bf02ba084c01086f11b36257c1f840278486001c03d8241006e00cc6d28171004e01246af831904fe2382024c0490652) (ReplayFast.packedGroup 6 0x53c9de90d311fa23fc1e688db1b8a0c3412780b519b2495c3d381f10f820a4c38d8122800f004c05c8017061a068400380d507f207c4176800307a216d42ca800909c204040ee85ab09a60efa003c003002e06841e888dd07c65614a7383d707960bb435e86e90dda0b8c1cb81e3059a049401b80e7119a001c01583f0802f03dc009c00307a2034c176839702ba0c343d3801301be08a449e91b700ee4bec0ff80d5006623f42e581450599004e00183d105da0c340d0800101aa004c0ff88fd11b640e400b82cd07662fcc0808015037e1d644fe957d0076235200bc00307a22a9c66c898103e100561d9840a8027000c00080d501a60a4400a801f02a60b3405e80ff0025005600180d50106023c1f68065059a02f4009c6c303e100260018008802301dc00f400d83ae0f82004c26507a1000e00e8027004209a40108003003a009435880d90636002459b86ae8013034400680210062000c36e8063002a106418d8193010e03641464003801a00840018063002a034406c82690036021c20c8193051a0c6a001c015001a008400180130069000e00e80250d621c14001803101da1b3c2e8801501a203640108009008e1e2c00b8c4907fa152c00840178ba2005c28284c6801300842a281d700123122023c02516ea22843994015804a00540068025003a00840098038801b00740128021008e0904003800d027a0ad2023c047003a008435880250e0a09a40188805000605f40248031004a000c1bb8141000e08c457f8341180e01cc5ca4049803a00843588031008e034406c831b0a260af40308007113a0772023c02106361ac413480d90d5e00c400e8377000e22748dc4031804a007420340258cda0c2405c804b061a000c0ae802104d200c417685b7277223fc6e2913b11c242940f2816d004900c6010801389ce0bb2001c01d0d72000c0188013008e0b9432c8049075a0f92023c2050005004e0018205003a1ae4009800310ba00c406885c304ea011c001874b0d72170c00e86590612147c1c592048063007435c80030dfe08141bb820507e5009605282ec803b007402a80d901a20084275803101860094470815d036e0b24665938d0326070405c87530e4629740948211022e199c08a402581860074068849b01b2021401281930a1200c447081b109d601540ae802106361754146932f0392123c4668149057a1e8c0d2830d0dfa0e6c0be908f02d20b2447390d28063007427580d901a2008410280e1040a09a418d80570062233408b80670f8500c614c808504821be401840578a221abc3a88299055615140428d1c80ab0074001849b01a2081424c805504ea1d2c269802109d609ac0f8820d05da434c1668caf01a901560018205003a126c1728055003a126c001820505ca002c087851f0c4a1a0202ac6590df2086a023c749000500b613495510635007602384eb004209a418d802d00161ac452580370266554400e81ae808f0084134831b008e002c3588a4b237207e4aa84047805a002c35c85c3095602ec01b402d801600b435c85c324fa292c00180210cc600dc023831a80970c6c010402d80420c6c01686b100a500fe0498268805b002c010802d0d62292c01b824f083a011c01f826905a20ac48dc40478a2222e2016c00b0042083c13486b1149600dc288955080430eec01040278d62004a011c31300ee0dd2010c6b101ae004e02a84a68023017c08f4005800e0614008800505820b1c009823900824f041b2838d0a42049a009c011004500160028011000e08e40058069000e061402080210a0600b49d6809700260564064825b06a21c0c12780270b2500b628180410baa002c0348007030a0e1c615824f0a26008c02b863519360edc2c9870d0e2a0162011c0070475008602085d5001601a4003818500964f041c590bb049e1bfc06d828b06a2022424e84910d72144c01281c900590016008800b00d2001401080410716008a010c007047a008404e93828043002c003805300d60322002c0110016001c0028021070e0ac404e805a8043001c002800b008e0ac4035802102a5011e06482c3008e02ac47780fb127a34a4012406ba13e0ac402d4005801601a4020800502b2008e01a893c800b001c00280c9049e014c0058069030a08ec35c84910b7e0104281805700d626b403681310b360fa401187a1004a16bc042819f084901b628185d30782017c86883cd034901ae02b85bf0082140c872806b0262174c1e0805f004a0de40b186350d3d01ae35c83d50b360fa41fa8a3d0d3e4344423819f12ad00160058069000e061400983870942124c15886ff099a001402bc5150a2e0242002c35701a2128402085030016015c098859b07d228f40028721010a066c02f4005804606741738005076d015e06b85d30782017c390811f032618d408e40138082002c03481591df2026420b82c28023002c034800700d6004415b82ab01920e1c0ac80570132004c4774057800e002c035801100ae0adc005800700d60aac0058007019201b418d80cc80db0e1c50380c880d7011c02080c9055a016a008c05700da002c0348007030a089411183b700ea004404d809f049e025404e802502c242ec03583cd11c1027e02582c506020e0204dc00b046a1bfc250909f1df20b12008c007030a08941db85070446014c064824f012a)) (q (ReplayFast.packedGroup 6 0x90c36f841d0729003605c8003000203543ae86dd001200141b883d105da16d42b38011061a044499e91bf03b50026001822f000d0016001800101aa0f44003800503e20024166820d0d8612f447e82ed017a4bdc069856901710026001800503e2004c00080d507a20bb400481ff11fa23fc81c86531b8a0034069815d2322063c33683410e3621f45c0841d0e8a434a006c00305da0f442da800503e2000400680d48013000c1e882ed0b6a00140f8800101aa0024006c0b90b2a0c32004c00305da0f4400980070636065414291fd00124e1447e9039062600140f8800101aa034c00b815d2322063a004c28505da17442b4855f0172434c00682e9101d00160038009000a0b34142896d06350016003831b00060f44234800101aa1734003800512ba25844b188df120a0bb42da92f7061a14b429787ad11e247340e180e7005900160098001001e23f400d86bd0009006e00180d507a2550400cc7ad0619003e176800101aa300c18690d31afa1a8c0c7400580020354002801d031d001647f800507a601ec186800311b60f4417685b508d2004c0048313000203542e680070f5a003c07391cd083e14bc29d84b306ea0dec99e8ef9070608dc0af400f87a646c481181c3083223cc0078c430256336a004c003000e0f44176831b03fe23f446d903900360b342348c9d0012006200dc00101aa1b7418681111afa4d541e9818e8033000c1e882ed03fe23f481c80070636004c00080d50036006407390d3061a35f40c78679236216745dc401986b655ba00bc00303320a142e880d3025a00341ee876916ea010431387430321004e13480068003000c00880010172001c11783d105da15a49c289011232004c0c7875f002e09dc03c90d30e3643e461c85f311c210a40624017800e057413480170006004c0c78011000202e4176856907a2001c117938512022464a4b88e111fe194c0f68a0f0572429486940178006004c0c78011000202e4176856907a2001c117938512022464a4b842911c1004e00183d1000e004c1178011000202e41768569270a23f446d83cb041a0b3498d86bd2b09004e003831b0026207405c802902ba1b6c1ec801711c2069489c820b102a1d6c18692e505d9005e003801f0032005a00fc00307b21b8c00980070db616b40e581c9102a151c2ab876b0ede0014101858711de00ec0228043009e061402686ff0c260eda00bc3d903bd004e00890dd1ae60f6490f40118636001a004c6bd0009001e001800707a2063c17685c90b6a005c0d38011059a0024234802501be004c06a87610f1207c407f830d060a00740ed87ad03862574623933c8027000c176801100120b3400b83d10b6a004c05f92fb017215a497b88fd11fe236c46b903707f6008400f80770046054c20f91268043000c00b81a7004a07bc430891d002602fc00882cd07a20bb42da800925f602e42b492f711fe235c81b846909161824480891911fa40e446d80df07de07c40ca8295000e063c1488147169a495c4fe90d30d7e1a5c16f8020804b004416682ed0012005c003801525f6037200ac003039e0f4423482ed0b6a17240c780d503ea1d841d580b901a605743d2911700de25844b1852d0a5e237c47a81d123990046001801705da001c0c783d10766005406f83ab0172034c216801102ba03540fa84e10ace0c7200ac017000e06540808015005e01fc0464017927a000c17682b90ad6001c0c783d1002e134c1d98291270a0b3447e84690036108444f88db207212e435e801d01aa00041fb80b903d20a940f8401780060bb415c856b002602fc1e88007002e007c1668101002a00bc4fe803b0212048200fc1ff1202234c47f88d711fa236c27085b508d2006c92b848b01ce1af434981530a7e1bfa00bc00305da0ae42b583d10b6a004c05f801f059a002423492f711fe235c2458693004a005c05c40258006034c000812d16aa02f200bc2ed003e0ae42b58007018a005a00fc013020200541df89fd0076020c03e40178006001c0c7875f07a20bb42da8013017e0b34004846925ee22fc47f864711ae12241fd80990071004e001801311c2001c0c783d105da005c0aa875901ce00940ae802706fe03543b0802b059a0a8c08080ef003e1384197402b80060bb41e8801b00ee0802013c2ed031e02e4108875f064a543c0808008804b000c47082dd01a6025c1088246802f000c1768013000e063c1e883b305220b34210856703fe006c47e890101ce40e448c88d3029a01c406790d30042057413b801680432384a4b80b906fe005a00ecd7d0619004e1028012802f0c346be80d480270bcc0648013002e05543ac805d016a007408080df075624f404580b8803f01dc49e401d85e6004c00b80530d42032400182cd0eb202d4073815507a20bb400d8077127a108c12e401b80a2336200bc00307a20d2c0ae85bd00a61a4c26983b30522002c37b82cd05da37642348567270a23f447f88db11ae336492b848b073a028406083ff109222ec44788771d81004e00183d1002e134c1d9829100260b341768567270a23f446d8cd901ce02040a64017869605740648007031e05543ac803d06ca05dc86984ff061a000c07383d10b7a1e9c17c80ff0206037c16684690ac1004e001816907a20d2c0ae85bd00a61a4c06482f307660a4437b82cd05da) (q (ReplayFast.packedGroup 3 0x542da80df00320c346be83b512ba25840f6933d11be14b429788f1239a070c0738304800b000400281f1037e000c00080d500160b3436183d1000e136429882ec800b000c00886670342002c0048005000e0bb41de803f00261a8c0858313037246dc86988e102d232ec05c400b800e09a41868003001a07c4004800506e20f4417681ff11fe371432988fd207216d400080d51afa16540c780b90cda034c1a0815d0e3621f45c0800b083a2eec869400d80060024002837107a20bb40ff88fd207222c400080d50dba0034069857b02ba1e940088195061a04446be8135031e0f4c1ed80fd192a24cc21781c305aa) (ReplayFast.packedGroup 0 0x307a2000406a800700160b34002818f0ec211a400485cd05da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34511 : (runProg 6 (evenMask 217) (s34511,get4 s34511 0) p34511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h32 h56 h64 h78 h81 h84 h88 h92 h93 h112 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3241,Z7791,(R u1 Z3 1)⟩,⟨(R Z907 u20 20),(R Z4804 u22 22),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1754,Z5994,Z1754,Z1754⟩,⟨(R u49 Z2524 49),(R Z6993 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3521,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1149,(R (R Z5072 u14 14) u78 78),Z1149,Z1149⟩,⟨Z1957,Z6325,Z1957,Z1957⟩,⟨(R u113 Z2712 113),Z7246,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z335,Z3760,Z335,Z335⟩,⟨Z1314,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1314,Z1314⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6564 u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7488 u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4104 u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1468,(R Z5481 u22 22),Z1468,Z1468⟩,⟨(R u45 Z2299 45),(R Z6820 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3074 u64 64),(R (R Z7681 u64 64) u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u120 Z3299 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z967 84),(R (R (R Z4906 u14 14) u22 22) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u43 Z1789 43),Z6070,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),(R Z7081 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3574,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1165,(R (R (R Z5104 u14 14) u78 78) u93 93),Z1165,Z1165⟩,⟨Z1988,Z6388,Z1988,Z1988⟩,⟨(R u120 Z2764 120),Z7276,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z354,Z3814,Z354,Z354⟩,⟨Z1330,(R (R Z5181 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2201,Z6620,Z2201,Z2201⟩,⟨Z2958,Z7536,Z2958,Z2958⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1556,(R Z5540 u93 93),Z1556,Z1556⟩,⟨(R u109 Z2320 109),(R Z6844 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3104 u92 92),Z7709,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R Z4955 u22 22) u93 93),(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨Z1859,Z6144,Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R (R Z7136 u64 64) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3613,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1196 u88 88),(R (R Z5121 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2026,Z6438,Z2026,Z2026⟩,⟨Z2804,(R (R Z7433 u64 64) u88 88),Z2804,Z2804⟩⟩,⟨⟨Z372,Z3859,Z372,Z372⟩,⟨Z1360,(R Z5247 u93 93),Z1360,Z1360⟩,⟨(R u107 Z2226 107),Z6722,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2986,(R (R Z7596 u64 64) u92 92),Z2986,Z2986⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4496 u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1591,(R Z5578 u112 112),Z1591,Z1591⟩,⟨(R u109 Z2361 109),Z6863,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3179 u64 64),(R Z7746 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3470,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1127,Z5044,Z1127,Z1127⟩,⟨Z1887,Z6218,Z1887,Z1887⟩,⟨(R u120 Z2665 120),Z7196,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z297 u78 78),Z3688,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1279,(R (R (R Z5142 u14 14) u78 78) u93 93),Z1279,Z1279⟩,⟨Z2060,(R Z6480 u88 88),Z2060,Z2060⟩,⟨Z2828,(R (R Z7452 u64 64) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R Z5431 u22 22),Z1401,Z1401⟩,⟨(R u43 Z2244 43),Z6758,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3018 43),(R (R Z7646 u88 88) u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4759 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1622 u93 93),(R (R Z5716 u32 32) u93 93),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u49 Z2495 49),Z6915,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3204,Z7772,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3252,(R Z7796 u64 64),(R u1 Z9 1)⟩,⟨(R u84 Z922 84),Z4814,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1769,Z6012,Z1769,Z1769⟩,⟨(R u49 Z2528 49),(R Z6999 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3545,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1153,(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),Z1153,Z1153⟩,⟨Z1965,Z6340,Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R Z7250 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z342,Z3765,Z342,Z342⟩,⟨Z1318,(R (R Z5165 u14 14) u78 78),Z1318,Z1318⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6584,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7503 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4140 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1475,(R Z5511 u32 32),Z1475,Z1475⟩,⟨(R u45 Z2307 45),(R Z6824 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3078 u64 64),(R Z7688 u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u120 Z3308 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z971 84),(R (R (R Z4910 u14 14) u78 78) u93 93),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u107 Z1818 107),Z6084,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),(R (R Z7108 u88 88) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3581,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1174,(R (R Z5108 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1993,Z6406,Z1993,Z1993⟩,⟨(R u120 Z2771 120),Z7288,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u16 Z358 16),Z3820,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1341,(R (R (R Z5186 u14 14) u78 78) u112 112),Z1341,Z1341⟩,⟨Z2205,Z6644,Z2205,Z2205⟩,⟨Z2964,(R Z7556 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u16 Z576 16),Z4204,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5550 u32 32),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2325 109),Z6848,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3117 45),Z7721,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3378,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1064 u22 22),Z4982,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1867,Z6156,Z1867,Z1867⟩,⟨Z2636,Z7140,Z2636,Z2636⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3637,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R (R Z1222 u20 20) u22 22) u32 32),(R (R Z5126 u14 14) u78 78),(R (R (R Z1222 u20 20) u22 22) u32 32),(R (R (R Z1222 u20 20) u22 22) u32 32)⟩,⟨Z2043,(R Z6445 u64 64),Z2043,Z2043⟩,⟨(R Z2811 u56 56),Z7437,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z386,Z3866,Z386,Z386⟩,⟨Z1366,(R Z5261 u93 93),Z1366,Z1366⟩,⟨(R u107 Z2230 107),Z6729,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2990,Z7601,Z2990,Z2990⟩⟩,⟨⟨(R u109 Z657 109),(R Z4700 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1604,Z5597,Z1604,Z1604⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6871,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3183,(R Z7752 u92 92),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,(R (R Z5059 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u45 Z1892 45),Z6296,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u84 Z2670 84),Z7216,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z308,Z3712,Z308,Z308⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R (R Z5147 u14 14) u78 78) u93 93),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2076,(R Z6494 u92 92),Z2076,Z2076⟩,⟨(R u120 Z2868 120),Z7458,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z459,Z3997,Z459,Z459⟩,⟨(R Z1408 u92 92),(R Z5435 u22 22),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2248 43),Z6782,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3035 107),(R Z7652 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R Z4763 u14 14) u78 78) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1673 u88 88) u92 92),(R (R Z5782 u32 32) u112 112),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u113 Z2507 113),Z6944,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3208,Z7776,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3261,(R Z7836 u64 64),(R u65 Z19 65)⟩,⟨Z927,Z4825,Z927,Z927⟩,⟨Z1774,Z6034,Z1774,Z1774⟩,⟨(R u113 Z2549 113),Z7005,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3551,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1157,(R (R (R Z5095 u14 14) u22 22) u78 78),Z1157,Z1157⟩,⟨Z1975,(R Z6348 u64 64),Z1975,Z1975⟩,⟨Z2731,(R (R Z7256 u64 64) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z346,Z3794,Z346,Z346⟩,⟨Z1322,(R (R Z5170 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2177,(R Z6597 u64 64),Z2177,Z2177⟩,⟨(R u113 Z2928 113),Z7519,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4151 u14 14) u32 32) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1489,(R Z5521 u93 93),Z1489,Z1489⟩,⟨(R u45 Z2311 45),Z6833,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3089,(R Z7695 u92 92),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3320,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1018 84),(R (R Z4914 u14 14) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u107 Z1830 107),(R Z6097 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2591 49),(R Z7116 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3589,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1188,(R (R Z5113 u14 14) u78 78),Z1188,Z1188⟩,⟨Z2006,Z6420,Z2006,Z2006⟩,⟨(R u120 Z2776 120),Z7412,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z363,Z3830,Z363,Z363⟩,⟨Z1351,(R Z5210 u22 22),Z1351,Z1351⟩,⟨(R u43 Z2213 43),Z6676,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2975,(R (R Z7577 u64 64) u88 88),Z2975,Z2975⟩⟩,⟨⟨Z589,(R Z4216 u32 32),Z589,Z589⟩,⟨Z1583,(R Z5554 u112 112),Z1583,Z1583⟩,⟨Z2329,Z6852,Z2329,Z2329⟩,⟨(R u109 Z3134 109),(R Z7733 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z88,Z3417,Z88,Z88⟩,⟨Z1072,(R Z5013 u32 32),Z1072,Z1072⟩,⟨Z1876,Z6176,Z1876,Z1876⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z7144 u64 64),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z283,Z3653,Z283,Z283⟩,⟨(R (R (R Z1226 u20 20) u32 32) u56 56),(R (R Z5130 u14 14) u78 78),(R (R (R Z1226 u20 20) u32 32) u56 56),(R (R (R Z1226 u20 20) u32 32) u56 56)⟩,⟨Z2048,(R (R Z6456 u88 88) u92 92),Z2048,Z2048⟩,⟨(R u120 Z2817 120),Z7441,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3875,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1377,(R (R Z5272 u32 32) u112 112),Z1377,Z1377⟩,⟨(R u107 Z2235 107),(R Z6738 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2994,(R Z7629 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R u16 Z726 16),(R Z4741 u32 32),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1608,Z5630,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6891 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3191,(R (R Z7758 u64 64) u92 92),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z141,Z3498,Z141,Z141⟩,⟨Z1141,(R (R (R Z5063 u14 14) u32 32) u78 78),Z1141,Z1141⟩,⟨(R u109 Z1925 109),Z6306,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u84 Z2674 84),(R Z7227 u88 88),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z321,Z3719,Z321,Z321⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R (R Z5151 u14 14) u32 32) u78 78),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2082,Z6506,Z2082,Z2082⟩,⟨(R u120 Z2874 120),Z7466,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4052 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1416,(R Z5445 u22 22),Z1416,Z1416⟩,⟨(R u107 Z2270 107),Z6791,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3044 107),(R Z7656 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4769 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),Z5956,(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2512 113),(R Z6973 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3226,(R Z7781 u64 64),Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 Z3292 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z958 u20 20),Z4846,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1780,Z6050,Z1780,Z1780⟩,⟨(R u113 Z2553 113),(R Z7070 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3564,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1161,(R (R (R Z5100 u14 14) u22 22) u78 78),Z1161,Z1161⟩,⟨Z1984,Z6372,Z1984,Z1984⟩,⟨(R (R Z2757 u22 22) u56 56),Z7263,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z350,Z3800,Z350,Z350⟩,⟨Z1326,(R (R Z5175 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2197,Z6604,Z2197,Z2197⟩,⟨Z2942,Z7531,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4164 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1519,(R Z5527 u112 112),Z1519,Z1519⟩,⟨(R u109 Z2315 109),(R Z6840 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3100 u92 92),Z7702,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R Z4919 u14 14) u78 78),(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨Z1850,Z6118,Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R Z7128 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3596,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1192,(R (R (R Z5117 u14 14) u32 32) u78 78),Z1192,Z1192⟩,⟨Z2017,Z6430,Z2017,Z2017⟩,⟨Z2780,(R Z7423 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z367 16),Z3842,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1355 u92 92),(R Z5225 u32 32),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2219 43),Z6696,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2982,(R Z7588 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R Z613 u80 80),Z4388,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1587,Z5566,Z1587,Z1587⟩,⟨(R u45 Z2334 45),Z6858,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3145 109),(R Z7738 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3463,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1091 u81 81),(R Z5018 u32 32),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1882,Z6190,Z1882,Z1882⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z7192 u92 92),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨Z292,Z3675,Z292,Z292⟩,⟨Z1258,(R (R Z5135 u14 14) u78 78),Z1258,Z1258⟩,⟨Z2053,(R Z6468 u88 88),Z2053,Z2053⟩,⟨(R u120 Z2821 120),(R Z7445 u92 92),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3880,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1384,(R (R Z5421 u22 22) u32 32),Z1384,Z1384⟩,⟨(R u107 Z2239 107),Z6746,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2998,(R Z7641 u88 88),Z2998,Z2998⟩⟩,⟨⟨Z764,(R (R Z4755 u14 14) u78 78),Z764,Z764⟩,⟨Z1618,(R Z5669 u32 32),Z1618,Z1618⟩,⟨(R u49 Z2490 49),Z6902,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3199,(R (R Z7767 u64 64) u92 92),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3505,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1145 u88 88),(R (R Z5067 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1943,Z6314,Z1943,Z1943⟩,⟨(R u49 Z2687 49),(R Z7238 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z331,Z3739,Z331,Z331⟩,⟨Z1310,(R (R (R Z5156 u14 14) u32 32) u78 78),Z1310,Z1310⟩,⟨(R u120 Z2091 120),(R Z6532 u64 64),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 Z2883 120),(R Z7478 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z499,Z4076,Z499,Z499⟩,⟨(R (R Z1434 u20 20) u32 32),(R (R Z5461 u22 22) u93 93),(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨(R u107 Z2277 107),Z6800,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3061,(R Z7668 u88 88),Z3061,Z3061⟩⟩,⟨⟨Z883,(R Z4800 u22 22),Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5978,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6980 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3235 u64 64),(R Z7786 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3242,Z7792,(R u1 Z4 1)⟩,⟨(R Z908 u22 22),(R Z4805 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1755,Z6000,Z1755,Z1755⟩,⟨(R u49 Z2525 49),(R Z6994 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z174,Z3524,Z174,Z174⟩,⟨Z1150,(R (R (R Z5088 u14 14) u22 22) u78 78),Z1150,Z1150⟩,⟨Z1959,Z6328,Z1959,Z1959⟩,⟨(R u113 Z2713 113),(R Z7247 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z336,Z3761,Z336,Z336⟩,⟨Z1315,(R (R Z5162 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6566 u64 64) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7492,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4124 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1469,(R (R Z5483 u22 22) u112 112),Z1469,Z1469⟩,⟨(R u45 Z2300 45),(R Z6821 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3075 u64 64),(R (R Z7684 u64 64) u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z3301 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z968 84),(R (R Z4907 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u43 Z1793 43),Z6072,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2558 113),Z7086,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3575,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1166,(R (R (R Z5105 u14 14) u32 32) u78 78),Z1166,Z1166⟩,⟨Z1990,Z6392,Z1990,Z1990⟩,⟨Z2768,(R Z7277 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u16 Z355 16),Z3816,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1338,(R (R Z5182 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2202,Z6632,Z2202,Z2202⟩,⟨Z2959,(R Z7538 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4180 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1558,(R Z5541 u93 93),Z1558,Z1558⟩,⟨(R u109 Z2322 109),(R Z6845 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,Z7710,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,(R Z4963 u22 22),Z1042,Z1042⟩,⟨Z1862,Z6145,Z1862,Z1862⟩,⟨(R u113 Z2617 113),Z7137,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3620,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1197 u88 88),(R (R (R Z5122 u14 14) u78 78) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2032,Z6440,Z2032,Z2032⟩,⟨Z2807,(R Z7434 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z373 16),Z3860,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1361,(R Z5248 u32 32),Z1361,Z1361⟩,⟨(R u107 Z2227 107),Z6723,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2987,Z7597,Z2987,Z2987⟩⟩,⟨⟨Z618,(R (R Z4536 u93 93) u112 112),Z618,Z618⟩,⟨Z1592,Z5585,Z1592,Z1592⟩,⟨(R u109 Z2363 109),(R Z6868 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3180 u64 64),(R (R Z7747 u64 64) u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3471,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,(R Z5048 u112 112),Z1128,Z1128⟩,⟨Z1888,Z6220,Z1888,Z1888⟩,⟨(R u120 Z2666 120),Z7200,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z298 u78 78),Z3707,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1283,(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),Z1283,Z1283⟩,⟨Z2062,(R Z6484 u88 88),Z2062,Z2062⟩,⟨Z2833,Z7453,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R (R Z5432 u22 22) u93 93),Z1403,Z1403⟩,⟨(R u43 Z2245 43),Z6762,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3028 107),(R (R Z7649 u88 88) u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4760 u14 14) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1624 u93 93),(R Z5753 u32 32),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u49 Z2496 49),Z6935,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3205,Z7773,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3255,Z7806,(R u1 Z12 1)⟩,⟨(R u84 Z923 84),(R Z4815 u93 93),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1770,Z6016,Z1770,Z1770⟩,⟨(R u49 Z2529 49),(R (R Z7000 u64 64) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z178,Z3546,Z178,Z178⟩,⟨Z1154,(R (R (R (R Z5092 u14 14) u22 22) u32 32) u78 78),Z1154,Z1154⟩,⟨Z1967,Z6342,Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R Z7251 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z343,Z3767,Z343,Z343⟩,⟨Z1319,(R (R Z5166 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2155,Z6586,Z2155,Z2155⟩,⟨Z2916,(R Z7509 u88 88),Z2916,Z2916⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4144 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1477,Z5512,Z1477,Z1477⟩,⟨(R u45 Z2308 45),(R Z6827 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3079,(R Z7689 u92 92),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3313 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z972 84),(R (R (R Z4911 u14 14) u32 32) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u107 Z1819 107),Z6092,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R Z7109 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3582,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1185,(R (R Z5109 u14 14) u78 78),Z1185,Z1185⟩,⟨Z1994,(R Z6410 u92 92),Z1994,Z1994⟩,⟨(R u120 Z2773 120),(R Z7289 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z359,Z3821,Z359,Z359⟩,⟨Z1342,(R (R Z5190 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2206,Z6646,Z2206,Z2206⟩,⟨Z2965,(R Z7560 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z577 16),Z4207,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5551,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2326 109),Z6849,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3119 45),Z7728,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3380,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1065 u22 22),(R Z4992 u32 32),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1870,Z6160,Z1870,Z1870⟩,⟨(R (R Z2650 u20 20) u56 56),Z7141,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3639,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R (R (R (R Z1223 u20 20) u22 22) u32 32) u56 56),(R (R (R Z5127 u14 14) u78 78) u93 93),(R (R (R (R Z1223 u20 20) u22 22) u32 32) u56 56),(R (R (R (R Z1223 u20 20) u22 22) u32 32) u56 56)⟩,⟨Z2044,(R Z6446 u64 64),Z2044,Z2044⟩,⟨(R Z2812 u56 56),Z7438,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z392,Z3868,Z392,Z392⟩,⟨Z1368,(R Z5265 u93 93),Z1368,Z1368⟩,⟨(R u107 Z2232 107),(R Z6730 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2991,Z7602,Z2991,Z2991⟩⟩,⟨⟨(R u109 Z659 109),(R Z4704 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1605,(R (R Z5612 u32 32) u112 112),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6872,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3184 u64 64),(R (R Z7753 u64 64) u92 92),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1138,(R (R Z5060 u14 14) u78 78),Z1138,Z1138⟩,⟨(R u45 Z1899 45),Z6298,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u120 Z2671 120),(R Z7217 u92 92),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z309,Z3713,Z309,Z309⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R (R Z5148 u14 14) u32 32) u78 78),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u120 Z2078 120),(R Z6496 u92 92),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2869 120),Z7459,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z475,(R Z4012 u32 32),Z475,Z475⟩,⟨(R Z1409 u92 92),(R Z5437 u22 22),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2249 43),(R Z6783 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3037 107),(R Z7653 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4765 u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1674 u80 80) u92 92),(R Z5797 u112 112),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2508 113),(R Z6958 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3209,Z7777,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3262,(R Z7845 u64 64),(R u65 Z20 65)⟩,⟨(R Z934 u81 81),(R Z4828 u32 32),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1775,Z6036,Z1775,Z1775⟩,⟨(R u113 Z2550 113),(R Z7008 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z182,Z3553,Z182,Z182⟩,⟨Z1158,(R (R (R Z5096 u14 14) u22 22) u78 78),Z1158,Z1158⟩,⟨Z1976,Z6350,Z1976,Z1976⟩,⟨Z2734,Z7257,Z2734,Z2734⟩⟩,⟨⟨Z347,Z3795,Z347,Z347⟩,⟨Z1323,(R (R Z5171 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2178,(R Z6598 u64 64),Z2178,Z2178⟩,⟨(R u113 Z2930 113),Z7520,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4152 u14 14) u32 32) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1490,(R Z5522 u32 32),Z1490,Z1490⟩,⟨(R u45 Z2312 45),Z6837,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3090,(R (R Z7696 u64 64) u92 92),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3322,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1019 84),(R (R Z4915 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1833,(R Z6099 u64 64),Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3591,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1189,(R (R Z5114 u14 14) u78 78),Z1189,Z1189⟩,⟨Z2008,Z6422,Z2008,Z2008⟩,⟨Z2777,(R Z7413 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u16 Z364 16),Z3833,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1352,(R (R Z5211 u22 22) u93 93),Z1352,Z1352⟩,⟨(R u43 Z2214 43),Z6680,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2976,(R Z7578 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z593,(R Z4236 u112 112),Z593,Z593⟩,⟨Z1584,Z5556,Z1584,Z1584⟩,⟨(R u45 Z2330 45),Z6853,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3137 109),(R Z7735 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3434,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1078,(R Z5014 u32 32),Z1078,Z1078⟩,⟨Z1877,Z6182,Z1877,Z1877⟩,⟨(R (R Z2654 u20 20) u56 56),Z7146,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z285,Z3654,Z285,Z285⟩,⟨(R (R (R (R Z1227 u20 20) u22 22) u32 32) u56 56),(R (R Z5131 u14 14) u78 78),(R (R (R (R Z1227 u20 20) u22 22) u32 32) u56 56),(R (R (R (R Z1227 u20 20) u22 22) u32 32) u56 56)⟩,⟨Z2049,(R Z6460 u88 88),Z2049,Z2049⟩,⟨(R u120 Z2818 120),Z7442,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3876,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1381,(R Z5276 u32 32),Z1381,Z1381⟩,⟨(R u107 Z2236 107),Z6739,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2995,(R (R Z7633 u88 88) u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4751 u14 14) u78 78),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1615,Z5640,Z1615,Z1615⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6892,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3193,(R (R Z7762 u64 64) u92 92),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z159,Z3500,Z159,Z159⟩,⟨(R Z1142 u88 88),(R (R Z5064 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1930 109),Z6308,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,(R (R Z7228 u88 88) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z328,Z3733,Z328,Z328⟩,⟨Z1307,(R (R (R (R Z5152 u14 14) u32 32) u78 78) u112 112),Z1307,Z1307⟩,⟨(R u120 Z2085 120),Z6518,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2877 120),Z7472,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z488,Z4056,Z488,Z488⟩,⟨Z1417,(R Z5451 u22 22),Z1417,Z1417⟩,⟨(R u107 Z2271 107),(R Z6792 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3045 107),(R Z7657 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4771,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5960,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6974 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3229,Z7782,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3294,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z959 u20 20),(R Z4861 u32 32),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1781,Z6052,Z1781,Z1781⟩,⟨(R u113 Z2554 113),Z7071,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3566,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1162,(R (R (R Z5101 u14 14) u22 22) u78 78),Z1162,Z1162⟩,⟨Z1985,Z6376,Z1985,Z1985⟩,⟨(R Z2759 u22 22),(R Z7264 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z351,Z3810,Z351,Z351⟩,⟨Z1327,(R (R Z5176 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2198,Z6608,Z2198,Z2198⟩,⟨Z2946,Z7533,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4168 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1526,Z5529,Z1526,Z1526⟩,⟨(R u109 Z2316 109),(R Z6841 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3101 u92 92),Z7703,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R Z4920 u14 14) u78 78),(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨Z1853,Z6120,Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R Z7129 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3601,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1193,(R (R Z5118 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2018,Z6432,Z2018,Z2018⟩,⟨Z2785,(R (R Z7424 u88 88) u92 92),Z2785,Z2785⟩⟩,⟨⟨Z369,Z3847,Z369,Z369⟩,⟨(R Z1356 u92 92),Z5234,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2222 43),Z6713,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2983,(R Z7589 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4396,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1588,(R Z5567 u112 112),Z1588,Z1588⟩,⟨(R u45 Z2335 45),Z6859,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3153 u93 93),(R Z7739 u92 92),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3464,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1093 u81 81) u93 93),(R Z5019 u32 32),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1884,(R Z6194 u92 92),Z1884,Z1884⟩,⟨Z2662,Z7193,Z2662,Z2662⟩⟩,⟨⟨(R Z294 u78 78),Z3680,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1260,(R (R Z5136 u14 14) u78 78),Z1260,Z1260⟩,⟨Z2054,(R Z6469 u88 88),Z2054,Z2054⟩,⟨(R u120 Z2822 120),(R Z7447 u92 92),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1385,(R Z5422 u22 22),Z1385,Z1385⟩,⟨(R u107 Z2240 107),(R Z6747 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2999,(R (R Z7642 u64 64) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z767,(R (R Z4756 u14 14) u78 78),Z767,Z767⟩,⟨(R Z1619 u93 93),(R Z5671 u32 32),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u49 Z2491 49),Z6906,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3200,(R (R Z7768 u64 64) u92 92),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3506,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1146,(R (R (R Z5068 u14 14) u78 78) u112 112),Z1146,Z1146⟩,⟨Z1949,Z6316,Z1949,Z1949⟩,⟨(R u49 Z2688 49),Z7239,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z332,Z3756,Z332,Z332⟩,⟨Z1311,(R (R Z5157 u14 14) u78 78),Z1311,Z1311⟩,⟨(R u120 Z2094 120),(R Z6534 u92 92),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u120 Z2887 120),(R Z7482 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z500,(R Z4084 u32 32),Z500,Z500⟩,⟨(R (R Z1435 u20 20) u32 32),(R Z5473 u22 22),(R (R Z1435 u20 20) u32 32),(R (R Z1435 u20 20) u32 32)⟩,⟨(R u107 Z2278 107),(R Z6808 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3067,(R (R Z7672 u64 64) u88 88),Z3067,Z3067⟩⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R Z4801 u22 22),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1731,Z5980,Z1731,Z1731⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R Z6981 u64 64) u88 88),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨(R Z3236 u64 64),Z7787,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3246,(R Z7793 u64 64),(R u1 Z5 1)⟩,⟨(R u84 Z920 84),(R Z4812 u22 22),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1756,Z6006,Z1756,Z1756⟩,⟨(R u49 Z2526 49),(R Z6995 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3525,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1151,(R (R (R Z5089 u14 14) u22 22) u78 78),Z1151,Z1151⟩,⟨Z1962,Z6332,Z1962,Z1962⟩,⟨(R u113 Z2714 113),(R Z7248 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z340,Z3762,Z340,Z340⟩,⟨Z1316,(R (R Z5163 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6568 u64 64) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7498,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4132 u14 14) u22 22) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1470,(R Z5485 u22 22),Z1470,Z1470⟩,⟨(R u45 Z2301 45),(R Z6822 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3076,(R (R Z7686 u64 64) u88 88),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3303,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u84 Z969 84),(R (R Z4908 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u43 Z1801 43),Z6076,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2574,Z7092,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z206 1),Z3578,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,(R (R Z5106 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1991,(R Z6402 u88 88),Z1991,Z1991⟩,⟨Z2769,Z7281,Z2769,Z2769⟩⟩,⟨⟨Z356,Z3817,Z356,Z356⟩,⟨Z1339,(R (R (R Z5184 u14 14) u78 78) u112 112),Z1339,Z1339⟩,⟨Z2203,Z6636,Z2203,Z2203⟩,⟨Z2961,(R Z7545 u64 64),Z2961,Z2961⟩⟩,⟨⟨Z559,(R (R Z4184 u14 14) u78 78),Z559,Z559⟩,⟨Z1560,(R Z5542 u32 32),Z1560,Z1560⟩,⟨(R u109 Z2323 109),(R Z6846 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3108 45),(R Z7711 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1057,(R Z4969 u32 32),Z1057,Z1057⟩,⟨Z1864,Z6148,Z1864,Z1864⟩,⟨Z2626,Z7138,Z2626,Z2626⟩⟩,⟨⟨(R Z270 u22 22),Z3633,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1198 u88 88),(R (R Z5124 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2038,Z6442,Z2038,Z2038⟩,⟨(R Z2809 u56 56),Z7435,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z380,Z3861,Z380,Z380⟩,⟨Z1362,Z5251,Z1362,Z1362⟩,⟨(R u107 Z2228 107),Z6725,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2988,Z7599,Z2988,Z2988⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4572 u32 32) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1593 u32 32),Z5586,(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6869,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3181 u64 64),(R Z7748 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3488,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1129,(R Z5049 u112 112),Z1129,Z1129⟩,⟨Z1889,Z6226,Z1889,Z1889⟩,⟨(R u120 (R u84 Z2667 84) 120),(R Z7201 u64 64),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R Z299 u78 78),Z3708,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1284,(R (R (R Z5145 u14 14) u78 78) u93 93),Z1284,Z1284⟩,⟨Z2064,(R Z6488 u88 88),Z2064,Z2064⟩,⟨Z2839,Z7455,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z449 65),Z3886,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,(R (R Z5433 u22 22) u32 32),Z1404,Z1404⟩,⟨(R u43 Z2246 43),(R Z6763 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3031 107),(R (R Z7650 u88 88) u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z776,(R (R Z4761 u14 14) u78 78),Z776,Z776⟩,⟨Z1655,(R Z5754 u32 32),Z1655,Z1655⟩,⟨(R u49 Z2505 49),(R Z6936 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3206,Z7774,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3258,(R Z7822 u64 64),(R u1 Z14 1)⟩,⟨(R u84 Z924 84),(R Z4816 u32 32),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1771,Z6020,Z1771,Z1771⟩,⟨(R u49 Z2531 49),Z7001,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3547,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1155,(R (R (R Z5093 u14 14) u22 22) u78 78),Z1155,Z1155⟩,⟨Z1970,Z6344,Z1970,Z1970⟩,⟨(R u113 Z2725 113),(R Z7253 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z344,Z3774,Z344,Z344⟩,⟨Z1320,(R (R (R Z5167 u14 14) u78 78) u112 112),Z1320,Z1320⟩,⟨Z2175,Z6588,Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4148 u14 14) u78 78) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1487,Z5514,Z1487,Z1487⟩,⟨(R u45 Z2309 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3080,(R Z7693 u92 92),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R (R Z4912 u14 14) u78 78),Z979,Z979⟩,⟨(R u107 Z1827 107),Z6094,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),(R Z7110 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3583,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1186,(R (R (R Z5110 u14 14) u78 78) u112 112),Z1186,Z1186⟩,⟨Z1995,Z6414,Z1995,Z1995⟩,⟨(R u120 Z2774 120),(R Z7292 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z360,Z3823,Z360,Z360⟩,⟨Z1343,(R (R Z5191 u14 14) u78 78),Z1343,Z1343⟩,⟨(R u43 Z2210 43),Z6656,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2970,(R Z7563 u64 64),Z2970,Z2970⟩⟩,⟨⟨Z579,Z4208,Z579,Z579⟩,⟨(R (R Z1570 u78 78) u93 93),Z5552,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2327 109),Z6850,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3121 45),Z7730,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3382,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1067 u22 22),(R (R Z5002 u32 32) u93 93),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1874,(R Z6168 u64 64),Z1874,Z1874⟩,⟨(R (R Z2651 u20 20) u56 56),Z7142,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z276,Z3641,Z276,Z276⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z5128 u14 14) u32 32) u78 78),(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,⟨Z2046,(R Z6447 u64 64),Z2046,Z2046⟩,⟨(R u120 Z2815 120),Z7439,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3873,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1369,(R Z5267 u93 93),Z1369,Z1369⟩,⟨(R u107 Z2233 107),Z6733,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2992,(R Z7604 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4732,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1606,(R Z5614 u32 32),Z1606,Z1606⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6873 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3185,(R Z7755 u92 92),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,(R (R Z5061 u14 14) u78 78),Z1139,Z1139⟩,⟨(R u109 Z1918 109),Z6300,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 (R u84 Z2672 84) 120),Z7225,(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨Z310,Z3716,Z310,Z310⟩,⟨(R Z1304 u81 81),(R (R (R Z5149 u14 14) u32 32) u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2079,Z6498,Z2079,Z2079⟩,⟨(R u120 Z2871 120),(R Z7460 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z480 u14 14),Z4016,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1410 u92 92),(R (R Z5438 u22 22) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2250 43),Z6784,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3041 107),(R Z7654 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4766 u14 14) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z5854 u112 112),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R Z6970 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3210,Z7778,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3263,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R Z4833 u112 112),Z936,Z936⟩,⟨Z1776,Z6044,Z1776,Z1776⟩,⟨(R u113 Z2551 113),(R Z7030 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3555,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1159,(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),Z1159,Z1159⟩,⟨Z1981,Z6352,Z1981,Z1981⟩,⟨(R Z2755 u56 56),Z7259,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z348,Z3797,Z348,Z348⟩,⟨Z1324,(R (R Z5172 u14 14) u78 78),Z1324,Z1324⟩,⟨Z2195,(R Z6599 u64 64),Z2195,Z2195⟩,⟨(R u113 Z2934 113),(R Z7522 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4156 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1491,Z5523,Z1491,Z1491⟩,⟨(R u109 Z2313 109),(R Z6838 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3095,Z7697,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1025 84),(R (R (R Z4916 u14 14) u78 78) u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1837,Z6112,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z7125,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3593,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,(R (R Z5115 u14 14) u78 78),Z1190,Z1190⟩,⟨Z2012,Z6424,Z2012,Z2012⟩,⟨Z2778,Z7421,Z2778,Z2778⟩⟩,⟨⟨Z365,Z3835,Z365,Z365⟩,⟨Z1353,Z5223,Z1353,Z1353⟩,⟨(R u43 Z2216 43),Z6692,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2978,Z7585,Z2978,Z2978⟩⟩,⟨⟨Z606,Z4244,Z606,Z606⟩,⟨Z1585,Z5559,Z1585,Z1585⟩,⟨(R u45 Z2331 45),(R Z6855 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3139 109),(R Z7736 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1089 u81 81) u93 93),(R Z5015 u32 32),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1878,Z6184,Z1878,Z1878⟩,⟨(R u120 Z2659 120),(R Z7162 u64 64),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z286,Z3671,Z286,Z286⟩,⟨Z1254,(R (R Z5132 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2050,(R Z6464 u88 88),Z2050,Z2050⟩,⟨(R u120 Z2819 120),(R Z7443 u64 64),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3878,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1382,Z5297,Z1382,Z1382⟩,⟨(R u107 Z2237 107),Z6740,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2996,(R Z7634 u88 88),Z2996,Z2996⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1616,(R (R Z5653 u32 32) u93 93),Z1616,Z1616⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6893,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3195,(R Z7764 u92 92),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3501,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1143 u88 88),(R (R Z5065 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1931 109),(R Z6310 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),(R Z7229 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z329,Z3735,Z329,Z329⟩,⟨Z1308,(R (R (R Z5154 u14 14) u32 32) u78 78),Z1308,Z1308⟩,⟨(R u120 Z2087 120),Z6526,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2878 120),(R Z7473 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z489,(R Z4064 u22 22),Z489,Z489⟩,⟨Z1423,(R (R (R Z5454 u22 22) u32 32) u93 93),Z1423,Z1423⟩,⟨(R u107 Z2272 107),(R Z6796 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3047,(R (R Z7659 u64 64) u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4774 u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5972,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6976 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3232 u64 64),Z7783,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z3295 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z960 u20 20),(R Z4865 u32 32),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1782,(R Z6056 u88 88),Z1782,Z1782⟩,⟨(R u113 Z2555 113),Z7073,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z189,Z3569,Z189,Z189⟩,⟨Z1163,(R (R Z5102 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1986,Z6380,Z1986,Z1986⟩,⟨(R (R Z2760 u22 22) u56 56),Z7269,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨Z352,Z3811,Z352,Z352⟩,⟨Z1328,(R (R (R Z5178 u14 14) u78 78) u112 112),Z1328,Z1328⟩,⟨Z2199,Z6612,Z2199,Z2199⟩,⟨Z2950,Z7534,Z2950,Z2950⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4169 u14 14) u78 78) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1541 u22 22) u32 32),Z5531,(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u109 Z2317 109),(R Z6842 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3102 u92 92),(R Z7704 u64 64),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4927 u32 32),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1856,(R Z6124 u88 88),Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R Z7131 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,Z3602,Z244,Z244⟩,⟨Z1194,(R (R Z5119 u14 14) u78 78),Z1194,Z1194⟩,⟨Z2020,Z6434,Z2020,Z2020⟩,⟨Z2787,(R Z7425 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z370 16),Z3854,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1358,Z5235,Z1358,Z1358⟩,⟨(R u43 Z2224 43),(R Z6719 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2984,(R Z7594 u92 92),Z2984,Z2984⟩⟩,⟨⟨(R Z615 u92 92),(R Z4452 u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1589,Z5569,Z1589,Z1589⟩,⟨(R u45 Z2337 45),Z6860,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,(R (R Z7740 u64 64) u92 92),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z5020 u32 32),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1885,Z6198,Z1885,Z1885⟩,⟨(R u84 Z2663 84),Z7194,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z295 u78 78),Z3683,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1261,(R (R Z5137 u14 14) u78 78),Z1261,Z1261⟩,⟨Z2056,(R Z6472 u88 88),Z2056,Z2056⟩,⟨(R u120 Z2823 120),(R Z7450 u92 92),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1386,(R (R Z5426 u22 22) u112 112),Z1386,Z1386⟩,⟨(R u107 Z2241 107),Z6753,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3005 43),(R (R Z7643 u88 88) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4757 u14 14) u78 78) u93 93),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1620 u93 93),Z5692,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u49 Z2492 49),(R Z6907 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3202,Z7770,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3517,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1147 u88 88),(R (R Z5070 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1955,Z6320,Z1955,Z1955⟩,⟨(R u49 Z2694 49),Z7240,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z333,Z3758,Z333,Z333⟩,⟨Z1312,(R (R Z5158 u14 14) u78 78),Z1312,Z1312⟩,⟨(R Z2097 u112 112),(R Z6540 u92 92),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7484,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z501,Z4088,Z501,Z501⟩,⟨(R (R Z1438 u20 20) u32 32),(R Z5474 u22 22),(R (R Z1438 u20 20) u32 32),(R (R Z1438 u20 20) u32 32)⟩,⟨(R Z2294 u112 112),Z6812,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3072,(R Z7673 u88 88),Z3072,Z3072⟩⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R Z4802 u22 22) u93 93),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1742,(R Z5984 u88 88),Z1742,Z1742⟩,⟨Z2522,(R Z6982 u92 92),Z2522,Z2522⟩,⟨Z3237,Z7788,Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3250,(R Z7795 u64 64),(R u1 Z8 1)⟩,⟨(R u84 Z921 84),Z4813,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1768,Z6008,Z1768,Z1768⟩,⟨(R u49 Z2527 49),(R Z6997 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z176,Z3540,Z176,Z176⟩,⟨Z1152,(R (R (R Z5090 u14 14) u22 22) u78 78),Z1152,Z1152⟩,⟨Z1964,Z6336,Z1964,Z1964⟩,⟨(R u113 Z2718 113),(R Z7249 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z341,Z3763,Z341,Z341⟩,⟨Z1317,(R (R Z5164 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6574,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2893,(R Z7500 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z509,(R (R Z4136 u14 14) u78 78),Z509,Z509⟩,⟨Z1471,(R (R Z5489 u22 22) u112 112),Z1471,Z1471⟩,⟨(R u45 Z2306 45),(R Z6823 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3077 u64 64),(R (R Z7687 u64 64) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z3305 120),Z35,Z35⟩,⟨(R u84 Z970 84),(R (R Z4909 u14 14) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u107 Z1815 107),Z6080,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,Z7098,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z211 1),Z3579,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1168,(R (R Z5107 u14 14) u78 78),Z1168,Z1168⟩,⟨Z1992,(R Z6404 u88 88),Z1992,Z1992⟩,⟨Z2770,(R Z7282 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z357,Z3818,Z357,Z357⟩,⟨Z1340,(R (R (R Z5185 u14 14) u78 78) u112 112),Z1340,Z1340⟩,⟨Z2204,Z6640,Z2204,Z2204⟩,⟨Z2962,(R Z7551 u64 64),Z2962,Z2962⟩⟩,⟨⟨Z565,(R (R Z4188 u14 14) u78 78),Z565,Z565⟩,⟨Z1563,(R Z5544 u32 32),Z1563,Z1563⟩,⟨(R u109 Z2324 109),(R (R Z6847 u64 64) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3115 45),Z7716,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1063 u22 22),(R Z4981 u32 32),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1866,Z6152,Z1866,Z1866⟩,⟨Z2628,Z7139,Z2628,Z2628⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3635,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R Z1199 u88 88),(R (R Z5125 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,Z6444,Z2041,Z2041⟩,⟨(R Z2810 u56 56),Z7436,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z383,Z3863,Z383,Z383⟩,⟨Z1365,(R (R Z5258 u32 32) u93 93),Z1365,Z1365⟩,⟨(R u107 Z2229 107),Z6726,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2989,Z7600,Z2989,Z2989⟩⟩,⟨⟨(R u45 Z638 45),(R Z4580 u32 32),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1603,(R Z5588 u32 32),Z1603,Z1603⟩,⟨Z2382,Z6870,Z2382,Z2382⟩,⟨(R Z3182 u64 64),(R Z7750 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1130,(R (R (R Z5058 u14 14) u22 22) u78 78),Z1130,Z1130⟩,⟨Z1890,(R Z6230 u64 64),Z1890,Z1890⟩,⟨(R u84 Z2669 84),(R Z7205 u92 92),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z300,Z3710,Z300,Z300⟩,⟨Z1296,(R (R (R Z5146 u14 14) u78 78) u93 93),Z1296,Z1296⟩,⟨Z2067,(R (R Z6492 u64 64) u88 88),Z2067,Z2067⟩,⟨(R u120 Z2867 120),Z7457,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z455,(R (R Z3980 u14 14) u78 78),Z455,Z455⟩,⟨(R Z1407 u92 92),(R Z5434 u22 22),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2247 43),(R Z6781 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3033 107),(R (R (R Z7651 u64 64) u88 88) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4762 u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R Z5756 u32 32) u112 112),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2506 113),Z6939,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3207,(R Z7775 u64 64),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3260,(R Z7829 u64 64),(R u1 Z18 1)⟩,⟨Z926,Z4819,Z926,Z926⟩,⟨Z1772,Z6032,Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z7003,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z180,Z3550,Z180,Z180⟩,⟨Z1156,(R (R (R Z5094 u14 14) u22 22) u78 78),Z1156,Z1156⟩,⟨Z1973,(R Z6346 u64 64),Z1973,Z1973⟩,⟨(R u113 Z2726 113),(R Z7255 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z345,Z3793,Z345,Z345⟩,⟨Z1321,(R (R Z5169 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2176,Z6594,Z2176,Z2176⟩,⟨(R u113 Z2924 113),(R Z7512 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4149 u14 14) u32 32) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1488,Z5519,Z1488,Z1488⟩,⟨(R u45 Z2310 45),(R Z6829 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3083,(R Z7694 u92 92),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z988 u81 81),(R (R Z4913 u14 14) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u107 Z1828 107),Z6096,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2590 49),(R Z7112 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3585,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1187,(R (R Z5112 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1996,Z6418,Z1996,Z1996⟩,⟨(R u120 Z2775 120),Z7400,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u16 Z361 16),Z3825,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1350,(R (R Z5192 u14 14) u78 78),Z1350,Z1350⟩,⟨(R u43 Z2212 43),Z6664,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2973,(R Z7569 u88 88),Z2973,Z2973⟩⟩,⟨⟨(R u16 Z582 16),(R Z4211 u93 93),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1572,Z5553,Z1572,Z1572⟩,⟨(R u109 Z2328 109),Z6851,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3125 45),(R Z7732 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨Z87,Z3388,Z87,Z87⟩,⟨Z1071,(R Z5012 u32 32),Z1071,Z1071⟩,⟨Z1875,Z6174,Z1875,Z1875⟩,⟨(R Z2652 u20 20),Z7143,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z277,Z3652,Z277,Z277⟩,⟨(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R Z5129 u14 14) u78 78),(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R (R Z1225 u22 22) u32 32) u56 56)⟩,⟨Z2047,(R Z6452 u88 88),Z2047,Z2047⟩,⟨(R u120 Z2816 120),Z7440,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z402 u88 88),Z3874,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1371,(R Z5270 u32 32),Z1371,Z1371⟩,⟨(R u107 Z2234 107),(R Z6736 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2993,(R Z7626 u64 64),Z2993,Z2993⟩⟩,⟨⟨Z724,(R (R Z4733 u14 14) u78 78),Z724,Z724⟩,⟨Z1607,Z5629,Z1607,Z1607⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6889 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3188,(R Z7757 u92 92),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z139,Z3496,Z139,Z139⟩,⟨Z1140,(R (R (R Z5062 u14 14) u78 78) u93 93),Z1140,Z1140⟩,⟨(R u109 Z1924 109),(R Z6304 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 (R u84 Z2673 84) 120),(R Z7226 u64 64),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨Z320,Z3718,Z320,Z320⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R (R Z5150 u14 14) u32 32) u78 78),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u120 Z2081 120),Z6501,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2872 120),Z7462,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z483,(R Z4032 u112 112),Z483,Z483⟩,⟨(R Z1411 u92 92),(R Z5440 u22 22),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2252 43),Z6787,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3042 107),(R Z7655 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R u16 (R Z798 u14 14) 16) u32 32),(R (R Z4767 u14 14) u78 78),(R (R u16 (R Z798 u14 14) 16) u32 32),(R (R u16 (R Z798 u14 14) 16) u32 32)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5906 u88 88),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2511 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3211,Z7779,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3291,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z957 u20 20),(R Z4839 u32 32),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1779,Z6048,Z1779,Z1779⟩,⟨(R u113 Z2552 113),(R Z7033 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z185,Z3557,Z185,Z185⟩,⟨Z1160,(R (R (R Z5099 u14 14) u22 22) u78 78),Z1160,Z1160⟩,⟨Z1982,(R Z6356 u88 88),Z1982,Z1982⟩,⟨(R (R Z2756 u22 22) u56 56),Z7261,(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨Z349,Z3799,Z349,Z349⟩,⟨Z1325,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1325,Z1325⟩,⟨Z2196,(R Z6600 u64 64),Z2196,Z2196⟩,⟨(R u113 Z2937 113),(R (R Z7530 u64 64) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4160 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1492,Z5525,Z1492,Z1492⟩,⟨(R u109 Z2314 109),(R Z6839 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3099,Z7701,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1031 84),(R (R Z4918 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1849,Z6116,Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z7126,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3595,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1191,(R (R (R Z5116 u14 14) u78 78) u93 93),Z1191,Z1191⟩,⟨Z2015,Z6426,Z2015,Z2015⟩,⟨Z2779,(R Z7422 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z366,Z3837,Z366,Z366⟩,⟨(R Z1354 u92 92),(R Z5224 u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2217 43),Z6694,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2979,Z7586,Z2979,Z2979⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4248,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1586,(R Z5561 u112 112),Z1586,Z1586⟩,⟨(R u45 Z2332 45),Z6857,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3143 109),(R Z7737 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1090 u81 81) u93 93),(R (R Z5016 u32 32) u112 112),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1879,(R Z6188 u88 88),Z1879,Z1879⟩,⟨(R u120 Z2660 120),Z7191,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z289,Z3672,Z289,Z289⟩,⟨Z1255,(R (R (R Z5133 u14 14) u78 78) u112 112),Z1255,Z1255⟩,⟨Z2051,(R Z6466 u88 88),Z2051,Z2051⟩,⟨(R u120 Z2820 120),(R Z7444 u92 92),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨Z1383,(R Z5418 u22 22),Z1383,Z1383⟩,⟨(R u107 Z2238 107),Z6742,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2997,(R Z7640 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z750,(R (R Z4754 u14 14) u78 78),Z750,Z750⟩,⟨Z1617,(R (R Z5667 u32 32) u112 112),Z1617,Z1617⟩,⟨(R Z2456 u64 64),Z6895,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3197,(R (R Z7765 u64 64) u92 92),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3503,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1144 u88 88),(R (R Z5066 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1939,(R Z6312 u92 92),Z1939,Z1939⟩,⟨(R u49 Z2686 49),(R Z7236 u88 88),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z330,Z3737,Z330,Z330⟩,⟨Z1309,(R (R (R Z5155 u14 14) u32 32) u78 78),Z1309,Z1309⟩,⟨Z2088,Z6528,Z2088,Z2088⟩,⟨(R u120 Z2880 120),Z7477,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z495,Z4072,Z495,Z495⟩,⟨Z1429,(R (R (R Z5459 u22 22) u93 93) u112 112),Z1429,Z1429⟩,⟨(R u107 Z2276 107),Z6797,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3052,(R Z7667 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4799 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5976,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6977 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3234 u64 64),Z7784,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3297,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z962,(R (R Z4904 u14 14) u78 78),Z962,Z962⟩,⟨Z1784,Z6058,Z1784,Z1784⟩,⟨(R u113 Z2556 113),Z7080,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3572,Z194,Z194⟩,⟨Z1164,(R (R Z5103 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1987,Z6384,Z1987,Z1987⟩,⟨(R u120 Z2762 120),(R Z7271 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z353,Z3813,Z353,Z353⟩,⟨Z1329,(R (R Z5180 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2200,Z6616,Z2200,Z2200⟩,⟨Z2957,Z7535,Z2957,Z2957⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4171 u14 14) u78 78) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u32 32),(R (R Z5532 u32 32) u93 93),(R (R (R Z1545 u14 14) u22 22) u32 32),(R (R (R Z1545 u14 14) u22 22) u32 32)⟩,⟨(R u109 Z2319 109),(R Z6843 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3103 u92 92),Z7706,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u92 92),(R Z4954 u22 22),(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,⟨Z1858,Z6140,Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R Z7134 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z3606,Z247,Z247⟩,⟨(R Z1195 u88 88),(R (R Z5120 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2021,Z6436,Z2021,Z2021⟩,⟨Z2803,(R Z7432 u88 88),Z2803,Z2803⟩⟩,⟨⟨(R u16 Z371 16),Z3858,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1359 u92 92),Z5244,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2225 43),(R Z6721 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2985,(R Z7595 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4476 u32 32),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1590,Z5571,Z1590,Z1590⟩,⟨(R u109 Z2360 109),(R Z6862 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3176,(R Z7745 u92 92),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3467,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1126,(R Z5042 u112 112),Z1126,Z1126⟩,⟨Z1886,Z6206,Z1886,Z1886⟩,⟨(R u84 Z2664 84),Z7195,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z296,Z3684,Z296,Z296⟩,⟨Z1278,(R (R (R (R Z5138 u14 14) u32 32) u78 78) u93 93),Z1278,Z1278⟩,⟨Z2058,(R Z6476 u88 88),Z2058,Z2058⟩,⟨Z2827,(R Z7451 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1397,(R Z5428 u22 22),Z1397,Z1397⟩,⟨(R u43 Z2243 43),(R Z6754 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3009 43),(R (R Z7644 u88 88) u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4758 u14 14) u32 32) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1621 u93 93),(R (R (R Z5712 u32 32) u93 93) u112 112),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2493 49),Z6910,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3203,Z7771,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z172,Z3519,Z172,Z172⟩,⟨Z1148,(R (R Z5071 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1956,Z6324,Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z7244,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z334,Z3759,Z334,Z334⟩,⟨Z1313,(R (R Z5159 u14 14) u78 78),Z1313,Z1313⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6562 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7485 u64 64),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z505,Z4100,Z505,Z505⟩,⟨Z1467,(R (R Z5476 u22 22) u112 112),Z1467,Z1467⟩,⟨(R u45 Z2298 45),(R (R Z6819 u88 88) u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3073 u64 64),(R (R Z7677 u64 64) u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z4803 u22 22) u32 32),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1743,(R Z5989 u92 92),Z1743,Z1743⟩,⟨(R u49 Z2523 49),Z6990,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3238,(R Z7790 u64 64),Z3238,Z3238⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34511 ok34511)
