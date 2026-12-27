import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s23808 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 123155503644696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228210727) (lf 1098966279941685268) (lf 4228210727) (lf 4228210727)) (lf 8855446076609906966672) (lf 14020088513050675347548)) (node (node (lf 42334217707533) (lf 123157516910646) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407855654) (lf 6789203550022498926628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1843297) (lf 3359031)) (node (node (lf 99516071190675) (lf 9298086841542593069086) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823350956087) (lf 13960200254) (lf 69823350956087) (lf 69823350956087)) (lf 7449976939) (lf 3195253)) (node (node (lf 417827) (lf 127552476479496) (lf 417827) (lf 417827)) (lf 5302214667) (lf 16175194349) (lf 16913031292))) (node (node (node (lf 1089541) (lf 9297969744653746339864) (lf 1089541) (lf 1089541)) (node (lf 1581201) (lf 1044949472692207636) (lf 1581201) (lf 1581201)) (lf 581655) (lf 17114808558)) (node (node (lf 2080514063) (lf 116561655005256) (lf 2080514063) (lf 2080514063)) (node (lf 35737953542169) (lf 134151425392676) (lf 35737953542169) (lf 35737953542169)) (lf 1990887) (lf 3342661)) (node (node (lf 31337759301641) (lf 9150503893848021368884) (lf 31337759301641) (lf 31337759301641)) (node (lf 140200686117023) (lf 129757942218856) (lf 140200686117023) (lf 140200686117023)) (lf 62129722466349) (lf 3383707)) (node (node (lf 1368103) (lf 6272631652368769122316) (lf 1368103) (lf 1368103)) (lf 130305886871693) (lf 66528305913909) (lf 1008916280780783688))) (node (node (node (lf 13221666949) (lf 123155906297886) (lf 13221666949) (lf 13221666949)) (node (lf 3825639475) (lf 828755800662409258) (lf 3825639475) (lf 3825639475)) (lf 1007709) (lf 3244301)) (node (node (lf 927828394321764490) (lf 136353267253326) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 106115288703129) (lf 1062963872678117418) (lf 106115288703129) (lf 106115288703129)) (lf 7852564549) (lf 3375445)) (node (node (lf 1302559) (lf 8265096213702441074752) (lf 1302559) (lf 1302559)) (lf 1613893) (lf 139104127393965) (lf 1008913529116033048)) (node (node (lf 1908921) (lf 936856484028383244) (lf 1908921) (lf 1908921)) (lf 12322848423038629232654) (lf 9298276040563618513076) (lf 105562780467216))) (node (node (node (lf 10268844169) (lf 139649520484396) (lf 10268844169) (lf 10268844169)) (node (lf 134702591025331) (lf 1062957274937262148) (lf 134702591025331) (lf 134702591025331)) (lf 6510321749) (lf 3408159)) (node (node (lf 114909770817677) (lf 139654620758136) (lf 114909770817677) (lf 114909770817677)) (node (lf 532525) (lf 104465953177656) (lf 532525) (lf 532525)) (lf 16040911015) (lf 3490145)) (node (node (lf 123705863954585) (lf 9002650693891923230728) (lf 123705863954585) (lf 123705863954585)) (lf 57729259987013) (lf 140203773485263) (lf 13423370312)) (node (node (lf 7315234859) (lf 93468018163726) (lf 7315234859) (lf 7315234859)) (lf 114912858284177) (lf 1693419988130267192) (lf 9297969740255699828752)))) (node (node (node (node (lf 1335429) (lf 139648178307096) (lf 1335429) (lf 1335429)) (node (lf 7449436175) (lf 9002749779680795328532) (lf 7449436175) (lf 7449436175)) (lf 1744981) (lf 139105000128748)) (node (node (lf 112711552835723) (lf 139650191573046) (lf 112711552835723) (lf 112711552835723)) (node (lf 855785096552530086) (lf 7010591500505180471332) (lf 855785096552530086) (lf 855785096552530086)) (lf 23623114846) (lf 3277113)) (node (node (lf 810731505810817156) (lf 9297969755648862617644) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516151) (lf 1062963874422947908) (lf 516151) (lf 516151)) (lf 15906726091) (lf 3408249)) (node (node (lf 1466531) (lf 936826797213990924) (lf 1466531) (lf 1466531)) (lf 15772278987) (lf 16175177937) (lf 918841536971112478))) (node (node (node (lf 4630585349) (lf 7527136356769936703512) (lf 4630585349) (lf 4630585349)) (node (lf 131954281644176) (lf 129752305074196) (lf 131954281644176) (lf 131954281644176)) (lf 1745097) (lf 3162371)) (node (node (lf 2080497671) (lf 138551887888456) (lf 2080497671) (lf 2080497671)) (node (lf 11511056563710617616408) (lf 13960003622) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 1925283) (lf 3457353)) (node (node (lf 10330428896601853558792) (lf 9298086853637220974644) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1144019871287656606) (lf 134156257230956) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 132507057873101) (lf 3506559)) (node (node (lf 1035927981061849222) (lf 8707601870102859120652) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 130306155323533) (lf 139104933028083) (lf 1144026468625399884))) (node (node (node (lf 9597689991) (lf 139648580960286) (lf 9597689991) (lf 9597689991)) (node (lf 3557187605) (lf 1062942981286101034) (lf 3557187605) (lf 3557187605)) (lf 1007691) (lf 3440913)) (node (node (lf 149534722342924) (lf 131955623329876) (lf 149534722342924) (lf 149534722342924)) (node (lf 12953526425) (lf 127554758180906) (lf 12953526425) (lf 12953526425)) (lf 15638241477) (lf 3359063)) (node (node (lf 10551960982613777367054) (lf 9298276015816687157320) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 97926681115943859833552900) (lf 9298240007368015970476) (lf 11544059948)) (node (node (lf 368683) (lf 1071971069919608844) (lf 368683) (lf 368683)) (lf 131405666967695) (lf 9298276040562678857908) (lf 116557896908816))) (node (node (node (lf 2885787659) (lf 112162266251316) (lf 2885787659) (lf 2885787659)) (node (lf 134702591025317) (lf 130855843659886) (lf 134702591025317) (lf 134702591025317)) (lf 8389369941) (lf 3522847)) (node (node (lf 7674566190327676371080) (lf 7527046288075924013086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1024045) (lf 1044949475108126776) (lf 1024045) (lf 1024045)) (lf 66528037642341) (lf 3211625)) (node (node (lf 106113677861009) (lf 765699906710355976) (lf 106113677861009) (lf 106113677861009)) (lf 1477237857281687620) (lf 1080995317913796814) (lf 14227767331)) (node (node (lf 59926403915789) (lf 936856484162600974) (lf 59926403915789) (lf 59926403915789)) (lf 123709085556937) (lf 8523849851) (lf 9150539902853831098384)))) (node (node (node (node (lf 1335431) (lf 7527046284777389129752) (lf 1335431) (lf 1335431)) (node (lf 1360147564766511118) (lf 6789203541226405904404) (lf 1360147564766511118) (lf 1360147564766511118)) (lf 12544308438262509879316) (lf 139104597410012)) (node (node (lf 774698310208405636) (lf 116561118134336) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 104465887019174) (lf 101166076067876) (lf 104465887019174) (lf 104465887019174)) (lf 942183) (lf 3440961)) (node (node (lf 954862087250813060) (lf 9372062976718496792620) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1040447) (lf 130855037943876) (lf 1040447) (lf 1040447)) (lf 16040943787) (lf 3506553)) (node (node (lf 10773348927598900822020) (lf 747685508469276684) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 59928551661581) (lf 16846332147) (lf 1080971125033140276))) (node (node (node (lf 4630814725) (lf 9298113859841822457880) (lf 4630814725) (lf 4630814725)) (node (lf 100617462112403) (lf 882795697656070180) (lf 100617462112403) (lf 100617462112403)) (lf 2040033) (lf 3318163)) (node (node (lf 87420906365063) (lf 123158993305676) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107974297) (lf 936849888971784234) (lf 101717107974297) (lf 101717107974297)) (lf 8929278100447367282850) (lf 3391821)) (node (node (lf 10805780629) (lf 9372062981116543303732) (lf 10805780629) (lf 10805780629)) (lf 4362592313) (lf 139104396091621) (lf 878300893047848976)) (node (node (lf 1368201) (lf 936842190377009164) (lf 1368201) (lf 1368201)) (lf 8707854109071898132676) (lf 139104933028069) (lf 1080987068958376032))) (node (node (node (lf 40133852274697) (lf 109962706092076) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825639461) (lf 1062947379332612146) (lf 3825639461) (lf 3825639461)) (lf 1810635) (lf 3293461)) (node (node (lf 88520417992845) (lf 131956428636256) (lf 88520417992845) (lf 88520417992845)) (node (lf 516147) (lf 134151828045866) (lf 516147) (lf 516147)) (lf 15906676901) (lf 3539287)) (node (node (lf 105014032031887) (lf 15570108499) (lf 105014032031887) (lf 105014032031887)) (lf 8412670172896167502018) (lf 8523751535) (lf 13087703092)) (node (node (lf 1053936882281627786) (lf 130851279847436) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 130855844044942) (lf 2039929) (lf 138548129792016))) (node (node (node (lf 13624254603) (lf 131953475846196) (lf 13624254603) (lf 13624254603)) (node (lf 1098979476296319140) (lf 15839002732) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 16980386013) (lf 3326245)) (node (node (lf 12013756563) (lf 9371720695450234617886) (lf 12013756563) (lf 12013756563)) (node (lf 8389042221) (lf 127555697705016) (lf 8389042221) (lf 8389042221)) (lf 13282196222757368004680) (lf 3244397)) (node (node (lf 864779649745617040) (lf 10738532360) (lf 864779649745617040) (lf 864779649745617040)) (lf 14027399365) (lf 1974385) (lf 15033983072)) (node (node (lf 15906218155) (lf 127552879132686) (lf 15906218155) (lf 15906218155)) (lf 123709085556881) (lf 16980599027) (lf 94568200896536)))) (node (node (node (node (lf 1597579) (lf 6715425574329711493144) (lf 1597579) (lf 1597579)) (node (lf 1974445) (lf 9002839851673342902292) (lf 1974445) (lf 1974445)) (lf 1098999269653250196) (lf 14093884496544365527102)) (node (node (lf 918828891447050372) (lf 138551351017536) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 66524279136309) (lf 13959987236) (lf 66524279136309) (lf 66524279136309)) (lf 1990885) (lf 3547567)) (node (node (lf 2080563207) (lf 7822284277342989189172) (lf 2080563207) (lf 2080563207)) (node (lf 69823216672799) (lf 15570960488) (lf 69823216672799) (lf 69823216672799)) (lf 62129722712141) (lf 3375485)) (node (node (lf 12148056197) (lf 114359947853836) (lf 12148056197) (lf 12148056197)) (lf 12249124504285601153036) (lf 2007157) (lf 1008913531800387648))) (node (node (node (lf 10000375941) (lf 105563719991326) (lf 10000375941) (lf 10000375941)) (node (lf 8929043885775664726162) (lf 765703206855852070) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 2039961) (lf 3178761)) (node (node (lf 113810124955783) (lf 139651667968076) (lf 113810124955783) (lf 113810124955783)) (node (lf 136902151184567) (lf 104465013653546) (lf 136902151184567) (lf 136902151184567)) (lf 7047258149) (lf 3440975)) (node (node (lf 253979) (lf 7822284278442500816950) (lf 253979) (lf 253979)) (lf 106115624272032) (lf 132507057627309) (lf 1135014318145765392)) (node (node (lf 1908901) (lf 8707691942095406694412) (lf 1908901) (lf 1908901)) (lf 8707854107422429315212) (lf 139104664461525) (lf 86871082516496))) (node (node (node (lf 9731907719) (lf 123156845821996) (lf 9731907719) (lf 9731907719)) (node (lf 3557072917) (lf 12349341752) (lf 3557072917) (lf 3557072917)) (lf 1663131) (lf 3473689)) (node (node (lf 14026940559) (lf 136355548954736) (lf 14026940559) (lf 14026940559)) (node (lf 1007667) (lf 104465550524466) (lf 1007667) (lf 1007667)) (lf 9003074085041038983332) (lf 3375457)) (node (node (lf 104464343359630) (lf 76974940848136) (lf 104464343359630) (lf 104464343359630)) (lf 8412670172895966150788) (lf 132507192090831) (lf 12886237248)) (node (node (lf 3020251173) (lf 738678309348737038) (lf 3020251173) (lf 3020251173)) (lf 132505178595533) (lf 1693419988264583272) (lf 6715389541134645952528))) (node (node (node (lf 13624500363) (lf 105565330604086) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 7010528450110397169700) (lf 1499191) (lf 1499191)) (lf 794719) (lf 3326247)) (node (node (lf 46730922074117) (lf 7084369466302363254814) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362592287) (lf 936856487383826494) (lf 4362592287) (lf 4362592287)) (lf 16712016101) (lf 3441009)) (node (node (lf 1008911880453030032) (lf 104462731952136) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 14027399305) (lf 202317723713640) (lf 16644333688)) (node (node (lf 15906218149) (lf 765699907515662356) (lf 15906218149) (lf 15906218149)) (lf 132505178546321) (lf 1144052860663513322) (lf 109961363914776))))) (node (node (node (node (node (lf 1106053) (lf 131951596797976) (lf 1106053) (lf 1106053)) (node (lf 2886000655) (lf 10738630676) (lf 2886000655) (lf 2886000655)) (lf 8855446076609906933904) (lf 139105067245805)) (node (node (lf 9887797121270128132100) (lf 131953610063926) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93696104730989123407855638) (lf 8781451909986754379812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 193520556818524) (lf 3424567)) (node (node (lf 117108257235091) (lf 8855392005370522796062) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362592287) (lf 129755123646526) (lf 4362592287) (lf 4362592287)) (lf 7315742763) (lf 3309941)) (node (node (lf 1351843) (lf 129751499767816) (lf 1351843) (lf 1351843)) (lf 13893214411) (lf 132507192074449) (lf 17046986878))) (node (node (node (lf 872488965) (lf 9371756720948718764056) (lf 872488965) (lf 872488965)) (node (lf 1974465) (lf 1098992668220751892) (lf 1974465) (lf 1974465)) (lf 974871) (lf 17114808510)) (node (node (lf 43432789811215) (lf 123158724870216) (lf 43432789811215) (lf 43432789811215)) (node (lf 66524816023605) (lf 93469628776486) (lf 66524816023605) (lf 66524816023605)) (lf 1892547) (lf 3375433)) (node (node (lf 31337759285257) (lf 9298077846437966217268) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200551833759) (lf 130857453863016) (lf 140200551833759) (lf 140200551833759)) (lf 68726792233005) (lf 3408255)) (node (node (lf 10847144912192639614982) (lf 6789140486433576091660) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 121510062301381) (lf 68727329169461) (lf 1080973874818842696))) (node (node (node (lf 13221798021) (lf 131951999451166) (lf 13221798021) (lf 13221798021)) (node (lf 31339638579237) (lf 882798996190953514) (lf 31339638579237) (lf 31339638579237)) (lf 761883) (lf 3293453)) (node (node (lf 927828394321764486) (lf 138552290541646) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 136902151184565) (lf 1071971071932874794) (lf 136902151184565) (lf 136902151184565)) (lf 6778560549) (lf 3391829)) (node (node (lf 10551960965571011592206) (lf 9371954901322555981888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 46734412161093) (lf 9298240007368016167116) (lf 1080971123154092056)) (node (node (lf 1908873) (lf 107761535320076) (lf 1908873) (lf 1908873)) (lf 12322920488879339945998) (lf 9298276040563618382004) (lf 109960827043856))) (node (node (node (lf 13490135177) (lf 100067638165556) (lf 13490135177) (lf 13490135177)) (node (lf 99517816152213) (lf 13154648132) (lf 99517816152213) (lf 99517816152213)) (lf 6510321741) (lf 3440927)) (node (node (lf 14026940557) (lf 139654889193596) (lf 14026940557) (lf 14026940557)) (node (lf 1024065) (lf 936856486981173304) (lf 1024065) (lf 1024065)) (lf 130857454854310) (lf 3514795)) (node (node (lf 106113677910161) (lf 720657313366704136) (lf 106113677910161) (lf 106113677910161)) (lf 40136939708425) (lf 140203773452495) (lf 13691543628)) (node (node (lf 59926403964941) (lf 8707691943194918322190) (lf 59926403964941) (lf 59926403964941)) (lf 132506252353743) (lf 16712114409) (lf 9371756716550672252944)))) (node (node (node (node (lf 1597573) (lf 6346391613663047041048) (lf 1597573) (lf 1597573)) (node (lf 4228177935) (lf 90169885884436) (lf 4228177935) (lf 4228177935)) (lf 64327135043605) (lf 139105000128732)) (node (node (lf 95117487743109) (lf 109964048269376) (lf 95117487743109) (lf 95117487743109)) (node (lf 104465954169010) (lf 8707691955289546227748) (lf 104465954169010) (lf 104465954169010)) (lf 123709890896033) (lf 3391803)) (node (node (lf 954846693886673028) (lf 9150404810258172526636) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228309023) (lf 13960249412) (lf 4228309023) (lf 4228309023)) (lf 15906726059) (lf 3424633)) (node (node (lf 1351717) (lf 720657313635139596) (lf 1351717) (lf 1351717)) (lf 13893197963) (lf 16175145169) (lf 1008913529518686238))) (node (node (node (lf 2483134469) (lf 7600923333064909127704) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 130851816718356) (lf 1466419) (lf 1466419)) (lf 2040021) (lf 3195139)) (node (node (lf 5301854223) (lf 139651399532616) (lf 5301854223) (lf 5301854223)) (node (lf 11511308769138242404404) (lf 129753513033766) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 1990851) (lf 3490121)) (node (node (lf 1261038683667218440) (lf 9371873829932193398836) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 139650863194270) (lf 134156391448686) (lf 139650863194270) (lf 139650863194270)) (lf 139104127639757) (lf 3539327)) (node (node (lf 1368229) (lf 90169349013516) (lf 1368229) (lf 1368229)) (lf 121509793800333) (lf 136905641320629) (lf 1080980469741125716))) (node (node (node (lf 11208351879) (lf 98967589650476) (lf 11208351879) (lf 11208351879)) (node (lf 7852171315) (lf 1098971778305130538) (lf 7852171315) (lf 7852171315)) (lf 614427) (lf 3457297)) (node (node (lf 149534722342920) (lf 136353669906516) (lf 149534722342920) (lf 149534722342920)) (node (lf 16711688377) (lf 9003074050948594499626) (lf 16711688377) (lf 16711688377)) (lf 15638241445) (lf 3424599)) (node (node (lf 86441664369572064459407374) (lf 8855392031758801862734) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 117111747322053) (lf 9298240007367613317292) (lf 11543273516)) (node (node (lf 352267) (lf 13959790604) (lf 352267) (lf 352267)) (lf 130855844045002) (lf 8523817079) (lf 123154966773776))) (node (node (node (lf 9597722763) (lf 113261777895476) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 1704096) (lf 134702591025301) (lf 134702591025301)) (lf 8389369933) (lf 3178789)) (node (node (lf 3422724115) (lf 7600833264370896437278) (lf 3422724115) (lf 3422724115)) (node (lf 4362510381) (lf 1071971072872398904) (lf 4362510381) (lf 4362510381)) (lf 62129454227529) (lf 3309929)) (node (node (lf 123705863905425) (lf 1044923083607834632) (lf 123705863905425) (lf 123705863905425)) (lf 1477220814650114056) (lf 1144046262788374734) (lf 14228414548)) (node (node (lf 7315234829) (lf 1044949472289554446) (lf 7315234829) (lf 7315234829)) (lf 132505178579145) (lf 1024123) (lf 9298113855443775946768)))) (node (node (node (node (lf 1597575) (lf 7600833261072361553944) (lf 1597575) (lf 1597575)) (node (lf 1360147564766478350) (lf 7010564470111323176980) (lf 1360147564766478350) (lf 1360147564766478350)) (lf 12544308434414017740820) (lf 2089087)) (node (node (lf 918813498284261508) (lf 123158187999296) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1515577) (lf 104464611000356) (lf 1515577) (lf 1515577)) (lf 106994141370981130044981282) (lf 3473729)) (node (node (lf 2080579607) (lf 9371765743541136310324) (lf 2080579607) (lf 2080579607)) (node (lf 8523341855) (lf 1062977069367787624) (lf 8523341855) (lf 8523341855)) (lf 16846250155) (lf 3539321)) (node (node (lf 88255274414894044026257412) (lf 765699906978791436) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12249124504285601153092) (lf 16443662515) (lf 878307492667850806))) (node (node (node (lf 9463472261) (lf 9298275989428408090648) (lf 9463472261) (lf 9463472261)) (node (lf 133602945179827) (lf 114360216453156) (lf 133602945179827) (lf 133602945179827)) (lf 1843353) (lf 3350935)) (node (node (lf 113809185431687) (lf 131955086458956) (lf 113809185431687) (lf 113809185431687)) (node (lf 136901614297269) (lf 8707691958588081111082) (lf 136901614297269) (lf 136901614297269)) (lf 7315726437) (lf 3457357)) (node (node (lf 10805780617) (lf 9372080995515052818484) (lf 10805780617) (lf 10805780617)) (lf 175926223028280) (lf 132507057823949) (lf 900827137522073616)) (node (node (lf 1908903) (lf 8707628891700623392780) (lf 1908903) (lf 1908903)) (lf 8117504253868195217548) (lf 139104933028053) (lf 83572547584016))) (node (node (node (lf 9739988966106397196292) (lf 112161729380396) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3825639445) (lf 11946688562) (lf 3825639445) (lf 3825639445)) (lf 2056413) (lf 3375385)) (node (node (lf 9731956877) (lf 136354475212896) (lf 9731956877) (lf 9731956877)) (node (lf 516139) (lf 8781478939281100046386) (lf 516139) (lf 516139)) (lf 16443547845) (lf 3359067)) (node (node (lf 87971601793166) (lf 15570108511) (lf 87971601793166) (lf 87971601793166)) (lf 7822338331541218279556) (lf 7584211023) (lf 12215148598)) (node (node (lf 1053936882281627786) (lf 134149814779916) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 130855776895118) (lf 66528440393833) (lf 139647641436176))) (node (node (node (lf 10403045515) (lf 136351522422836) (lf 10403045515) (lf 10403045515)) (node (lf 1098979476296319124) (lf 15973220462) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 14832804045) (lf 3162407)) (node (node (lf 97866870849683) (lf 6715425577628246376478) (lf 97866870849683) (lf 97866870849683)) (node (lf 1564735) (lf 129754720993336) (lf 1564735) (lf 1564735)) (lf 136905372803303) (lf 3342701)) (node (node (lf 1008894837821472912) (lf 90169080578056) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 128107132035269) (lf 62129856946281) (lf 16107462768)) (node (node (lf 95119232770189) (lf 129751902421006) (lf 95119232770189) (lf 95119232770189)) (lf 132505178579089) (lf 16980599019) (lf 98966247473176)))) (node (node (node (node (lf 1335443) (lf 7822230218754297856024) (lf 1335443) (lf 1335443)) (node (lf 12953428113) (lf 101165002326036) (lf 12953428113) (lf 12953428113)) (lf 974931) (lf 14093884494345342271550)) (node (node (lf 918828891648401540) (lf 139650862661696) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737953558553) (lf 127554355527716) (lf 35737953558553) (lf 35737953558553)) (lf 1876163) (lf 3178821)) (node (node (lf 3691241495) (lf 9150485879449511854132) (lf 3691241495) (lf 3691241495)) (node (lf 8523341855) (lf 15839395948) (lf 8523341855) (lf 8523341855)) (lf 68727060930661) (lf 3391869)) (node (node (lf 15369412773) (lf 1044923083876270092) (lf 15369412773) (lf 15369412773)) (lf 12249124504285601103884) (lf 66528306159701) (lf 1135014321366990912))) (node (node (node (lf 11074117765) (lf 109961766567966) (lf 11074117765) (lf 11074117765)) (node (lf 1089970077883973778) (lf 1062940782262845478) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1117015867118911640) (lf 3211529)) (node (node (lf 711647915559436422) (lf 116562057658446) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12416639129) (lf 936856486041649194) (lf 12416639129) (lf 12416639129)) (lf 7852630117) (lf 3457359)) (node (node (lf 10671579283) (lf 7600959383852160712768) (lf 10671579283) (lf 10671579283)) (lf 565315) (lf 139104127590605) (lf 10939990040)) (node (node (lf 12416491657) (lf 101164465455116) (lf 12416491657) (lf 12416491657)) (lf 8707854109071898083468) (lf 139104664461493) (lf 94567664025616))) (node (node (node (lf 10268778631) (lf 131952938975276) (lf 10268778631) (lf 10268778631)) (node (lf 7852171301) (lf 114361961283646) (lf 7852171301) (lf 7852171301)) (lf 2056347) (lf 3490073)) (node (node (lf 88520417976457) (lf 138554572243056) (lf 88520417976457) (lf 88520417976457)) (node (lf 4228276267) (lf 13960101938) (lf 4228276267) (lf 4228276267)) (lf 7047274535) (lf 3408225)) (node (node (lf 104464276209806) (lf 5460875831733246869512) (lf 104464276209806) (lf 104464276209806)) (lf 5302198343) (lf 140203907735783) (lf 12885450816)) (node (node (lf 24741897609229) (lf 882793497424855054) (lf 24741897609229) (lf 24741897609229)) (lf 114912858316945) (lf 1693419988264583224) (lf 9150359758868735950864))) (node (node (node (lf 7453250302387237781643) (lf 109963377180726) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 936842191987621924) (lf 31339772796967) (lf 31339772796967)) (lf 778319) (lf 3359023)) (node (node (lf 46732801155093) (lf 8264961087021922041886) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523358271) (lf 107764890763326) (lf 8523358271) (lf 8523358271)) (lf 16712081641) (lf 3457393)) (node (node (lf 303139) (lf 107761266884616) (lf 303139) (lf 303139)) (lf 1044949476249731208) (lf 202317723697256) (lf 16643981379)) (node (node (lf 15906218125) (lf 1044923084413141012) (lf 15906218125) (lf 15906218125)) (lf 132506252353681) (lf 2072701) (lf 112160387203096))))) (node (node (node (node (node (lf 1138821) (lf 136349643374616) (lf 1138821) (lf 1138821)) (node (lf 7449436199) (lf 6567779561946705330196) (lf 7449436199) (lf 7449436199)) (lf 8855446076609772716176) (lf 139104664527069)) (node (node (lf 95117487743115) (lf 136351656640566) (lf 95117487743115) (lf 95117487743115)) (node (lf 93696104730989123407757334) (lf 9002812838871671652388) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 193520556818524) (lf 3506487)) (node (node (lf 99516071190661) (lf 9372080983420424912926) (lf 99516071190661) (lf 99516071190661)) (node (lf 8523358271) (lf 130854635290686) (lf 8523358271) (lf 8523358271)) (lf 16040960235) (lf 3252619)) (node (node (lf 1368227) (lf 130851011411976) (lf 1368227) (lf 1368227)) (lf 15772262603) (lf 16175194321) (lf 17047249022))) (node (node (node (lf 1409359877) (lf 9297978751853001097240) (lf 1409359877) (lf 1409359877)) (node (lf 1974417) (lf 13959856148) (lf 1974417) (lf 1974417)) (lf 12618104422855913029654) (lf 17114710206)) (node (node (lf 5301739535) (lf 131954818023496) (lf 5301739535) (lf 5301739535)) (node (lf 66524279119897) (lf 936849888703348774) (lf 66524279119897) (lf 66524279119897)) (lf 1990891) (lf 3408201)) (node (node (lf 1261021641035644936) (lf 8855364995867386429492) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105565935550622) (lf 134155988795496) (lf 105565935550622) (lf 105565935550622)) (lf 110016824868412175078228012) (lf 3441023)) (node (node (lf 12282290311) (lf 7010501415318493364236) (lf 12282290311) (lf 12282290311)) (lf 130306155323589) (lf 112434676557187077582389300) (lf 1144024269602144328))) (node (node (node (lf 1105927) (lf 136350046027806) (lf 1105927) (lf 1105927)) (node (lf 31339638579221) (lf 114360619106346) (lf 31339638579221) (lf 31339638579221)) (lf 680011) (lf 3326221)) (node (node (lf 1187857) (lf 139651802185806) (lf 1187857) (lf 1187857)) (node (lf 12416622745) (lf 13960036394) (lf 12416622745) (lf 12416622745)) (lf 15906709733) (lf 3473749)) (node (node (lf 10551960982613777399830) (lf 9372062987713613070400) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 97926681079912863791333380) (lf 9298240007368016167084) (lf 13087522846)) (node (node (lf 1044936279761125512) (lf 1044949472155336716) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 12322920488879339913230) (lf 9150688575524852891828) (lf 112159850332176))) (node (node (node (lf 7379382255801213173892) (lf 105565196386356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134702322573477) (lf 127557308776552) (lf 134702322573477) (lf 134702322573477)) (lf 8389402717) (lf 3473695)) (node (node (lf 14026940553) (lf 6715389548831227346974) (lf 14026940553) (lf 14026940553)) (node (lf 434221) (lf 8560172056890246201400) (lf 434221) (lf 434221)) (lf 1908841) (lf 3539297)) (node (node (lf 123705863954577) (lf 81372987424776) (lf 123705863954577) (lf 123705863954577)) (lf 57729259986953) (lf 9372026984762366017742) (lf 13691805772)) (node (node (lf 3020201997) (lf 9002866869972572291086) (lf 3020201997) (lf 3020201997)) (lf 123709085573265) (lf 136905574121656) (lf 9150512881256066826256)))) (node (node (node (node (lf 1138823) (lf 7600770210677578252312) (lf 1138823) (lf 1138823)) (node (lf 7449600039) (lf 91269397528596) (lf 7449600039) (lf 7449600039)) (lf 12544308438262509879364) (lf 139105000063196)) (node (node (lf 112711552868493) (lf 112163071557696) (lf 112711552868493) (lf 112711552868493)) (node (lf 101167352135846) (lf 8781478931584518651940) (lf 101167352135846) (lf 101167352135846)) (lf 15101206689) (lf 3350935)) (node (node (lf 954862087250813074) (lf 9371765739143089799212) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8523341879) (lf 127556503011396) (lf 8523341879) (lf 8523341879)) (lf 16846282987) (lf 3449251)) (node (node (lf 10773132750418740527108) (lf 81373255860236) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 8634004080183119200394) (lf 1085498367919587536) (lf 918841537910636588))) (node (node (node (lf 4630618117) (lf 9371810764144247308312) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 134150351650836) (lf 3691421747) (lf 3691421747)) (lf 1745049) (lf 3260675)) (node (node (lf 87420906365067) (lf 113263388508236) (lf 87420906365067) (lf 87420906365067)) (node (lf 106115288719541) (lf 97867943788586) (lf 106115288719541) (lf 106115288719541)) (lf 1990819) (lf 3539273)) (node (node (lf 1261038683667202056) (lf 9372026952319524274228) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 139650796011678) (lf 139104127639725) (lf 10939924496)) (node (node (lf 15637733541) (lf 91268860657676) (lf 15637733541) (lf 15637733541)) (lf 130305886822541) (lf 139104664576213) (lf 1080980471888609364))) (node (node (node (lf 91268995678343) (lf 100067101294636) (lf 91268995678343) (lf 91268995678343)) (node (lf 29140480991253) (lf 11409817642) (lf 29140480991253) (lf 29140480991253)) (lf 1007643) (lf 3522833)) (node (node (lf 149534722326536) (lf 138552693194836) (lf 149534722326536) (lf 149534722326536)) (node (lf 16711622809) (lf 129753781469226) (lf 16711622809) (lf 16711622809)) (lf 16443613413) (lf 3473751)) (node (node (lf 105014166282395) (lf 9372081009808703979598) (lf 105014166282395) (lf 105014166282395)) (lf 117111747289221) (lf 1957999) (lf 13087637548)) (node (node (lf 94569476931722) (lf 127552744914956) (lf 94569476931722) (lf 94569476931722)) (lf 114363102478478) (lf 8121147447) (lf 131951059927056))) (node (node (node (lf 10403029131) (lf 116560312827956) (lf 10403029131) (lf 10403029131)) (node (lf 134702322458773) (lf 1062977066146562152) (lf 134702322458773) (lf 134702322458773)) (lf 15101305045) (lf 3227941)) (node (node (lf 10403094675) (lf 8855211861385427648542) (lf 10403094675) (lf 10403094675)) (node (lf 8389140533) (lf 13960151096) (lf 8389140533) (lf 8389140533)) (lf 66528037642313) (lf 3342697)) (node (node (lf 123708011454617) (lf 1062937482117349384) (lf 123708011454617) (lf 123708011454617)) (lf 1477237857281687560) (lf 1144046262788341966) (lf 14228676692)) (node (node (lf 11611234469) (lf 1071971070053826574) (lf 11611234469) (lf 11611234469)) (lf 114912724066449) (lf 1040507) (lf 9298275985030361579536)))) (node (node (node (node (lf 1204363) (lf 8855211858086892765208) (lf 1204363) (lf 1204363)) (node (lf 1581229) (lf 9002812830075578630164) (lf 1581229) (lf 1581229)) (lf 16443416773) (lf 14093884496544902529118)) (node (node (lf 7527046280383705464964) (lf 131954281152576) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737953558581) (lf 107763145932836) (lf 35737953558581) (lf 35737953558581)) (lf 1892581) (lf 3506497)) (node (node (lf 3691192343) (lf 7379562419573154644020) (lf 3691192343) (lf 3691192343)) (node (lf 4228309023) (lf 1071984268622545000) (lf 4228309023) (lf 4228309023)) (lf 15772246187) (lf 3187075)) (node (node (lf 12148121765) (lf 828750301762093068) (lf 12148121765) (lf 12148121765)) (lf 12249052438445024641036) (lf 16846315699) (lf 1008913531129298998))) (node (node (node (lf 11074084997) (lf 94568603549726) (lf 11074084997) (lf 11074084997)) (node (lf 819754100241744018) (lf 1062939682751217700) (lf 819754100241744018) (lf 819754100241744018)) (lf 2040009) (lf 3514795)) (node (node (lf 113810124972175) (lf 136353133035596) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953526455) (lf 101166478721066) (lf 12953526455) (lf 12953526455)) (lf 7852597349) (lf 3359055)) (node (node (lf 828750302635262088) (lf 7379562420672666271798) (lf 828750302635262088) (lf 828750302635262088)) (lf 12953575585) (lf 139104396091597) (lf 918841536031588368)) (node (node (lf 1515685) (lf 93467883945996) (lf 1515685) (lf 1515685)) (lf 8707800064226900869260) (lf 139104933028021) (lf 6346364587667236257808))) (node (node (node (lf 9740205138888510980100) (lf 113261241024556) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7852204085) (lf 855785095008075832) (lf 7852204085) (lf 7852204085)) (lf 1810587) (lf 3408153)) (node (node (lf 10805715087) (lf 138553498501216) (lf 10805715087) (lf 10805715087)) (node (lf 417835) (lf 9002839868166017318962) (lf 417835) (lf 417835)) (lf 16443547813) (lf 3391835)) (node (node (lf 104464343359642) (lf 720652915320127496) (lf 104464343359642) (lf 104464343359642)) (lf 8412634141899923931268) (lf 8523735119) (lf 13087719478)) (node (node (lf 128654337392778) (lf 8707529813608332689422) (lf 128654337392778) (lf 128654337392778)) (lf 114912858317001) (lf 66528440295481) (lf 9150296708473952649232))) (node (node (node (lf 11476787339) (lf 138550545711156) (lf 11476787339) (lf 11476787339)) (node (lf 1098977826827436180) (lf 16375873652) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 16980353237) (lf 3211559)) (node (node (lf 1220629) (lf 9150395795362336374814) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 130854232637496) (lf 4362592311) (lf 4362592311)) (lf 16712016103) (lf 3285391)) (node (node (lf 1008911880453079192) (lf 936842190108573704) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 114912455598217) (lf 1657386792662171752) (lf 16107724912)) (node (node (lf 130303739125901) (lf 130851414065166) (lf 130303739125901) (lf 130303739125901)) (lf 132506252353737) (lf 17114816755) (lf 100065759117336)))) (node (node (node (node (lf 1597587) (lf 8264952076524132401176) (lf 1597587) (lf 1597587)) (node (lf 16174817453) (lf 104463537258516) (lf 16174817453) (lf 16174817453)) (lf 778263) (lf 115457101795695841518534718)) (node (node (lf 1171471) (lf 112163608428616) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 129753378816036) (lf 66524816023607) (lf 66524816023607)) (lf 1876131) (lf 3195205)) (node (node (lf 1253401) (lf 9298059832039456702516) (lf 1253401) (lf 1253401)) (node (lf 106115691372703) (lf 15973613678) (lf 106115691372703) (lf 106115691372703)) (lf 68727060930637) (lf 3416479)) (node (node (lf 125906229502117) (lf 1062937482385784844) (lf 125906229502117) (lf 125906229502117)) (lf 114912724082885) (lf 68727597867093) (lf 918844288233209928))) (node (node (node (lf 13221601413) (lf 112160789856286) (lf 13221601413) (lf 13221601413)) (node (lf 1089971177395601554) (lf 11141382182) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 778333) (lf 3293449)) (node (node (lf 7600770206283894702214) (lf 123159127523406) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16711622839) (lf 107763548586026) (lf 16711622839) (lf 16711622839)) (lf 7315693637) (lf 3490127)) (node (node (lf 10671579275) (lf 7822320312737077985344) (lf 10671579275) (lf 10671579275)) (lf 1614019) (lf 139104127590573) (lf 13087473688)) (node (node (lf 15637717129) (lf 8707718963693170966540) (lf 15637717129) (lf 15637717129)) (lf 1695823) (lf 139104664330421) (lf 98965710602256))) (node (node (node (lf 9731907717) (lf 136350985551916) (lf 9731907717) (lf 9731907717)) (node (lf 7852171285) (lf 12751994942) (lf 7852171285) (lf 7852171285)) (lf 137453719077018) (lf 3522841)) (node (node (lf 9731940489) (lf 139654083887216) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532353863706) (lf 127555295051826) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 7449927719) (lf 3440993)) (node (node (lf 88521357598865) (lf 7231763262812585050120) (lf 88521357598865) (lf 88521357598865)) (lf 5302181895) (lf 132507192058063) (lf 13087801408)) (node (node (lf 59926403964965) (lf 10738581518) (lf 59926403964965) (lf 59926403964965)) (lf 123709085573321) (lf 13872496543863466164280) (lf 9371720687753653223440))) (node (node (node (lf 1155085) (lf 112162400469046) (lf 1155085) (lf 1155085)) (node (lf 34638441930791) (lf 8707628904894762926116) (lf 34638441930791) (lf 34638441930791)) (lf 1040479) (lf 3457327)) (node (node (lf 10182836929063844724740) (lf 9371765731446508404766) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362592311) (lf 1044949475510779966) (lf 4362592311) (lf 4362592311)) (lf 16712016073) (lf 3482023)) (node (node (lf 319523) (lf 1062963870396416008) (lf 319523) (lf 319523)) (lf 1663051) (lf 132507192107241) (lf 16644595832)) (node (node (lf 130303739076749) (lf 1062937482922655764) (lf 130303739076749) (lf 130303739076749)) (lf 8855446076609906966728) (lf 8389566573) (lf 113259898847256))))) (node (node (node (node (node (lf 1204357) (lf 138548666662936) (lf 1204357) (lf 1204357)) (node (lf 7449600043) (lf 6789140490831622602772) (lf 7449600043) (lf 7449600043)) (lf 696403) (lf 1139548161054703836)) (node (node (lf 112709673787531) (lf 138550679928886) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015642841255) (lf 97867541135396) (lf 105015642841255) (lf 105015642841255)) (lf 193520556818524) (lf 3522871)) (node (node (lf 117110136316053) (lf 7527082324569524437036) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823350956063) (lf 1044949475913433156) (lf 69823350956063) (lf 69823350956063)) (lf 16846266603) (lf 3375481)) (node (node (lf 1400995) (lf 134149546344456) (lf 1400995) (lf 1400995)) (lf 13758980235) (lf 16175177961) (lf 900827138461597726))) (node (node (node (lf 2483101701) (lf 9371765728147973521432) (lf 2483101701) (lf 2483101701)) (node (lf 16174817425) (lf 127553281785876) (lf 16174817425) (lf 16174817425)) (lf 1843413) (lf 140204511707326)) (node (node (lf 2080497675) (lf 136352864600136) (lf 2080497675) (lf 2080497675)) (node (lf 66524816023577) (lf 1071971071664439334) (lf 66524816023577) (lf 66524816023577)) (lf 1925315) (lf 3424585)) (node (node (lf 1261038683667218452) (lf 9150512901047276126260) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139650863194294) (lf 130857722298476) (lf 139650863194294) (lf 139650863194294)) (lf 139104396091627) (lf 3473791)) (node (node (lf 15503646887) (lf 936838891842076684) (lf 15503646887) (lf 15503646887)) (lf 114912724033677) (lf 112434676543674628493180980) (lf 1080976073842098252))) (node (node (node (lf 2617319431) (lf 138549069316126) (lf 2617319431) (lf 2617319431)) (node (lf 3557187621) (lf 1044928582776586282) (lf 3557187621) (lf 3557187621)) (lf 1007699) (lf 3375377)) (node (node (lf 9346855575561) (lf 123159530176596) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622837) (lf 8707908131370195288106) (lf 16711622837) (lf 16711622837)) (lf 16443580645) (lf 3539285)) (node (node (lf 10551960982613777399822) (lf 8855392028460266979400) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 97926681115941660810297348) (lf 8855504637150434525356) (lf 11543085091)) (node (node (lf 1400875) (lf 1062963870664851468) (lf 1400875) (lf 1400875)) (lf 100949364644899552838074382) (lf 9298262528114529304756) (lf 113259361976336))) (node (node (node (lf 1006739467) (lf 109963242962996) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573461) (lf 129756332032108) (lf 134702322573461) (lf 134702322573461)) (lf 6241820749) (lf 3490079)) (node (node (lf 14027071633) (lf 7379472335485979164702) (lf 14027071633) (lf 14027071633)) (node (lf 1024053) (lf 107764488110136) (lf 1024053) (lf 1024053)) (lf 66528037642343) (lf 3309923)) (node (node (lf 123708011454623) (lf 738678308946083848) (lf 123708011454623) (lf 123708011454623)) (lf 57729259970569) (lf 1144046262788374758) (lf 13826023502)) (node (node (lf 7315234853) (lf 104463134605326) (lf 7315234853) (lf 7315234853)) (lf 132505178595473) (lf 2056315) (lf 9298086833846011674640)))) (node (node (node (node (lf 1204359) (lf 6715389545532692463640) (lf 1204359) (lf 1204359)) (node (lf 7449403407) (lf 93468420816916) (lf 7449403407) (lf 7449403407)) (lf 12544200348022960848916) (lf 1139548161054703836)) (node (node (lf 112711552835717) (lf 113262583201856) (lf 112711552835717) (lf 112711552835717)) (node (lf 104465954168998) (lf 9002839860469435924516) (lf 104465954168998) (lf 104465954168998)) (lf 123709823778976) (lf 3375425)) (node (node (lf 954862087049461892) (lf 9372026947921477763116) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516127) (lf 129755526299716) (lf 516127) (lf 516127)) (lf 16040943819) (lf 3473785)) (node (node (lf 10773348923200854310916) (lf 738678309214519308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1679437) (lf 7852679219) (lf 1080971124496269356))) (node (node (node (lf 2483200005) (lf 8855392002071987912728) (lf 2483200005) (lf 2483200005)) (node (lf 92487031301390908245950482) (lf 765702107344224292) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1843401) (lf 3293443)) (node (node (lf 113809185431691) (lf 116561923440716) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639157) (lf 7010591503803715354666) (lf 12416639157) (lf 12416639157)) (lf 1597603) (lf 3375437)) (node (node (lf 101715631349909) (lf 9298276004821570879540) (lf 101715631349909) (lf 101715631349909)) (lf 1581121) (lf 130307900154029) (lf 13087408144)) (node (node (lf 1515687) (lf 7010528436916257636364) (lf 1515687) (lf 1515687)) (lf 130306960629901) (lf 139104664576181) (lf 1144030866671910996))) (node (node (node (lf 1122313) (lf 105564659515436) (lf 1122313) (lf 1122313)) (node (lf 64324987412501) (lf 855781796473192498) (lf 64324987412501) (lf 64324987412501)) (lf 104576584825608356753915930) (lf 3277077)) (node (node (lf 79724190736521) (lf 139652204838996) (lf 79724190736521) (lf 79724190736521)) (node (lf 9150449853405433594008) (lf 130853293113386) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 15906676933) (lf 3490135)) (node (node (lf 105014166282383) (lf 9150666041026793046100) (lf 105014166282383) (lf 105014166282383)) (lf 125907840311429) (lf 69826572574799) (lf 12080930868)) (node (node (lf 128654404575394) (lf 129751768203276) (lf 128654404575394) (lf 128654404575394)) (lf 1071971074416656526) (lf 8523800631) (lf 136349106503696))) (node (node (node (lf 11476770955) (lf 123157382692916) (lf 11476770955) (lf 11476770955)) (node (lf 828761849185206420) (lf 15570567272) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101305037) (lf 3309861)) (node (node (lf 12013707411) (lf 9150359766565317345310) (lf 12013707411) (lf 12013707411)) (node (lf 8389140525) (lf 8707908139066776682552) (lf 8389140525) (lf 8389140525)) (lf 13282160193960349040712) (lf 3195245)) (node (node (lf 123708011454609) (lf 1071944681372106760) (lf 123708011454609) (lf 123708011454609)) (lf 1477237857281671176) (lf 1144045712696983758) (lf 15033720928)) (node (node (lf 11611234445) (lf 13959806990) (lf 11611234445) (lf 11611234445)) (lf 132506252353741) (lf 17114833147) (lf 86871619387416)))) (node (node (node (node (lf 1335435) (lf 9371720692151699734552) (lf 1335435) (lf 1335435)) (node (lf 1417361) (lf 97866467393556) (lf 1417361) (lf 1417361)) (lf 134704470204565) (lf 14093884496544902398014)) (node (node (lf 918828891648401546) (lf 136352327729216) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339772813337) (lf 1062963872275464228) (lf 31339772813337) (lf 31339772813337)) (lf 1925349) (lf 3522881)) (node (node (lf 2080563219) (lf 7527136372163099492404) (lf 2080563219) (lf 2080563219)) (node (lf 8523341879) (lf 1099005866386817128) (lf 8523341879) (lf 8523341879)) (lf 1941613) (lf 3219847)) (node (node (lf 15369347237) (lf 882793497290637324) (lf 15369347237) (lf 15369347237)) (lf 12249124496039062568972) (lf 137455330025650) (lf 900827140743299136))) (node (node (node (lf 13221568645) (lf 98966650126366) (lf 13221568645) (lf 13221568645)) (node (lf 1089971177462849698) (lf 11007164452) (lf 1089971177462849698) (lf 1089971177462849698)) (lf 1646745) (lf 3547567)) (node (node (lf 113810124955787) (lf 138552156323916) (lf 113810124955787) (lf 113810124955787)) (node (lf 106115288719513) (lf 8707718980185845383210) (lf 106115288719513) (lf 106115288719513)) (lf 7047258181) (lf 3408207)) (node (node (lf 1269787) (lf 7527136373262611120182) (lf 1269787) (lf 1269787)) (lf 12953526433) (lf 139104396091565) (lf 1008913528579162128)) (node (node (lf 1351817) (lf 8560117989505461846028) (lf 1351817) (lf 1351817)) (lf 8707854109071898132620) (lf 136905641205941) (lf 9297843639466133225488))) (node (node (node (lf 9740205143286557491204) (lf 116559775957036) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339638464533) (lf 1062950677867495480) (lf 31339638464533) (lf 31339638464533)) (lf 2056395) (lf 3424537)) (node (node (lf 114909770817679) (lf 139653010145376) (lf 114909770817679) (lf 114909770817679)) (node (lf 417819) (lf 101167015591986) (lf 417819) (lf 417819)) (lf 15369543845) (lf 3318163)) (node (node (lf 855771900802187406) (lf 936825697433911304) (lf 855771900802187406) (lf 855771900802187406)) (lf 8412670170696942895236) (lf 140203907735787) (lf 12885426211)) (node (node (lf 1417261) (lf 81373390077966) (lf 1417261) (lf 1417261)) (lf 123709085573325) (lf 66528306077753) (lf 9297870661063897497616))) (node (node (node (lf 11476885643) (lf 139650057355316) (lf 11476885643) (lf 11476885643)) (node (lf 1098979476296204436) (lf 91270471270436) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 16980353229) (lf 3260711)) (node (node (lf 46730922074131) (lf 9297969747952281223198) (lf 46730922074131) (lf 46730922074131)) (node (lf 532543) (lf 134152767569976) (lf 532543) (lf 532543)) (lf 136905372803301) (lf 3375473)) (node (node (lf 1008911880453079184) (lf 93467615510536) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 15638077641) (lf 202317723713644) (lf 16643981347)) (node (node (lf 11611185293) (lf 134149948997646) (lf 11611185293) (lf 11611185293)) (lf 123709085524113) (lf 17114816747) (lf 105563317338136)))) (node (node (node (node (lf 7158066364012550996100) (lf 9150395792063801491480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174653585) (lf 107762072190996) (lf 16174653585) (lf 16174653585)) (lf 974919) (lf 140204578824383)) (node (node (lf 1140973575) (lf 113263120072776) (lf 1140973575) (lf 1140973575)) (node (lf 66524279136281) (lf 130852890460196) (lf 66524279136281) (lf 66524279136281)) (lf 1925351) (lf 3293509)) (node (node (lf 13745439023113) (lf 9371846808334429126708) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200686117047) (lf 16376266868) (lf 140200686117047) (lf 140200686117047)) (lf 68727060930605) (lf 3359103)) (node (node (lf 8412526040113556504708) (lf 10738565132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 112713566560397) (lf 68727597867061) (lf 954873085252239432))) (node (node (node (lf 11074183301) (lf 116558836432926) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 801734202898137130) (lf 1482805) (lf 1482805)) (lf 761931) (lf 3326217)) (node (node (lf 927820697673220230) (lf 131955220676686) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12953526453) (lf 1044949474168602666) (lf 12953526453) (lf 12953526453)) (lf 7315693605) (lf 3539279)) (node (node (lf 86871821664394) (lf 7822338327135587500096) (lf 86871821664394) (lf 86871821664394)) (lf 1663171) (lf 130307497500845) (lf 878307490654584856)) (node (node (lf 1515657) (lf 104463000387596) (lf 1515657) (lf 1515657)) (lf 12322920488879339946054) (lf 9298276040563618513108) (lf 100065222246416))) (node (node (node (lf 10268778629) (lf 138550008840236) (lf 10268778629) (lf 10268778629)) (node (lf 64324987297813) (lf 114362363936836) (lf 64324987297813) (lf 64324987297813)) (lf 1810525) (lf 3359007)) (node (node (lf 10805715085) (lf 138555109113976) (lf 10805715085) (lf 10805715085)) (node (lf 532533) (lf 129754318340146) (lf 532533) (lf 532533)) (lf 16040927463) (lf 3473761)) (node (node (lf 106113677910169) (lf 936826796945555464) (lf 106113677910169) (lf 106113677910169)) (lf 1646665) (lf 140203907735759) (lf 13423108168)) (node (node (lf 3020251149) (lf 90169483231246) (lf 3020251149) (lf 3020251149)) (lf 132505178595529) (lf 1693419988264484920) (lf 9150395787665754980368))) (node (node (node (lf 42332338626571) (lf 116560447045686) (lf 42332338626571) (lf 42332338626571)) (node (lf 93694038668630720082395158) (lf 93469494558756) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 778271) (lf 3162419)) (node (node (lf 10182981059645083369476) (lf 9150512888952648220702) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738356211743) (lf 1071971073275052094) (lf 35738356211743) (lf 35738356211743)) (lf 9150666052579048063176) (lf 3506545)) (node (node (lf 352291) (lf 13959757832) (lf 352291) (lf 352291)) (lf 5302231115) (lf 132507192107217) (lf 16912769148)) (node (node (lf 1062944631225090188) (lf 1071944682177413140) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 8855378520966094717072) (lf 8389501021) (lf 116558433779736))))))
set_option maxRecDepth 524288 in
private def p23808 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ec62846118a6216ec3084487862e121a5dac11517691a9e62486a68d4b1a943584c75977a0da2639c0ad0162007a638c38308de0f5c1d84c6f88fe044c0a24c6d974a0cca635c5f30be212c2634c45508b6183a633c70d0d4d149e298852698cb17bc5e74c5988e23162293c5270961318e17e83328e3f1c8423e871f0c2d3186390871f17f9317e36c87210e3e31762f68c5b86222f1e23e8bc697fb17b45fe4c5982ca30325f7c3e117dd315e2e685de98ab0c8c3114c538abe188261cc5ed08fa30e2207c407081d31462d08bb4984b11fc612465f88fe0ccc34786910e421c3432f870b028a108c2ef4c4f86862c32626c35b06d9191e35a8646989715ec3858c498e1a1be22bec57d0c11311e1a18368982716cc609462f80021b5c317448388fe120a2a5c1870a952cd623f831916691a6620380f50821193634c864c8c93195c32446b58e421ad2622c47d0b963112621cc430af131162a885790c36310e5e886f698831a043474c3f8cae1a4237dc6fd0df530be23b860c8cfb1bf433e471b985e1c6a61ec313169311f45a44c3b9842176a61cc3110c2d30de276836c986b16643044c3387061172618c45907712eae59b85a11755121e23c84650bd2121a617c71d0e11300e60185d896932d240a24c2d863a0adc19c4c2b855a0ce2614c4070b3a1042613c383080930960a28ba7974e0cca611c3c9018130865ab87088d171c7434546818e421a025e1c40708c22cdc2d08bc28e071c0c3404c1f97a21c1a60ec35b0d931c843648424979311345e446978d321a5a60dc7270d771bf435d4c198bde188a60bc051025530562de8c1388ea182a608c22b022a0a0a59ec5cd05322cf2607c4790b9a17b418684878c2e2f4c2434c0d87f6123a605c30914b9302627685de980f01f40644c0587ce0f42601c41f06d93006210812497ff01440924bfd88fa173c5fe46e18d2a1b8c37084868907120c08986e5028a19a634c866897fb0c5c30b4bfb88b6182a341c70d0d052fe636e86578e1a195a5d2cba50e3d2fde2af83ca97eb0c840aa845b0c452f6e08a830b17e9121623c8139090a1b643908113061e2f6a5eecbdd0cbd2fd623c8139169a05125f9c5f70bea12c25f8c01501312fbe05a83cc97db046c5e04b998dc61b822bec4770a0a15f45cc4beb8bde182a5a6cb4d024d2fa60898bc0975f11c430544f789ee2eba5f3c47f014205222dbc54d0af116ae2d585b709612f9609c8be388fe0c3c0a24be18aae156c2584bdf852e0a0a5d9c47d17652f7639086d897b7197c0a24bd9863a05525d9c4870db21c8432f871f17652f5e09e80ad02a51b0e15086c2976b101c5da46878d321a1a5eac6e10dc61a52361c407022603ec09386530caa1c8438e865f0d8605142218410976f2edc3614bd38db22f46390871e979f11dc29a860c979b11f42e783010c2d2f2e36c8b36979311f42e783190c2d2f1e2a88618978b1c7438d4bc396b210425e0c47f05f204e40a24bbf86de2ef636186a58e3a1a925ddc40708222ee65ac8b36976f1c743914bb58822049c361871d0ca92ece0a284230c2d2ec626f8620975f13cc25885f70aae18825d6c5a90b6212c2333c6e30ccd2eae2ed8ba98dc21b8c3884ba78cbe2e96390868e974704f40aa418f8062063a5d0c2a7025519ce02a86730e2a18e25cfc5110acd2e7625284a901e208ea5cdc7110cb71b8c32d4b99898a151a0fac0d30121074e285806f03ea074a04dc07708b9025e04b800501352e5e28581ce972b0624077826716ed2e4e03a81d097231404292469f8dae1a7a335cb7d0cd52e3e01c8108971b136c27843ab87561172281c5030a492e2e0f781d2971301a40414b878312127c25281a9001e08f25c2c189001a00540d484a104792e0e2b88542970314142a24b7f88ee182a381c7210e0d19fe25285668c5318a4000462b8c56000232ec51308b90d6619e83ad06b118de38a867e8b4f18dc32e43bb88ae0eda07fc5a701fe0eec38146098c12114c3084b75867a0d62379c18316e918ce31986f296fb1c5433945078a0e142422e4b7b830613542c9819f000e08e2328c33d0086135c1aa4631867a010c26b8356877718c432843b5877611441da46438dae190a382c6f10cdb1c143364193897e00bc0c94b798a2a01e40e94b778b2608ea5bac4d50b2608ec003819e8a9714440e845498a92125c2a54b738c8e2dc6390865e96df137c5a140c389be13fa060c0c1001a030a5b6c59304ca17123f6c33116011fa63ef87e90b461fb25b4cb6916492dae3ef881f00a2246a5b4cb290ae62caa5b3c593098e16fa5b2c3330e161c343484b63891a188422b83ca8d531bf43544b6187ae2d7e1c183cc96bb01bc0f7809096b72d140ad813d003d203605080a510192d6636d8b578e3a1b0a1cac37f07291af61c583d28c6b18d435e4b5582da20e220ec423083a185a5a9c38307612d462ca823a8adb14440ea456b8ada127c2b54b4f88fe044c153814902562d3632f87210ca52d2e23f81390bda051c5a4c617168f199c3718728968b04ec0ad4b43898e13fa5a0c52b0a7612c259fc52d0a7a12c259ec22d05052cee08a80fb02512ce614f85da85ff0bfc59a443d880e10f42084b3788f211842434b3582360512244c47909112cce2318b3188f2120a597c06d00e21172596c17b031d) (q (ReplayFast.packedGroup 6 0x1b443268d0f082235d4647884b01f203dc430884d063e0a3c14585eb0466180428e851b068a1a6c34f86a10cde19140c6870b1ade35fc5b685bf092e073c53f81cb0c52020c04f80c89aff03d40d582769afb04e46bdc30f028d2ece09c83130bda2eca6bcc03b033d30e62e58c389aef158c6b84d758bd2172c30085d90ae61852693c0a31a4e0f0a0a1c0a3028535ce36c8b710e1704e43854d71863e2fcc3114d1d827234726b7c7bb02c620d26b6c7f110ae217c42c885d166e0b0c36d884b16ae343a6b5c6a10ce135a62b185610961359e09e80b702a5327e08d8c9e8e331c643004d6581463312359c40d0d660e6a227c5eb089d358e02480be9ac318b43884d5f8d961c926aec1430cca154c35d83c49ab702840a34d59870e0ee26a7cd4f0e21355e03580909aab0a642ed4d53968231ac3034d518da2319c5f14d4f97322cc26a6c03d06a5352e01e84d306ad352605181469a8f0d6c38b4d4588c20d0c6584d438166007a6a0c357099e0eda69fc04b03512d4e1ec8b529a7b029c3144d3b80c204d269cc04f052604d269bc4f9096116de2db83d29983319c3688cc09a6b0e0c1e945c986b61722699c4d716e934c62e68baa9a5f09bc5b382769a5b1aec36f4d2b9682183a694c30b02723222693c44b0285349628285469a470c8c0aa44fb89f61792690c4570c1d2efe1a18467177e103a373c0a30dcd347e61d84109a3b0c4c6374ceb99d61c9a68dc3bf18361852377c6570ddd346603580949a2f13ec16385e49a2b0d6c05186ef18ce0db2600c36f06da102c6004d13873211243004d11855e2962687c46901f6168c2084d0d86460a2a66bc59908320d041b78cd706d5342e210812a9a13115c1dc4d07806e0192682c3230c4d327e09c8c9e99ef172c67b4d03801e0422680c6230c420bcc2a68149078633fe35d866499fb31ac22e46998b321a6267dc0fb178533e615281270846176a67bc54f0c2933d622b83b719e70ec401e835699e300e40484cef8466165a5e4c4490c292cd65b88bd117922cd2676c4250d520db22acc3890ab20f2a675c6bb078533a66618b0a99cf17a4672c5cb0c292d1e050831b02922d1c30b4ce3998e2e6c62b4ce1802a042266fc5a70e55337601983b299b712842df454b80ea152a377c6630d721bba66cccc717362ce266bc4210bae04aa66ac42106d5334e0198095001a0192668c5170aed333e2f68ccd8b96185a665c5550c35315e14f8c569993045414b812a998f045414f812a998b0d6c1e04cc3806e0d4a660c59d180713b46014cbf8cce052265ecb7119771b645984cb988c216745accb3716b210325e9cbd3166132de60d83be996b0d0c20783930d671acc3624cb3878a306c30c4cb1881e2d5c36d8b3098eb119c1a18c75081d15d61df85750c6b18d437f46a586d21a941c94c3786b630da657c5cb195b17a430b4cab8a3a15da654c54d0789329e11880f2984330842064ca587060f2a651c35b07893286238848e8b93154c1e245c38b9212642e14c9f8bda0c2c5a44c9d88960f0225cc4b916592eee230859d17752ef65de836a8c5f145c30444938c5e124a64dc5510c3532661b286c8992f15cc1df4c95834a0a3a5f1cbe30bb1324e28e8574992313b41b74b4b8da22d2c5cb83410b321062647c59d167131fe02184d7033d31de5d4848897c7107c1b44b9789da17825c5cb7116ab1b642444b4b98ce1b442768369083e177a390c5ef0c411c7663b86208e2f0dfc1df471589ca1782386c551062e186a385c11317c51c062a783be8dfb13241a8462b804a03dc02a862b0c751bd62a985768d5f0e4c1df86b50d5d1bbe23d8c7e8dc311e437046ed88c22eea361c47f0d851b9e1898b4a831f130c0c746e3830e2e5a36bc1871715064e0bd8192845f05845aa414788fe051a0c0c181045d0d1619d8344868f0cec1a3434986760d22209c40708250f0623d83c08823101c208440d880e103230bc47d0c2d052e23f814a828711fc0a1414988fe052230cc47d0c31185623e86148c3b11f430e43c788f60f1a1e2c47b07890efe23d83be878711ec1e1419182f606420c6c17b031918b6371862c8d571b8c355462b8e2e18aa36ac7170e011a7638b869c8da71c5c37746b38dfa1aca325c6fd0c951b2e38686ca8da31c3438546cd8e3a1b32358c71d0d61113e390844e8cf71c8433d468d8d1a1bb2350c68d0d4118f636b863c8d131bd4344464f8dea193a314c7150c51124e3738492889f1b4c22746cd8daa113a212c6cd08491b3e36884248d971b2c212462d8d9e1092000c62d000132362e58c8b8bda30f609c8c3c8347136c0bec17d0345322608d814588fe0512643c0150475186e23e861a9673173459c42ff88fe0bfa642c16f18192e4e0c38b9296db13545b64b7783122dda379c2650de52dee1328b7a96a306245a8456d830e15b20cfc183033d0d4619e835086af0cf41ab41a9830a06a20e6c18703990e3619f838c86a70cf41a94355867a0d520eac18703a9073e0c381ce83a3061c0e8423b831208ea11ec189047908e60c48238846b062411a4237831208da641c31f1831074e0c381d296f3061c5bc44f78bee17d42ad84f70b561792640c51d163531fe0a1844b078131f61bf839298f70e0c1db4c79983e176a142c115050931de2dc85ad17c131462f78c549893) (ReplayFast.packedGroup 6 0x16642d188df08e2123c21788a717d608b4470847d0b9e0c3414186850cb618b459d835b00a223041f287ce8253232c43980fb02521f3c2ee842f116a229c2338da90d821ad421e836507f60f9463a88d91446230221ec42f114e0d6c38188c082530454465887301f6101c21788a700a204a432986550b4e1ad45ab843d082236a422f843f116a123c1eb88c106b61b3c1e085cf014623845fa88448e030dfc1ad870094470dfc64b8cb48e070f941b2c365091d17762378dca884b0f94247436588e2170c511436186c2109416482b505261ffc3fa85a10b9a0d9421786ad0ff21fec2338c3a86cb10941b082c90ffe168415a87f505260d9408d87ef1b162fd4404436585920d8415a87f50b9a10943ff85a105260d9440485db0e0e1a046c9436590061ffc2d0836509da10bc3fc436597ea1fbc2e685dd0e0e1a046dd4361884a0ad4149836119da21fc464811506ca16642cf88cd08e210bc45084ed0e062fac46747038b9a364c38185de86cb0ad4676887f022a17341b088c9057e0b2c2128293085e228427685dd0e0e1a046dc836518320bcc59e4ced9b7a109407d8a02977b17342e58888976b35842ef4a018642188a1b0c42505960afc15a836110fe2ed423885c3119a167c21788a114020d6c5de4a0194021f241fd8b1e940310bc35688af14022ef645d83e3163d2806450805114012ed621788a10d5a22bc6428d9b0f9222ec028835b14030dfc05283c10d72195c66343659b26233a1b0c6ad085e109415a82930b4203ec1b0887b176a22721b0c42501f616843568dbd05960afc15a8293140211c46428d9b177a0d9402881290caa2d5c6d483610b9a21f21b2c7bf0f8e173423d8364977b108408a887d0f7e0d0c6d48051177928062e18a00884b0b2415f82b51b92101c212842f0d5a21a443187f310ce119c1a185cd022a33b423888750b3a10345ab8709167133b62178867190a366c3de886b00a211ec1ad86c90d460daa61ac5371869307623d8c1c8d5b11bc6ca44259b920b2c15f84250b8621d42ce8a74884b372420382c9057e0ad4238848f085e218c43887f310ce173408a84ed084a1ef40288ced10d60f5c434834306de1ab42d38cc699db11ec1ad8cec884b101c1f883e510d221ac1a1847b06b60da435484249b9f13b45374dcd8a6e18226e5c3f1091d372615f886c9b8f01446634dc58686298a61dc343187610326e1c11b1b75370625285469b7f199c3424c8f991e052a359c46706861aca6dec2c9057e04326ddc30b167936e62e18a749b6f072455c4db58bee189a320c66d0c8136ce35a83c29b6312842e24daf807e36b626a819e9b5715445824b4d89da3112363c461181d0d9620383610d821b1c5ab86c90b4e1c2409483650bb9104e0898b4d18dd0d8e2f8860c86c3101c21e841306c604a432985a70d921c4c1b0436386c60d9c36487070bb936a6233841099bf337c0944ce3898e338a6c3cd87166107f626881fd033d2ed62338bb49b4f045459e4da5822a049a6d1c12717f22cc268fc5a108ce347a207c343081d36862d087e093cb02844f24c798bd231e430b4d9f9a9e176a6cec6d10cae177c21181269b370f8c2474d99888611045a446878d0e1caa6cbcbfd0e4a195c0934d9587de123a6c9c30d16793646342865b024d20c62d0859f1061363e59c8c1f983e2ff26c6c36714c5362e2e68c7917f936262dd860899eb10bc23883ef0a6a33d45e74b538a6a2d4a18ac11b0629361e38f86d889e713cc2f2411188ee14d41d8410d8222001c0864d858b3a176a27bc62309ee18926c1c00500c936062cc862e9aff317c59b4b91972215e26b7c03b012135b603a801e9a1f16d42f24ce3898a1822664c3211831323e67f83c489f716d416184fa98b701bc0e84c3d966e30e659a86d898030cfc22e409f813e2f9e427822310b52d9e26a85be86c30d842ee4b4797522cda4bcc31112f11c2e18d8be688772f7459b409f909e027c0b781670f7620d43f88113087611c4218885d085e214402884ed0e16213464188610b962d1c2cc85d90e0e2dc468e4b478c16179c61e470b998e1c2c329443b909e027c3f8885702ce20d40b787bb10be10ec426843110ba167415a8b4710c20c7c217885109da12341458b1f16ce2c625a3c1130bd2172c5a3443b90be1fc43dd843110ba30e402881bd885e214204fc859109e10ec04f81bd10ae118459886d917a2320c322cc5d10c106f63f881bd10ae2144426885d08c213b45988ba918ad06f642b8851109a2cdc08a86d90dba1914633865700a20b2c0928cc901ea212c2da85e504ee13940de8c01130d13e627c85e4887710ec42c4c398b3a336221dc09f0876174442787f10e92215c42f88510e9a35b459b86d90db61b7c5e88b570df6343c4258c390bd6323c62d8860991f0c7c3118625051e17dc2a684e10b561794272857898732cdc372864d0db21fc44268645018a05cc61c8861090f173c2434c3980a20c84311845b02b60274065470b96e234a2322c84d16e234a46b7451b80a213b46714315862a2f9a0e5cbf30c4103e659b830b02721b645b88c88813f213c21a809f10ae216442e846116621b645e880f91872218207cc3351831027e42c884f066e10d41af87f110ae217c3a3874b10ba118459b859d19721b6436d86dd0dca2dc45e88b57178a))) (q (ReplayFast.packedGroup 6 0x392c31a85769c9f172c2a88e07860a381a726c5531c9618d46554e4b8aa618b25d0c003000a02ea38ac2a71742049c02780f504de09dc14385990e2a0712724c0a106062e9c0a4465f82720be432f4e4799fe0f02625cc4b0bbd31061998c410505309609c82f9184931262338c488e3f172c1838333184a1a3c226871e9c8b0bec6368e2c95970a9c2ef471b8e361802559cab30bae2b2a045c5210aed0216042808b003d390e0c48185051923f617c88fc95b72b1416a8ada9c831dac3b6801e8ea71d543a9801e9c7f041c71d4e3d97a238b2610cc210bc1113e09c844e9c770b1469d4e3984ee09bc2c9823c9c6f0b1409a45758a3a13b41bf835b0ae9347e07d8d1e9c6b0f941e6845902a538ce233840e91fb0bd417d88fc8f5f142c3d7470d8b9e1c3269bc4d31a6d375e0378dd6831f01d40e6417b82f6063a718c1f10dc532c62308cb09c5f059c5fa4daf84da36ba716c5ed05f63332715cb310dbe1bec2bd43bf86b60efa357c37f0d5d38a613b826f0b2616fa713c051019538961bf8cc48f270bdc18487929c4716d4304478f8b9e361a3c6c78d0a3a148c3c7478d8f4e147c3c647238e462f143004e1f867e129c25183e51c3d38862e58d869c3f159c1e54e1d8ace0f4a70dc45b0c1926c62318d9e934f269c4d84e198626185c1f9c423028904461f981108317062c0f389a89a930c4c6a44e1787b2044619e833f022138561f3833f17ed2a3607d876c942303ec50847af83e2151a3d4c7a90482091c54647a99506094456947a58f521e941a187ae8daf01bc36b4e13854e049a626c19504e11a9e62686a70af53846057838b079934de20b835689eb13d469b44df89be14342584e0f8a3e15da706c6690e56332a705c441089a120a60fcc1f18ad3826001800d01290d6601e84cf06b1240605080a51201381e1998ba50c3538160c381d1094e007a701c0090131380603781cc9bff04e46374dfd893e151a6fdc87f061a233a6fcc21b02e5327e2e78c9e8b4b163c2d24df788c22eca6facb370db22dc46f9c0ab028d37c61af8355092e07526f7c04702f937b606280929bd715c46f0452f8a5e12c205ec06b0179379e3468678831b00ac0c64281861e04e46f3427f8502108c13f4b938a1607c45c94de980562cb26f3c0a31bcb2e2c0a34de38aaa18626f0c5050a85377e5018a3704ae29626eec55d079533f623b8cfc80e703b4039801e9bb713b46a84dd99a5a0efa6ebc1f3007602626eac77509da1d826e9c6fb0dbd374623a847716e9372e1af84fe9b93133c26986089b8736fc53f81e5136936fe0ef81d91355269e0ef81d9134d26c64d881e514f529f613b80ef047926ce4cf81e5146d26a64d481df03ca29f24d4c9b303b226a26dec1e1136136ee06980e307992ade0028015021526f66dd8ab703be26f26ddc1e103d626ba59dcb3b0cc936e616a8ab89b5319343724da382be05524c9c99303b2263a6ccc99f14e2078c52642db85b629326a7cd4f0bbd365628881ce9b27017c02d801e9a7f138469f481b857e0b2440d87f29b2330e459843618bde11d41b04d8b878610fc598481b98e6206c07c82cb057e0ad46c5887310c62fe4214886697f301442448bf9198d362e15f82210f79358625184a70ad133ee26f84ff19db125c2b44c778236173418c8c391b322cc261ccc610db12f9661c8b3086c30d8430549238db22dc45f2490998ee3022483c9090a3e14744834909924614844844445888a0efa65bc465166132d633286bb0cc611fc051835b0d9611141e04c73884e03e25a3c449077d170626685c096472cfc306481d88b2056a40dc2bf10dd206618b861d8aaa0d6c1bf8cb70c391c762768b2283fb288c0fe43618bde1c720fecc7302b1017602e8059003d04a601d81fc81f30d8409482bf01f221ba2d3c06b017d03e61b082bf01f20b2c43940f981f2206c40c8361057e0ad42ce85a710c5206e1b08dc881f303e41b082bf10e9206615f82cb01f20d8409482c9056a0a4c40f881d1036206441085cd0b3a2d1c2ed4c978bda361a07cc36102520afc07c886e9913115c1d846c780ea15b207cc36105960afc07c8872887710ec64440f9857e03e41b0886c81f30d8415f82b510c60d8415f80f90d8d30ee05983cc8d8f1b1c43b40f998320c8407c883696771bec2bb45a7968e2ce21b0c3610b4e2cec67d85a716760d8416482b5052634c43fa4b3d894a171259dc2c906c20ad459d887f0ffe04541798365167a20fc34183210e4a2ff44674b3b856a0d84164887f0ffe045459d88cf17d72ff43438d92967730641b085a7056a0a4c466859f08ca2cc436e86d10bb6284e2e6887e86c30b2c46585a705960b241b08a12944704ec0aa4a1385960b2440282b5110a118414981151b45169e09482cb0b4e234a47dcd6b068903ce09d80f28e2708dc2ca85930c15169e09482c9100204a415a85a7118e03ec149871311f6049c32986811102364c46b48fb822a2202389c71301f60a4c60c82f3064223ec08a8d9116791c4e17388d48b4f04a415a88c70526220407d81130b42049c2d387130b9a176a381c4770d9f150430646c18612284a342c3c9080118b61bf83c2887b14dc30643659b8636fc6944129866e04a21b0c8cb01f62012094c2b5057e0b241658dbd06c2201414988cb10e6221420381150252) (q (ReplayFast.packedGroup 6 0x38ec02f8101118e03d420380591102046c2e6829d176a31d41ad88b1117a0f6c1c18e11015f350c1e6405989da1dbc3b88ec1117a016408c80af11621af4233840f0a9a1b1437d8e4a82331fac02c405394aa0e2c32f8e3f05263b4424486df0df61b7463386d10db22dc42768d3b01ea04742fd80c5085a04e417c8bc105c2051c21084230232045c1b683690bb200a419d84c100a618e431d86d30ed235142308b911c551da63b48d3c9da3197c71f82931a7603d4112838b085a232459b8d450db222cc5b883030272051c04e80ab1a8222fa71fce3f091134de0208d369d9b06940264ec785be21c2361c5a10d851a5634a8eb79732122232fc2250716085c32f4eb3853a0a9c3fa465f8cbe0a9c17087f08cbf309432f88029d3321fc1a1887c9c7b38f436c4df588ee02342a08eb69a5733bc695438b9d8e10cc1c54411853a0a8c431438b88220e2a370c42910d916de3708332882310dc763438b9d323b1c2168eb311463b3417c81391d8e10b4768829d05261d843af88a110f637d44528461166e38ec02f86db0dbe03d40808b570df6104402c85d7071602bc2db4ed194aa17bc17c81391d8e10b46298df5914237d444f4eb39d663b1a767cdd30af13b364558df7114130362388c0c9d970b7c4374ec79d8e0b8410b87f09d8f0a9c612c113184938fe37286971c7d3a6616f88669c7f0c0c1994d39966e1b645b88be894ab03a452a88989983153c2b58a72972f013c07a813494ab29542198e3f0b3a11a40748e99044a225421b888b16622eec36e80f50da2330469c8b969c7f295476380e91c7d3b2618d81469d8f03a44484ec586b60daa52aca5501d21fda71fce3f1d870b9c4324ec186b602ac7504ebf8072042a52aca5501d222626aec35b0156357275ec4cf0a89295652a85dd01d222340748ebf1122167452a8225112a10bc75e4ebf884e295275ece9711153aee14f85cd1769295652a8e9981d2224a6a0c3db16bd0b6e16d8a5294ab03a452a889889070c2c2414ba7893e1512108c5530421120e232848294ab119424247158b3a3a5a17fc8cd11520d0c45b40e981d20b8c74d82ff0e2a0b1417c832f02820c9452a42ff81d20be41718e99174e0bfa412cd41076503a60748433104a0a9c688c2e3100d20966888e9a80bf017c082813481d30b8c46a80e905c61c54412811b1849209617188868e2b0a7444342ff85f204e463782ff104903a607487148fd70f6c70840e99d360ac4721842d05c604e417c87eb01ea04140808781119a118459b84370db21b6c4548b7116ae103c0a388b7013a02ac05088c30fa2016403083db010e03a23f5ce9b05c60be409c82b1085a04d40278e3b0fd62cdc36c8b71028e02843e847eb85f204e43f580a1028e2dcc065471585c63aec17182e1100e3a6c15782f914aa0b8c0898dff0cc61b4432b8715032a217a75dc2a7100d3ae61838a5d065e05041954eb787060f6c1db4eb581ea3672759c2c514b1352609c8d489d43154c7504eb1809602ea757cb630abe0f8c756c451079530a607a846918513aae21988069d530d2c1bd4ca587ae3292753c44316613766224835b1bb13a962328d9e9d4716842f04ea18af218d41e24e9f85c621d274ec303028d3a6e17182df10e93a6614e82a710493a4e1a18e929d2f119c1a184ed17c53a561628e6c9d27119c2064e4781460dfc7234e91899e0d42747c5ef064a188a746c2bb1a753a2e56c8a1d049a2a4a744c5bb0b5e12c2743c467068610342eb83688cbf13b432f4e8586862b9a741cbb109fd391e723814897c710343628b570d521c245f14b6596ca176a37ec3430df91c8e2ce87229acb0dfc6b24e8189da315a724c2a702263922689c6b1178a344a63ac46709da103c63a8b57083e1c246044e7f855e32522d6cc6b0b592996348833294bf13940e24399810214841cc46fd94be1bf45324b638abe2d8c6cd4b9b97c21882327c05109da04ac5cd85e081fb069c14640018002193c07e4e7d8b9a0a742ed4e7b898a13fa709c0f51c2539e613b84cd1c51016602c801e8b7316e429e860e9cef173434786910d021b4432b82831672093c0934e4b89da15e2059c0ab1c9501660d28059016601322d6c60d0c1616b459f4e1d84b22a3a577c49b094613fa572c4a3094e0cfc70e49b795de26dc1c88ae49a67010c6994e7580a225c2739cdc906a1192632480ca9ce313343d74e6f807e39aa736c19504ed29f653e82709cc701ac05d4dc181de08ea489c49d0952151a03cc07903a90e6e24c8dc0872f0e5c21f839a904f092456b482389da2c6234fc69f10460a7c489469f854a0a6441341918062130c1a3869f0cde05ec1788190995f17f459045c1851a390c73145438a861702391c5e90e451c6652b89fd024625b20a1c1130285113e2f5844f0e311c8e3918cae8a8712642528542889f11fc2274db386fe02946d94e6b89a2067a72cc5cb06363962734cc95003d399e2f7860c9ccb172c6454d1f854a347a731c1a5003d2b1e23185a116b12ace5598ac686270c4c6674e61863e0ce272fcac503c22c6a67ccb310dba1b4432b8cf89aab17346aa4e5d86862c2a5acc34316b137866f08db50a852cf624b8b3c9cb7060c1374bab8b9a0a645d54e599c16185a72bc313192d395622681469917044c6454e53860a31b46574e518aa6) (ReplayFast.packedGroup 6 0xc446654aa7879215aa144c189030a0a224f5c4b71ca927a65618203154d257e4f5895f06ce27a24bacabb06ce25d2107caa9041e27ba68bc5b51a2d36260528ea0974f12545d347e98fd21f242ce8da099d73a746ca8620995f04f40a94c8f995e2c92503ca0704ba3872540c25b1501092e1258a8e927f0c7c1458b510c4514c62988d888cd70d6c0518c8e868f009425a836708160d1c49f84f0804f009c6f7866b16592e6e2aa80a519d61852308c5ef08e23a9c30885af17353ba615c828a9dcf0a7c6044ee58b021c825e3c5e9178d3b8e29b8e229dc316647534edf853a318a1e7c3d7079d393e1538e4e9dbb396c2bb4edb97a638b276cc55107e535ce72d857a824f045414f81269a5712246b986d899eb0fbc29a84710c1a182467a84571a5514ce29984b09daf13142f24ed58112023c00f437386e60d42542c1d70a8d287e0eb81cc8327079c0c94a15812228160368152935303a43e742498492096412d8247142909264d4824904ba2a124d4ca05049628224d0c9a903d607844d0402f805e00c450f418184f60602769c6271b4b116c0ad4ad78536369216dc13b02a5095e16d8a5c849b077428142438486095c1268ad68487286c1218a169da33b445058249150d3b4612c8247142d3b2e21a843108090e261c483d29d4b003c00a80be9a7f34fc27080c11ac215ac2b48c55092e2fca6d4c46108c622ba5d4c2e710d9167e2cf8ea48c6f020459984919b5203220c0cb7d0c6e37bc24881808bb313b45988ba90bb12fd60af8bf4985b057c6164ec18bda0c446c34ebd80ea075275bc04900ca001405f436d88420db2090c42102420db256ac16d013d2a3e5478a8504a22b52547c241048e2a3a71ece3d09110f0e35a8bd107853ad615385da98570c746154ea78bde2eba74ec513039d396e75b86fe99370c1464d4bc9865e017a1e1c3c50786107c5e44515816a145272cc4510799381e2aa8e069caf24f45aa4391804612cc1c88e5586ce0d12386cbd30e19281e50c825b140d2d9e5b382729c7f04e474e441d860e107271dc5a30dd910765e88b710839051e7538146927b1ad45b8893c9233028c5b886b5193a0bcc48c86249c6b004400b80ba9c332e2c6ff4b8781f20b3a28ac1651c6901e628a8078970b0a1c5c28b8703a920662e788189b173af41d94d7b8db21c2e18d870a9ae704e45e88b710bda386265fc31b0aa232fa6a1c29306651c2e5b8870b0142395248cc54d123110760a38149089a10723b4c0ab0ed134f607d86ec9a6301444bf4cbf8db20fce5b88bd10c32186c22683f28e172f445b8831b083a1c2a65ec0ab19792f966f18729015632fa1e0cd2d07812d265cc86671662110c637431982260c642e78be51c16110c5a44d2b89a60ec2693c013003202ec1e64c9d8d6a2dc40518149028e108464e4d1b82260522668cb710d8932461a18c90997b0c0c0a44c7588c632f43624c53854e2d0a03dc38700f5312669585af096216ec6954c039d6e1ca25b3cb6704dd2fde1dc83b50706100a5e1c1891cb52ed61ed83cf87060f3a5d5c5410c1d2e462d08d54882f0ed41db84171a411036230840c96972bcc0f08ab48fcf02ac3f34b4389da122436e8eb5169529562fe8b1a927f1a74374493d8146246249bc051180524d60d3828e9247153466849199a4e10841e249178b3a1762362c1390d8924561c183d5079522f62d08e928ed31884311854d05e61b2c0a3844308962cc469683c28da70c7c31246cb8cca2dc435d86d91b151b160508d7a82330f9c5fb40af854a312202fc053081e10cc449805f00a61da43698769015e017c20780531a760a4c44888791a622192057c05f081e014c746842d0da5017e029840f0866224c08c840f0d9610b4362805308fe1d7443c88910eb2046c2e6840708c22cc436c86c906b6223c1628e3b00be0f6c1c18e11020202ba08cc40f00c204623f5c4ed1c55046620782b1026a041408086cb0d8a014c3f5889509da1d7472181191d82223a3f5c05314aa103c3658433112610b4448846118ca226c2e58e568dfb0b1402f46cb881e10cc365805311251b2e02987690d961fac37e8937175624fa37ec7eb0ed2120437e805312291b2e029888d00a6103c24086cb0dfa1da445e8915958e224245ec9171232351407a8e8c8fd7014c24086cb10c91bf602988930dfa014c44646fd8d96103c02986fd0ed222f43f546d381ea1b4c44848bd886e103a3f5c915126a24f42e682990b4226c23b4c42d081d1c062e688788dfb10dc7468915085a03d45e1893c8da72f0c43246cb80a6224c362840f085a014c71d80f5111a351444846c5881e014c21b888a8d4b153c447465f8bde314a303cb2f0131103e20785dd00a6224c3fb811312461222207c0530fee044c23f888d0c0e226c2e5840f0cbe10bc44584ed088e223c1f284270dfa2242223c7010a9e0dfc1ad86b91a36111c365465f8cbe1fda207c0530c0e226c44687f7081e197a303c053111a29542f786c508e2103c217888b084e123c276889107ca119c1a18e97111e16641bf835b0c0e145c35246c580a622343fb88931ae62cca35ec4cf16e9197e4498b330db22f4472c44c1949a0784538440f80a62954606889487172ec402cce7b1686181a029c38b044a197c029843311a23b2c27684330ede1dc423f842d058a)))) (q (q (ReplayFast.packedGroup 6 0x11545fd43298b9e1a1c5fe405982a611645f7405390be01640298165086206f428a8c590bba214c42e885b0c6a215213dc7270d76351a029c85f00b2014c218814108e210cc13d884f1c5e12ec19481bd084e0cec6cd87f110ae21544308115080e11ec1ad8d5f17f90cee3dd81bd086621743f8851b10b509ee13d87ba8257045409543298b9e1734488427b886610c442e87f1053a045419d885b085e09ec428886106020ca219dc571065e08a2029c0531099016602c847f06751696213809e88ff10cc0b786d48677016419d80c5088f10cc0b8433b80b20cec3f8816b0f750cee218885d06762654430433b90be014c7474329866630fc60b412b80a20a6c532812a80b3014c42f8471037a10c41af8329181a016447788e511da19242e685dd11d20cec478847d037a10cc247880b07ca045422388ea867710c4238838b14dd01664c8847f181a10c40de847100be10cc2128427091e1774426811b0b9a0cec40a8813102213b42238a6f00b2205a19dc29f01f22962194c43310be014c1948471091e109c0de835f086216943da833b106a194c44187d9101e242c276805114de070c4b84653886206f459a86530fe221746e387ba8f6b0e2c3908a6f184619244ee80f9014229643ed87b5053e1f622d2c4711b3621342d288610e4203046ca89968b4b327c41a4329909e3a3c194433b922224343ee88170a36243a194c32911fa2972029c85f0b4a2184641899100a617bc62a84710866109c2b78c190e921fc442b86110675014e42d8c830bde315441a884f1472014c1144a39990611c42f78c55037a13b42e8835f071628e40b880e716310e2e2f7838a947305ac1144a2f98a221824fcc35b0a9e2d1c67249eb80a213b4604870f0e221aa432d836c8dab109c36a499d8b5e33ba2d2c4330b4a1fc24cace65106916962d28431106a044c646885c8b4b04744ca884f02ce0c742138c2b0b4a04341888a1c932f11c42478a4d13ba08242c28a72932b10c4722885c932310c442e498b860a2d324b6c56b14d12556002819e8d0f1a1c4aa4969822a173462b8c99198d255608a822d17bd246e59b871799a21b621f9c3f3179518d61ad85531c9618d438b4155864e0552473c46f07ae123a01cc03917e2042a377c5cb1c0d1b560b8832f013d18ee19186248b07028c1ad81130dde305a0a5c113014218ec0a540598bde2ec4238842f0e42160c02c46c380a23452324c8ed11de13b4473427b88e22d8c42a842f10a21eec3f882a700a21924628884d022a09ea324c7f10f7620d460c80a305e62d3a323c47716a518fe0528212873717c45bf839a8c772dcc7134629805227aa1e2c05106b60294065864707891696131884a8adf006400e813f180112ee0b38834884b05bc212434780a2192460b433b909e212c17986c310c20c8c41a427b80a2305c052864884c703ec42b40eb8a0a16042a34069879a15ba010c1c900d228bc01081b5148100860758a4306760d7c0348a2f0a2e075c0db81ab12d228e4014804704c600846d78265047e18ea131c069145e06e452381ab1472136c0758a43036e25a419d8517149610d412a83470bfa175c304892e81d701a451780eb036e25a2075c27b148201a4517804303ae135c0cf823f06760d7c1318a4b1b5e09944fc8a3f004a048c07581ab1472011c2d2427b80d206d4517426380d228bc13181ab1471098e25d8069145e0cec1af804704c627e4012812300ae18fc34681b9148e175c5c6418181d60602131c4bb00d228bc0eb804309ae067c19d835f04c628fc13d81b9148e175c26d8de703450cee0348a2f0a2e0cec5218651148a0e9c6cc433b80d228bc0dc8a47035628e426d833b12d2011c0da8a4103ae00a41b38629047e0d1c5258daf04ca18ee4fc8a3f024603ac2d2c057030218e21a3c23f06ce12cc2eb85fd068e13c44fc86e904c61b542d28a3e8c53145c0348a2f067606d40dc8a4712d20d9c5208021149609542eb85e512350e4602381a2867701a40db8a2e83eb01940f1c00d01210776071822882ff01ac0fa406983ba2932010c1d71b5e13546d68d790042010c01a863b12da06e40d581b503c629244fe8a611dee29b438c8a3b02fe01a419d84db008e015c31c8b7d0c5237bc075827916f629420f1c1e313f2290c5238a4114720d9c1c88123008e1a86350863f00ad18ee4c5899d132e25540dc81ab036a12f44cd8991132a0d9c26d804702460d1602b863b0c7e1a7434683450a4213ba51aca2f03c228d2781c1e703b229224b6c96d03c625a2780c1df03ca28ba6f3cde709e13bfe3fd80810f653bf60ef8a4c9df71f3c04088b49df306d42f24ef794da0d9c5304ef583be291a2c7c1d7012d093e1af806481ff03ac2c7824f01fd3bce02882a709da0ccc3488c670cae0db61b68c169cef045473b4ef18dfa007a209c2f90272104a1f9c30707e535ae6b5817a9ddf06cc2f24e45854e3912776cd2308b63412775c2b7051d32ce2aa8cb29d43155472ac5ed0c31361e2e58449087e361a70ec29d1b431a541994c798b3a172c63c4cef8be233ba207c175081d335e2f78b7e825b11bc1eb83b28243335c07a812d024a175c0904d5b88ea1172613cc2707a5332e22a815a95870c0c6ad471f80a20332209c2a101f6104a287c113054e1c7a1c6c50f0719299632b8a649577) (q (ReplayFast.packedGroup 6 0x219a524c333174a1862504c00f002a02ea488ca0f12ee048c55a424b8496244212aca0704a6094412a8a08948f18cc29244dd866a03540a78171086605da013c4dd004d2906077810a8fcf02843f34a3f88ca2f4c6734a3b8b3a3a4a4bec36712f924fe15b893e9473061469f47b180621ec2126c4bf049928d62318b588693130c1a4419384b2064a4fcc4711b3523b619f88ec81d317ec07449e995ca04424d0ce1f0221264670a811092f3385c088491788ee312220bc475082d242e14c8e7691f7029472648f19aee1b4a477c0a51ca123b66938110887b11c421e434980620d2230ac61511d3306c65148178af2374c59b48158066355a3d8c4c311f605ea3d6c4bf1659055e0c78157027a07323d3c305178d1e9618d8be48f47065469747a188e2111e223848e8ecf2cac3b38b108f3f1ae439289f88d93173408a86c88c371554182861a8ecf102c515475388fe2f54599471d878632ea27dc0ab1d91047e0b785dc822313ec3be81110ece047c38e87750ea61e463c082e913411d4e5aa800b003a00640098b7117a21e1c3c28cc919061d1469487528f0f17b467b471d8ee2002c00e801900261c742138e408e3b10cc08f84fb0e391da623888168e3b1c743b2842f067a2bbc3b08dd5189d1c7639e800b002610bc57787611baa2c641f8871d0e5d174e66488148adf0c846d1411f8446044647481110eba047c2b785d28e87118c36a45d3886e10bc214800b003a0064009873d1c821d4c17188f10b9a1e043888eb50b320b846e6874c8adf10dc2b784290902002c00e801900261cf4720846111de3b6c3a2878518a223aa08fc111023e10dc39e411f801600743ae88e90ba6006400986670ea6122471e86d90f0a2dc45f4874505c61e042f7811e8ccf0a7417a8da08ba704442b7c42f0ee1047e6b08d04822313ec3be811f085a1d74088856f0cce047c3b887750e7a11d41538b430ec1047e2b781110ed20ff447484fb15de1d9c23d833d0f0e1e8c3d887ad0f4e0d6c2038b3708c235141a18b59158e1b6436e8b070ba6175c3c88c670d922b8c1b5811f058a1d0a3c3c56f02221da43ae88e90ece1e942a984fb07fa2bbc3c384ed1ac22c523cecb331a5a351a3c3c3fd0f421e7c3ce8b370db21ad43b3862d094e0064251801303aa15a417b80b313d22bfc3c3832303511e961fe8767067a129c2518565163a2c2c2a787a48ed31db43b0856f0222199c47488ed08c21da43ba8477067a0cfc276890b0772038c1d8490b8a2e38aa3b4c477067a002c19f801908061da2476c56f0ee123a627d877c8ccf1e04171875c8adf13ec088875d0ece199c21988eb0efa2bbc23d800b003a006400984710bde15bc62a87611baa1cf43a9835b12a21e6e08a8eba821316f4084466782221dd427d877d094e0444251856509f62bbc3b386670f091c7603280511301199e2a7871d0ec1196614d8c1682231d7427d876702221d84333877d0e821d9432c879b0f0919663a088eb08e217bc219856f18aa1cf421386588ccf199c47488ea8ccf1df43c28e2d0e52199c171878118b21d142198d1d0e7923a662c88e88f3717b417d8796822304443b0479985f237ca088c2250ee204443b38b330db21ad471280a50e5d028e05189ee82231d9c27d875d0ee204441ad800b003a006400980bf0e5e1df417b8281014a122471e8e1d0e8a1b643c287530d6a32a43c5411185c61d9408887808f2f172c30e4795827235723c5c3231da51da61d983b10a8202423a0c33d00160cfc00c846f085e0fbc2138825076214e4048473f82f20562335c3231b4a315227dc76711da10e44c8866b132e13ec39f879b08ca2cc4372864d014a032c02884350f2d13ee218899109f610d406284a70956007400c81d50e8208f4111840315b51d0648b86d28cd713ec4c88439086223b43b38c190e420bcc2a687690f321d046418cc90f2a1e2c08a8139086a19ac3d0476989f62644476876712161da248bc2231ac1242e390854d0f132ccc6d986d88ed31d743b385ef1992242c3b48788921717bc23b856e89f725e44858917132e122436f86fb05861e0471185b509f6145c2f284e50af61dd24d0c2150e99266e2a08e2292f3265c3c2846517661d1421c873d132e11943c2800b003a00640098d910ea6264421c8785122e03140058013063a10d4032876100a225e24cbc4310ee1242e21887710f0a10e439e8767132210c4485842b0ea22cc436c8bd1151a265c2118aba932f2cc436e865717fe265621a8760828704e40a14991922e0884397491791da1d720c5c18b134124465478a8104aa2a3a485c90b0ee1243e21c873c9217118447e46598016007400c80130ea6390439787650ec2045414d8c1700a20d0c32c86a91d8923b6476890b0ecd24366c68a6e921723f43c282fb1d421ca421888f091fb002c00e8019002610ac72048ef97d22dc436c88ee887704e421d48f1973223be59b877091db0b8c3c087211ac20b7c17087511dc61d32475c2e30f0123a6238881491cb30e459b48179c5e20562f7856e9027172c76048119e0628d2407c3210671202e22a8e1a8d87044c36147dd95e6090456f47db9dea266a3ecc4ed122d1ed62f68e208dab16646cf468788ee30ca329c221109d19266018c5c8c6b0b7c42544bb98062ff223fc29b18c50ca618683288677) (ReplayFast.packedGroup 6 0x28a2c1c42f08de10c424785dd0d5a0f5c3e4882f1206251c4a7894b0287044c36181430b06175465a44f989f2188a3c3c4ed0a9e310c3c3451b922e10cc48b87ff086210bc46588a10a3621fc60f85cd1dce233c3838e2f16e234a441f451b922e146c3ff821510ae10c417482e5119a21b46418c2b18de233a28dc21510ae1ffc3b5876d122e05bc0b387c90862232c64688cf085e2284276851b10fe2e2c36983d711e2365458c84c51cbd336e1618b2c996713b464cc35b1b11324664c88ce983f232c43f88a109da307a646c7ff18df20fc73288ca97171ffc41f88a10d8622ea48bc38f028a231a189c7ff065221fa185c8cf0626232a17cc8c702ce20fa0a2c8af05f221fc0a2830b112210e433388ca8617051417c887f18de2fd441f8c23192105163ff891705f221fc08a883f061604e45c58144922f0be443f89171122313e17a8b358536368248bcc6f0c7f332465442f9996622446278cb311221f2431f883f05f22cd231fccb311223234637876b0eda0c8c24486d90cf60aec14781a1034e0bdc17182df119a21b42f789171a0a15842a6863f1175323665988910ffe323441f8b8b17d132366598891191a31ba65dc2f71b4132361918c191919086e174821b10ad30ee18f82b9187532ce6378c831953233464fc2e9042a215a64cc8a111960c445a64c6f919e31bc32488c8989f0b846274c9184421f22646c2e3119931be111889105c2086442b4bcd85ea17b45e64c4f842e215a10ec21d18930ba442b4c019802348a620c5990bb130fe23b8e66987737e419c4c3988ee15047334c338a6a388a611cb8b0629306e5d18ef08a6702ac2e445298a5214ca60bc3d30221300622d8c5497f70bf41414bf1855a16d45f2c5e503660a3a5f0c2b9063a0a3c7748bd9027630ac5bb8eee97bf0c6c76c4bdb89c216ac5034bcd979a0a6c6364bd3863602ac659494d8aa2154c4a645758aa615d21a4cd6b06912f2e3bf82e30eb12f1e74f886484ff09fc3fb4bbf975a18225d5cda916612e9661d8383174905a60b482c91a75285e1208253142d2e96001800d01310f9e19f83e6972f0cfc1e58110971b0b0c6874b7f86220c244444b738dc63a7430643e787ce0442152c2a510112d8e004801b02162f0a00bc0171c0513ce2da84f296b3115c6ee8c6a94af0054003809887cf0f9c1e64a158042295a40ac033102a28525a9c1cd031e01dc0a94955839e073424b8954835b2d4c0d6828e96a717943798ee88907020443442438486120c5054b51802a001c0484b4f89aa35e25a3c30f109127fe24a8cda93fb0c3c59a4491892212224fdc9fd13fe15cc4fd420f841e2c72367c45b08aa1b3a33fc4a10cfd2d0e23b8baa966b028409c8de4848f091c5294b2d846e188a58ac23f10352b4e23b8bf6950f02946594a838592364c09a4a4f972e3242520c2fd1881286616f887294230434520827091f30bdc184830f11f1282629d83b8940f0b2c27a85e493cb319c32b8d0b06d526de1e483fe927f12546fe48f388ee0eda360c0d30b4d1a2e21583568cc711cc61943b388ee0eca330c309061e23ca125c2551b82092a27cc5f517c2189226bc0031a05120e5488245150d10660028ce086cb04444c880bb0abe0f4a16ec201147909fe07d8890846f08dc58a827f1d850ade09c848284ff09fc11b82e9042a212a13fc2e7046f2c542f78899046e0ad411b827f051e2cb42f782b7100e0b7446f82a50efe1e0458a889908ae114c36984e11ae20d942e184d3099a109c21488d5115210641d88b430b0a236a20cc5ef05ba0d942e18b1511320adc13f8237165a201c46f82a50efe1e0414786d309c235c426984c7099a0a2c21488a9084e23545a88007002a22dc20c8ae9136e024c07083388833153427688db0abe1e744614365846e09fc14585ef0efe08dc3c08b15113209fc2fa828f0da613846b88b2d056e201c16e88df054a114c6e08365119a106426b8a0686cb0a9407d85a114310b7611b827f0bde0adc403877f0f022c5444c8b2d0c4a0ae42158431051e233446a84e11ae234f42cc84f8846f09fc2f782b7100e2cb42fa8237110e08b416e842b021a233407d86c085bb17bc59682b70bea08dc443822d0cc6201c46f82dd11aa0d94423827f162a226433087d108522fe44544663900e221c14b810d170e2844466466182c60c2452742dd8bde221c58a8899165a38bc1b2884684ff17bc58a8899165a0c7c1908887108e09fc1b288de84ff17bc2f38b2d056e201c179861f0bea2c5444c831f046e221c190884704fe10c446a427f827208b414b8bdb18de1984331868b0d060b7413f8259040a2a0c0da8ad2856f17bc58a8899165a116c2b78847056e0c7c44383650872237a15bcb150bde226421c845b0ade211c59689e5127e0ada4f2c8df06ca221a49fc5ef162a22640b4845b0ade2cb449f843911be10b42e188cd0b421f444238a09061e279215bc2b71dd624fc14580ef036204d2596c5ef10e9052e187814a962b17bc74d42f985f220fa583c4d1099a0952577cd8b0a912b961eb838319e631ea264c14f01ae05da1b9c4c906e50dd61ba8cc295c70b8c42f4ac783ae3652547c6890ced2a062c085050ad129b624a84970acd29960358eb08177004c00c80ba883b107436c4a6180a213b407d8bbe94a335ec59b4a4b8686))) (q (q (ReplayFast.packedGroup 6 0x205467881349a930c446db4c3188aa30c26a3cbb310852d6e0c38d6d16b5205e2a9881695c30c8c5704c1b85620c8c5f88c951835350644980e91081103e0a0840e9a7f048442849378312061c12b412180a21b446338657024224da5d4c4951b611abe1a184670d5d04e609c8ba88287237c46187d11152050c4034d3d9a761fcc14a87f48a4702042914d3b85360a8443146af86b61aba656c35b1aca391c35d84230e4e32b2494c91d028624a268ec53319fe35f217cc5cb05f127be4478051014a25fc75b89ee9a0f13942c646a58d4a225266ecd0719b924f6276887a8a9f34742a7893c92df15ac4b742a5854a21da60bc5ed182d34a61f48ea8850b17341424d27888a054a49ec93d0ded34762a78e0e8bf3127c25085f89a2b1be42bd4d0b86222a1a547c8e10aaa2302154ca8f0551025e1d4809689e70acc2794d0996a204fa2cbcc6b0b2e2cfa4a3c33f128d20be0068d82876711dc41783b28b5316a41cd4a39899a3b5a4a1c3c91471078e18889428007000c0f14d0383ae07420f9c06f03e635ba67bc1f71add33ce1af840499df075c0484023808e008a672c3ab0c19338621584350c610eee22983ba8757114c684439f873e0eaa66acc27080533162868566996b0cd440846c180961b022cac2b30bc9144661b889880f3075c0e740698d8e144403c806880ab165411e402380460152654c4e3039525260288948993f0d7c1aa46d78a221b5a5c4cb890c8237a25c4c02b1711326e6998c1518fd025e07181fb012d1a166e98b328a9707b42a5457f8afe1a12648c7c306861f22646c7cd114a014440141a384fa068a352c6a5113531be052888e98db0bdc184887898770bdc61d4c498aa23122630c1c9109d317e05080ab0f8d20fe41e883b068620fa624c8dd0aa62312621c50b00f2026c0ea4b9d973a117261dc311113530de44b859d1121307e2a888088cbb01e432e4bff80a2319c32b8bfe83eb075c1144033806607d218dc31b1c1a13ea527c787125120c62d188311065148e29189ce93d7293c719464f93d6108c3274bff99aa2ffa492c5510aaa249260bc31114bd2fee2e6811517f5304e2e6829d0bbd0f9e08880b507ce27a25f8c101046203ca1bbc37709fd1e861f187a097bb2c2c6a689ca97b716645ecc5cd053a2d92361c5530d85290608a8a4097531e640558ba90cc9282623b8a08848b03446ab4181848a0602448c0a3112112c62ad85570abe04442584bd58e42155c2ad865f02222eb21cdc39b0c112ea635d8e248ddf0a9c37748ff8142029447f4a47948e19c230dcc6d193509ee2aa827b0c352e2e2aa871c968b0cfc60b4b1585ee0cca572cea516892aee5ea847e93f327e43164a5f8aaa09ec6f149f99a5a2cc24a7c04306f5252e2f78c12928f0f3408849178a0e151234cc69904e1240e2cc8a348a4f149c30448cf88ee354a457c46f15c91a6634c826e903b08dc62a40618562390c191815d02b202d408880608a5f14fc297481982ca30023cfc0b5103a2fba3cbc1c103661e56191828e86cb0cfc1b2478f88e2399a30ec4a10c391db66b480c08ed71c1412646c3814a084c06585790342013c52f463f85fa04aa30ec4a50ad1175605a8bb48b0702d46a044459ace02e400f4301860204aa212c553014a328a030c15d1d1a0aec0308bd70dfa04040fe85c1003e0a1c058c0b100990c2e23d85cd053e13b4604835b0e0e1e6c35a844484371e7c6338051186d04de2468c008147086c11188cb026e0c2c41f80a3115e109446684331992231c467847d88c6204a212c8c9014622bc28e846b026e10cc21b88c70fd62282185c21b0615106e694831397ba2cca185c137195210cc46380a3115e118c59886d916e22f441858c830b05086e21c8136828b359467f8d48826f051410d8167084a10bc4508e2f119e028c45785ed062204dc466843113f2175209bc0a3115e051410d8167084a38bc46787ff08d604dc45d83e31b3610c422a88cb17b221fc189829f10da2c545764137814622bc0a2821b02ce10bc4508e2f119e17b4188863f0f9211f41bf80a510321874662887f08361adc5ec81370d9918fe21885150bab232c3cb88ba884b051410d8e2f119210c42178c90843720fc10d82270f92051421785d51141086e464863f028a086c23887ff107e044c217842511421e5445d421b919a086c31fc7c9028a18fc21788a08c7f20fc2eac7ff029704e40a542b7939e07844da421d81ce037c4e54145918e028c45784630d860514466821d1992233c2f682b710fe37ec3c742b79992233c15c831d11e204344368311143a094c570421d828a233446380a3115e118c41f8bab17661b644678b710ba9051646380a3115e0adc0a2887f166618fc36c8c61119d051615b86c317521dac3b68145119e087446380a3115e2324369cc5f1665051618e8ee90466280436985f702890ade46387ff014622bc23186c3107e2ecc15b88cf10fe30ec62448f1863a2fc2474c451105f115c30546c3814622bc4638463193e23344658b330db22dc42ea8813119d17566648c83107e160e694887e8a370f643238dc916b10be655d8555014a23a20a2c2c317b60a3a051c9170866245c28d80a30d5a2322051c91702ce028c2188c8c8147233c28d838f028a245c71784330b0605bc3e482f911920fbc75788bb0182) (ReplayFast.packedGroup 6 0x27c430805310b20c5442685cf062e0a040de86148503215c2308c96813f014c42c828110a21eec18a884d184620d418481bd10ba027c09584390fe1027e0de885d00a6213c04f8cdb101d0c5618a805310b201cc42781bd10ba1d343a482e305be217c42584f30b6a2674293431580a6216424486d917a2216c3228315106a014c42c8073109e0c766288ae2862b1eec02989fd10b10a062d281bd80a6216418a884d00e6213c571805310b20c544268073050205dc0de8a2e862b014c42c87bb062a308c41a431580a62164140850710ae2cdc37286971dbe027a140c1bd10c20a0418e8835062a21345a98c0b149a0c8463082e30452197c42f431d8f76014c42c83151846213218ac1bd10c2014c42c87bb180227f441a41bd80a621640de884d00e638f442741bd97fa1ca45cc805309122162029c33b086221742138315037a12440298281063a1c545f3431d91ce214a18acad5109d027e427815f013d0a0642a83c310c20a043f8831d10b20c543dd80a509121b943268e2710a232ec15385a5886a217218ac7bb10b2122436c8b71109e01cc4268315106a0c84605809f813e141c30a431d85020f0c43088550f76029418e80c10b7216944ee4615885621722dcc32f02e2277218ece2f08e50a061e188610502014c18e8e2f0b710c7614088550f760294060833b109e05b44ee428190aa1eec42c831d050220d218ec85910aa1eec05283c310c210e442e831d091232ec36c8293053a19ec426879503420bdc6ae821287870f0c42a45e997a610843d243c387861eea220c43910b90f0e05285550786216422085e90c2a06f22f4c441083e342a1e1c3c316a9110622085e900a62e2c42c4705860a2e2c220843f150e107c5cd431d8f762154427815f0e0a2164039884d0b9a0c24385886119920c8442f8d6305ce32dc42586db085a0b045ab831d185204d2385c5ed1b0e2e6a382c1bd1c5e0be4430450790b21eec283842d02f116e6171884e8a0f057c03987f1109a2fe469f4491884e215a239c33b109d11b61538e52824311b4090433b85c6014a18ec0a3109d0ad615a8a9d03c229fa15ac1d903ce2b32152c4750b710a263828192835b12fc013418f9d8e22520b9cc8703a901ce15a807302e6320c0c782210fa611cc5aa418f831e0c446018cce831f0884039817319061204111870b0856028c2308b371766362c6a34073842a088c039818f0c92216a0c7c07302e60c7410a8d49031e332c5b94163863a0a2410a88f1035a3ba42d4823b17ca005400e813b16a22eb40e6818b0c0a141a039c173063a088c1448c83042a1204430878511ba058c1108da302be10e4216843708aa04f409d815911c2028c4558a8319e211842768e2b192a01cc02085170a422fdc45c416382e6320c40482a502c62f82152c173190623840b98c831012058c61582a514b1058e0b98c83042a21840e4831d02c61f4c145828f035606c417288770676056c04e818f0922079453f433b88aa0cec5b98267122119ae0ef8ab488e7334442442b985ca21da156c1e503be29fa0b9c2ad042a217c0b9831d04420ae411187951ac20724312866b12862b1215cc223055a286a0b9c221055a0ae4423848102e634ac73088e2857330b415684810442285a156c22108e60854197891b05d21d243a682b910b636e4173886110960ab460d809f101d306e0af8c1a85730ba410a832f057136e62398d7f0145246e23980a3042a0ba43dd891b106936de2ce85a310e511ce111842b08ca0854174885b10ba08843dd8b310dba10b43f8847310a614743f58d3f88522142239c473085234fa6d9c1eb1635030e26580c293273c044c94db18a3e1faa0f4ca3714e207a44cf4b4786222d1a194c329110536b621783fe99eb109c67a45ad88ea16b25d9c42b0f92320c3e5846117652c8e6358b2297671ee45d987d28e17211446988e10f9e1c2c5aa4da585e60ce26cac8dd11a231dc46c476d8142277205dce3501761db2684ce931a1235126c6c0f51c71286e6c688e2942f23543e889fd108d197632e81d4904f285c4138a1a9b2721c443b8873169a219a6a3cd4711b9362e36c8bd119a2362a6c2c7d31b0a1f3a6c6c64911b5362e62e88489b1336244684cdb8642336a56ccdb915b136163d98e650f7125965ea8608925b1544468492b930e25ec2058964923f22e446e851d11c51f8e49587e3126224b4659891e93a7273c2fe89d28e37172c2f4859d0e3636126c4c8bf1086395c3e64d8388d61802123c247146d360605d89e89af716d45c682c3037209da68ececf16611f662e687d8820b041468e4d778bb236043f543df87be272a6b8c4a3094e159c5cb4b8b814a2e2a6b1cba31ac605626b6c2c506462fc47344059816a0162256c42d014509c60c4849d030612b42df82709a9f13b46a74d6b832a09d26b3c2c704ed35961638e6c9ac33a746ca8d048afb17bc390860b0afa1792119c2330515356e4e689bb0bae274a68ec19904ed34262cc80f504ed1ede17487b6974b01b46844831881220c228dc51b179d0a1614f828493f32e9400142b98446213a0d6c2b90359146e4bc851a890f118c4fc43b9890e220a03bc47716f21b8c03b41cf8156347203bc1cf039a380403b83b9092e00146ad83569abf31744704211814a08426aec54d0c75354e6c8888299e3)) (q (ReplayFast.packedGroup 6 0x4c66483210ade09c45d1815903fa055c511845508b2355c22284031506209407a8549177626f418488868027002c21680a308c201cc5de88dd0f0622ac27685d90b32167440b88e30fd623140098517020231a46934013999201cc1648215090210e409a8169009e205421680a308c22cdc36c86db0dba2f445ab8c670026204c46e88ab09da27ac3f5836f1172145c1a08ad2802722145fe88e08017004c04a8475001602442e987710f0a01cc25d87548017007400587750eba004c04a84750032053a00ec42d0025006621484270e7a1d8462987708017004c0a784270016089c00c842d081d0066088833f001604641f387448017002c253801903a9002e10c809512f20074029800b003202544bc80930446004c213814f031610b40da873d02f21d741538a14812b1e0417187910eb902462138012803b126c07580948027004c25580d90936035c2df84a3027e1df410b84ff1baa2c92009c217022202441f18b970a9a034475780e101b2002c00e801900261df43b087650f0a098c72040d1825a1ab4068874084c7339c5db8a3a842f10bc048c0910eba035c475414f81b21df209fc0d701b2002c00e801900261e043be859d1c8102562c48b9681231dc410a805301c2088c048851f0ee902460488215094e126c06b82230a8a044419f8dbb027d024610a84a70936035c111854501c2014c0058019012a024423280d902220cf41da83d50efa1dd46d88760812b088c10a84a70936035c2a2801900160254070878d027f085402984a70032273c0ef81d1159903863c080d781c2053c09f80d90016007400c80130f0a1df472087450ee2035c0398c770ea9035e528872f01b21df43ae805f07e615345cb80d71689038609f80e11342053c6c040e188e2053c09f80d90866038439e87850efa143c3a2414f827e053c05182170f0a1dc403988e50ea9085e0a7821500a6044400584a7003a006424d801308e2059c6cd848f1c0a0f5c2a384c0829f04fc06c8111029e1dc428a872f085e1e143be875d0ec2172c17d8e2d0e4a1b441708053042e10cc39e421781b21df47798eb5186a1dd20a7c13f0016007400c80130f0a390423080d90efa3b6c3ae413f81b204fc0a7877d0ee21d7410b8c510eaa1e4c70e4217829e1dc409f801d0026002c00c8e41166e1b7c37d86d916e21d143ae80d90efa044419f8e3f17d2027439e836507a610dc3ba854d1c961d820dec2f30c45053e0888eaf01b210bc75385990bde002c00e801900261dd43be8e410ec23a5c3b2812d16c21c0c0bf413f8ed230641798cc91906002c00e8019002639043aa874508761dc2070c11107c623b4642875c81a30384068894681b30364110813e81b304fc08880d907b6251c06a8a6a81b306f42188771027e053c3ba876511fa2cdc36f86fb01b21c842a681cd8116058a06cc14f1ae2053c09f80d913d106f63ae813f0f020bbc0b1c21700a5053e218814f027e089c3ae414f921e053c3b8813f13220f9c0b18744829f04fc4c88784827f265c09f875d05c6053c088833d037a191c3c041bd837a102447e41bd8902053c21a890f039a1ce43e481bd01f6345c39841cd839a1d92114cee300a507360058013003a0064720890f0872002c009843500ca0cf44ca8051068625ea0b1c3071692382c39486190a9a2d1404e841d0911053e21c873d0e5e058c07a842b151a1d440a78d65027e1cbc0b1875d08562a343a885b511d5058e21c800b0026058c21a806482c704fc21c8163086205e20b1c439132a002c00e805112c610ac085414f845204fe21582150872002c00e849b0216058c0cf8d7b0936085411184a70a8a0854253801903a2002c048813f044636044f480530f0a0c444de814f1b31058e11184a7042a126c0b185450399058e21c800b003a042c09f82231b02128c10a805309560b2c0b18e39047a098a0e6c215001600640488280827f12ac257849b027e12c41b283210c4904fe088801d0032073466485ef027e23b43438eca839b07343118a01066a0b5a0e6c019042a07340058091094e126c2a28053067a0eac7658e5e85af08540298013003a00640058e050042129c24d83650a8a29c2142c21505d2014a140c4a7003207440c5426384861d42096c111067a0cfc09641ff9512076455741bd8e6a1f2439b8d450e65062e0ff818b00a503fe2308abb1661027e2da857c80c327dc2fe89f280a7018402982f70ca50186030822100a50186030847310b10186240884f00a6027c4308061023a122436c86db0dba1b4432b81bd10ba103c153883505c6217c07f8c51109903fe340847900a603143a58747022a049c2e68c5716720a146638283096a011c01282d905ae03fc203846112d21b34428862b06fa2fbc1c08854837b213c03084890dba195c36c8b71013e21840de884d17d20c7441a41bd909e2b5c0de884b05c6217c2da82c70af906f6215826280c3027c430884f0c6a1fc403084410fe101865718061106a122436c8b7100a62f042108e3f013a1b7c37d86e50d2e1b7463386db16ae10b442b83330156215432f885b086e21447438e4b10a615345da406180a610e4030843710ba213442885cd053a0b8c42f842d10ae11846a7885b18ca39cc42982c51d09027e695883500a6122436c8bd11caa15342aa855110aa216c05a8c0480a7) (ReplayFast.packedGroup 6 0x1cce10f8cf508de32141dc473185c622a2397cb2f0b591c8e12a8427021909c6138811880973a94025470b8b3a2daa2eac9870bfa260a2acc58f044d01a603483e30ab23af22c1c2e311bd1576028834319d225fa034c3e31d5e0f442ae8068876b25844ad840b12b901ae25783b4809701ac025801e852b0a5444244ef85c6211a259c30518f10a6614c887880cb12cc66e8064896701245b044ad8db22cca243c0ab090d097e54d8a2704be2c92139c273149910fe53f8a9f01e7081453b40b18a9a1aba056c81d10ed01ee25984db09dd0176256843f044a060c0568505095611dc2f785830ad22b1c270860b00f614a428380f30a0601740c181990162007a281c2e505c22192056c43f187e0ee4256407b815a01ea256c195095a0b9e5e38e9b05ce2262256c653087d0a5e69e87f710ca0a5c43c440d881a235221fc225002610fc2a685d5189112ae26882a4887f08942c1856b163a039c539440d85c6224a1dfc4bd0a050c5e16383170bc90c56598843f077d021e24f8385062901ee043813d00f50ee617082e911310ca646f82e3112d0c6655e89c303b62a52068cbb90819024e16e82c30c1d004e00e809100e6220c46e8093014603440098c3d108503461dc801d012201cc44180930146118446e831910e2034460788d88633007404888dd0652200a049c01d01220c6442180131006024c43888dd065301cc1944319803a024403988830902365418c843910050c6600e809100e6220c18c88dc8127237400e809100e6220c0498843085a0c64401409381260ee600e809111b6237403983b8812700740488013100601cc441811511ba034446c829f0126365a00ec01d112902561708162803b12b404a887105420a8c00e8802812b12b425588dd012a23641538803085a23242308eda812b12b414982e311b610e404a44ad895623741828da08957234446e84ad0955075e0eb8c5a83bb075c0ee42a583ae2e02029c2a500a5002e0058052813f075c04f44418882014a10ac21500a51c0e6b580528de7075c68c46e383ae33aa03bc1d700ed00ce0eb80328d9f075c5d3441d883a014a001c1d700051b360eb8e088b53075c2d4468383ae2e92329cc3900a5191e0eb8c9a8073075c01c46459d2a014a1f9c3f300a518d60eb89168c57313402946199336014a30ac70300a5181e0eb86068c23075c52b401783ae005a2e9c1d713f1173e0eb8b728b83075c49f45b983ae2d3a2d6c1d71add16ae6fa80528b4b075c5a8459783ae3802122c1d7048915f60eb8aee8adf1e8c029454983ae34921cdc1d7073505fe0eb817e81d7075c075454783ae31fa2a2c1d71af115060eb8e9c887b10f4029453f83ae39aa29ec1d71cdd14e60eb86e28a6f075c4894085810a014a297c1d71aad14b60eb89068a53075c6d7452783ae334a287c1d716f1141e0eb86f289ff075c5bd42c38586014a27cc52d00a507e60fc8052833f075c0cf41f783ee014a0fdc1fb00a5023e047805283db07b402941f183e2014a0f7c1ef00a502260448052832b0654029421f843e014a10cc21900a513de29c805289eb075c2a4409983ae0262279c53f00a5137e29e8052832f065c029419d833a014a25ac1d70a8912c65a18052895f150402944ad8862391446c445388a6014a046c08d00a512ae21988028123234411088dd012210cc401843111b2172c645884302ce30ac2178883191a2ff408a8093053e337a253c29b1481128e657801e8937232446584ed11411246172881a88e70ba4419423592ee077c4ac41fd842a07f2078c0f11c7208d2005c00b0b59114e0058b22888b002c6b6444180163b5221dc00b16b510760058596881f002c65441cb8016072a1f9c00b0a5d0f9e0058bbe8787002c5ac4381801614a21b2c00b140d0d8600584f8867f002c467405d8016017219ec00b06c10cee0058e88865b002c308432180161702042c00b01090c7600584de862f002c27a4315801633f2186c00b09ed0c260058d6885bb002c63542d9801616aa16bc00b17590b2e0058bf28593002c5a042c380162cfa00fc00b003d0b062348722857f07ac4e242b982a60cb20e8c18b043e0742141c1e703d6268a140cad1141e102c55e427385ba2972113c227135607ac54e422783ce089a131ca3703b22932113c1e5139d085e10a895483fb130402941698042299a0afc60902af14dc029411982320b7c3a7414f830a06241918290827f1b3c029412d8b12062a08cc759042a014c172874e8223125467640ff88a63222070c2150dc5036610a8e0081af10cc43740d180e608542da82c3171a16a40dc8a7c812b10ac464843111a2118446e809511a201cc6a9409580161dcc2da860908562324401843111a2179444a80ff1106267417080530a5a13d2049c30d022a173414f8bfd0e4a1a0c141822b17d621c46c7859901ea024c44a8d6b05c2014a049cd8f0b320c3408a85cd053e2ff43928683050608ac5f58871057e09ca048c01910e1004e21b815f087208540298013012223841748cc911bd02460098073012210e4442409197fa1ca45cc842d166e028a00ec43911b1006610a82e500a5004e25680130b961184760401380e6004c5fa8bbd1112237445586fd10ee0a646a784610959004e10a805300262fd415c401380161744039821500a6120421682c10146))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5a350c3670c5200a435042a984fa0aa40d1471981da042a010c0210e311cce6cc82148e5706dc1bd471b948a076451946ef9466079c53346e18dc207840f38a7a8dc32b040ec8a968cfb271c0ef8ac0855b05bc2c742838aba0ab410a867d05060cdc0f4467d842a03846e1455d8aba0852309c4cd0a911576110858e8ab302043e842ad84420ab228dc2270b2e0ad2156c2230ba2085428d85c1055a10bc73d42ad842a146c2c78223062639c4156431386260852156c2150a360a4c2c78d5b042a14e4156451b8ab20852180c471060112ee15b81eb03be2aca208c47108b90a0e14189b903ca2a2a18ac1e1139d0c4e15683079b7e26d2156c2ad0429026e28785410136287a180c5410c190bfe11182ef80d22192109c8210fc223dc494892e828b03142c740d7823e163a056c37f060602ac1898149028e10841e04069812a1ef4056883700d208dc36282e305c219945b888750df61b6406b88731c921fcc216886d166e21bc238843d0c1a1884491887081af1b145b886d9129621b459b843110dd01a605680d700d221c443b8837197e122206bc86f00d221c443b80d70fe610c4727887280d321dc056883700d234ac4374069815a20dc197811f03a210bc0348869018a219c3d0814510d501a60e8842f10ce047c43480ad106e0c1c43a8cad10d601a41f1842710da292c17f40ad862a21cc74f821310e202b4431832f05de21dc5fe87250da239f42cc830085df02b418a88730822218c2e68e9f05de21bc10988710232319419e8da907df367c2cc860905c2055a18ace9f05de21bc1098871015a218c08c832f085621b459b86d917a22ff418a887685df0bbc1098871015a0cbc21384310866316443685c3052e2e1c43a8db715ed0c565ea83018a06057a177c7bd05de02b443182fd042621c408c830110ee3a6c0ab86090b322f545ec887286030c54180886e862b02b443182fd06290bbe3de80ad10c60bf4177886f062b02b4431842f0866219c09587f285df0bbc43480ad10c62ccc37286971dbe11fc43984390fe50bbe1098871023e21bc177887518ca21dc180c0ad0976218a109c0ad10c6084c3f98301189e21ba180c31510d614543de8213015a1fcc43183ef07ba219c180812b10ee0bcc59643ef865e0a5c3f98aed037e10bc4bf805110cd0c562a982130fe602b44318431085e21cc1858866842710cc43780ad10c60bf470e8612834315442b58b04815b20740568871034221bc3248876834321dc17d80ad10e2146c0d0887718a23a6a0d0c2f7062a056404e80ad10e231742a887270e5619f434b82130342350c14740ad815a0fbc17c886e87df1574435870507de1ef22aec6e110ee0be42ae886e8dc308dc2af8d048abb0c1411287bd09020c5419780c509121b645e8855d013a1cfc7168613887221ca2aecda10fda0f6410c863710d10c561918877062a219c217886f0aba1ca45cc8b370dc11576716843510e515562b58b1c8a3715442f6816114921fcc153851a862b0c8c179835f062a21dc2aa82f98862109c21982f88aab10c46c9451b886221ca18ac32310ee17b4179886f0a3621ac2aa8de30e4e1ca435d8b990629146e19788770232122436c8bd11c5a3174439801305c22f1c0ab842b0c12146c4368599146a21a2298cc031bc5012e0c2804a810f125c04341db83b62e22125c23f04950a5615182948923124410a44ef88d21c6a082c2c5020912ce5b1811888db01e410a441d978604621fdc4df08390f0e624801286330c1454342f9885e047c17c83e300d20c643ff87fb0ff20d0c17fcbdd161601f474882fe86330be41f1842f023e0c6472288df119622d44538e731cb90c6617c83e3085e074408f831908da232c2ae88a68633047c23688b485f30c6421781d107861fe417c8804878710bc08f86ef116a305c4534319885e074408f889f117622b43fe88c10686014415389e50e4a38b217fcd330315074621881d084f70b8410c41d1823e184c13d8427063213bc0b2842f17ae07441e182ff05de087a0e8ce911a6635341a8849703a10f0e0b28a6286330fec213811f18b210bc739883f161509ee08f87c50f9e1cb42e584330f660a9c25987d108e210bc3e184270f9239cc68f83430f7a2b9c298827b0f8e0f8c03483c3087a182c2c78269063112ce21987b3054e12cc21387c88c271ccc73283070282109c21987ff023e1fec309832f1a2210bc73987f906860cac57d47338f9e0fbe170821e868f0b74306414391fe1f9405587d4823f1ccc39a811f023a0d1c0a184310f820fbc6c2473599ea1cd439bc32f07711cd61a38cf5043e1ce208fc11f043e10cc39b411f8866047c39a8cf505de201a39bc3470f65047e1a38cf5042a047c21987b68e6b10cc3fb46ad927601444154275821609d21a3c219068e1cd41f7c1670d5901961c1846f00c90d1e23783ef018a088c22341438d5a10cc3998143065e05c40a1843119ea160c39e8737028610bc7578cf5054e1d0445488c3014a0f141a3854d022a18ec443474185c6050a39ec1430e6633d439cc2e30fa11cde0a1843319ea34420a1c43319ea050c3fb8285100d050e0a187370e6610cc1f7842f1d5e1f044f7888a8e6f33d410a8e2f05d2211a0a1c737086633d42188eaf0e6610bc14281428e6f0504399843302e21ab239accf50771) (q (ReplayFast.packedGroup 6 0x19fc2e3852b09760bc44394003842a0084110816d01f6028c086833703ae1cfc0ff80990b1e000c5ae86d7007a32941e1876680070854110816d01f6059c051810d066e075c39f872303fe02642c7842f0066000c15a82a506b232943b3843112560a0405e8213041227da04cc227013212d20ffc33702da075c391833502ce03ec10a81190c122ebc16e81ff0a720854106824b926a19820ffc1d70c120cdc218821502da043439f839b11d2008424080910e460cd40b382210b4a000c04b81d304760a2c7318661079a07fc2b5824b1b561a7a0ebc167044208541b2858f0702075c30183a10d0610420ebc36507020854110858f08de18342f981d6870310c42e1434788e20d1a1b2c431167a085403c8312860f142c25a40fb884e03ec219810c81f70084240822301220d9418384d509a2132c10a8427092a088407d80a30b1e03e41c043b5842a028c30483b50b420bc21dac2150b1e028c29688730b3a15644e740fb876a0084240822301220d9418384d509a2182426582150a8e109c24b849518e210bc219856516d2028c07d88730b3a2474527893281f720c407d89fa876b0084240822301220d9418384d509a2182426582150a8e109c24b84950442059c0b680a30906163c638842f0aca00cc1da4483842a0c1c21380a302da059c0108481044602441b284d509a218242658547092e125411081b7066e0e04638842f0aca0ed65b487e91256084c41885a30b422522109c70b04250e063048381076a24bc3ef852312410ed62418d5a8703182417885a109762e7c5b442f185e2237a1b2c30709aa126424b811906c90c1e33583b50e9219ac2668207084e046424a8499070214ec21983b5021a19cc58380a302ce10bc01084810122125c11082150ace3294109854f0b3a0c1c5954673866e0ed633584cd084e10cc1da80f90e450ed608c8495093219ac1c0820708de1334262853b091e08541da843110e6206c3a6454f842624c43ef89270a9e23d2335c497042a075c11382148c7b0b8444b46318cfa07ac6de4623927a220a2d4cee50c1114ae0dc8ef887030e0410343178a5616a42da83168c3f25fc57c836715f917de2178630896f07542b68db4804712dc011447385ee11ca2d6c9c7138a15cc4e441e385ee078a2d3c00f0b4e0b6a2bec02906ce011c3398390813f058c11082c7013e0ee22aec3d700ca25fa14cc6971dbd0a5614a8299112d149e17f88708a4307443e944f186222512239c3111059008e1b384db004613c2236c367163111a630a84af0755103e2178c71084e352a1b1cb3d0b8a2a141b143b5875213d21bbc469184100d601a894e863f00ec37942cb8b2210b42e242838f8202044464237953207944e541d783ae0ad20fec03b0b5a05fc50241a99606078455c416f8cd6356a0a1caf303d626ea04cc50b1b8501ee28b8d0680df19e434686750d3a0d9c314852100f5008e1b386e90dd61a7431e86290102008a010cc73004100e603780988043008401c816f0bba081c0a140398042125c23680390352188c11b819b056a08520d4c021066a00e40a1c49708da07f2061c2b703c22b2201cc2150a7200842688207084e11bc29d84331c5e10c401c8207042a16941d086831d7e117473c82368073081c237811f004214ec2688497092a085439e83350c4a15a41eb857c80430084004801b083a10cc213810a8043088c10a802108e2399c60c82070a720cd465083a90072267a05dc80d0f6500e677e8214804300e42078215007206dc21784330ec206a47178431018600842fa861f05060c2419c816f017616b421382150c6216fc0518ab70596050c1da8473063e275409189e2863f11cc0f0891085970adc0f08280856f2d2c156cb290bae2c82010c0210072085423787610352188c19a85dd042a1cbc3994283804200e410a81a90506187c1dd848d06710a0e21786210756109c31840398ec208540d48039031506a625a82a50bee188201cc021085e11bc2198761042a00e419a848f07520ad201cc2150c46189419c85f505960c740b784e100660712010c761042a081c2178433084e0adc0c58021055a0ce2010c207050615743b0818b042a10c419a831f0352123c2c7803908a236ec06e8e290042187440f85c50e4506a607183ff0d9a149c2b181a906ee07122aec761042a32d431242b78ec2157415b47618dc6085215bc2b7081f06e40d5840e856f10c421780c3040e085415b84bb1c5e1d9477d8761066a123431185f5061202ec0a189888ecb08540b78d98856f08540db8427040e10c44ff85290596188c19a8221056d1d8610a8ac7040e366215bc13500423bfc15b475d81c6163a3aac7390f811d461bf80ab1a010f1e35d83c68e9f0b8c17482150f811d1e06f81f48b7316e40fb454984a60bba106c20d14f207943a7420d83be1d3a103c747066a081c10a855d01c2077c6e18ab909a203ac0d58acf041a2a8a241c4830f79081e1118206860f249443b42078e8e0cd410a83070a9203842ae89b513a2081c4df474f935e07644d24307842a1344070855d060d15662ac88b68497092c13b88728e9b356c0f2874b95222a842eb8a9a8e930cdc51c474781c208542ae87408e8b3bf44cc47419dfa267a39fc27704aa0bfa39ec99304291b3e17489048afb1b3c2828a81070615f239ac9010fce) (ReplayFast.packedGroup 6 0x175c56840f3809608540d58199147a29340ef8203133e05fc4ee40a3866e098a017c56b09c5004605180ed031600443a3802e81db004429a82b4814700440518dc2809700446e1804b0022028e1d481d880970ad4008402f9022004200ec2c10e4100462578609027e194c00e8011031602341c785fb009600bc20782d3042a29fc5078acd097e064c33886330a4a140456780ed060e056c07d404b943a2a4c55c80a31605007625786530096047c0c58609081e10bc00884271a96085400e838f0ad6062c2fd8103020e03cc08780bd0366081450640f3953a15cc54d81b301e5043e051820913e61b041028aaa820f2a7c59380a31455040e0838ace80970044257818b011a08541c785fb009605e45268a03146e028c538404b842a194c2578327043211dc30685f30576012c0d9828703620612025c011042a194c2578327057610740c5802f0432004c304813f08ee1834025805b0386110421c8ca705de0b2c53680bd04b210fa025c41d0be2071409a8ce3063a137469a402f895e194c008838f0bf600bc2b5858501d900be257818b02060e9c008808f011a0e3c2fd810f025e0824102818b034600bc21f804b13bd00be017815483472aac02589f282ab0934378866d0f5904be1d384af071e17ec5888a9f164e28ac14483be821f2b3c257818b074e00441c785fb020f29fc5078abd159a064c25e8501148d040e2578011071e17ec076cac515322c6c51280a38ed6064a008c011095e062c076808f0205004600880ed095e062c0518653020d04263768890820f085409f808f0212099c135808902620c840aa4011895e00443044103821e10b45c74011895e062c076808f0212075c257818b011e03b4084810700221104081808908ee09ac2da85bb0b5e099c21b805b064204bc5b781c509c2114a097c4af042a062c0468177034633545328177064a09ca083c4af031602340818c65042a05dc257860906562e5412b4011895e062c08180ed0ede046400880f5011e02240978107014616643768e40825f023c25781090c11040e257818b01da109c2198ebe81db12bc0c5810301da103c30440ed84960834076801b0206021c10a811f095e1e3c077818b011a10c4097821b055e0804315421b823e007408682ef048e06fc0e08d2905be1f043fb88971136222c10d888e825f03bc097424b841a0854081811f095e1e3c077818b011a0c9c5728171025f040409782478ad60f0c3d482ee841b12bc0c5808d0b4e040c3c7821501de0832081c6530205068e47c832514b5040e07680ef003612bc0c5808d042a11dc1a2808707020864077860d0c1216440818a23064e068c0d881bf0519068e12381a30309091e157824705dd06163048013038a06140d382ef0ace0e443ee4103802603bc12581790202040c17785c50fba131c53683918f5215cc54d825115e10e06257818b011a03bc1a28215070204c40bc438181de03b400d8087095e062c047821514460c9c15e828d034e0b5c21c8365885628421a2c21502ee08361958256821304240854201851a06160c281a70675068e0d9828c830316642de86ed1195015e02b8a0f0356283410189d70402287426e8a0280af1b5c0f6898d03d638c45144029842a06e40d581b50046050c0d1834503d6260c5878b21155608340148367008e14a435080571452020431c81810afa2b7c13c84fe868b270c4e789cd12b226b425e83670052011c26d8344834708541b281eb138627344ac89ad008e01bc4cf81a3066a26fa1b2c983041a048c2948a2880470854103838f0a7208d44da8abd156a2a8c19f8629008e008c34d86a116fa0a7c1c843639386077c55e433f9592077c4e640b1823e088c1b18eaf067e10bc3c787c30a2e1f1439687c7067a1c8405887c886c714843e0433f8e72088c3e0431599fe32f2015c02b09710c1e2c28aa685e30d7c69b42cf8ca210a469942c18bba11c45d78c0d0c26399a156c74f0fa217bc3e587b305be01a460a87c9055a34e43dc42ad8bde0cbc0bc87cb05c218543e287b318021d4c3df41d18f9a1ce40e887d30862047c3e287b3053609e4396832f065a10bc19e8e73059e324457342a585be0bba0ecca9903b22b12145c281159a07ac4da428183be0c52125c12f02f1084e1b38ac8841b260c5878b21139e2aac156802283ff34b424441d7885a043a0d0c0e70981067e1c786a081f705dc52640f9911a225c45e8890817b28a45158573144d028e25786088133128424c82dd096102464f684dd14d100662668306800710c400c85270006008404c8ca1085e024410383d710d621cc43b878710cd024604886088133000c21380a3003200844398527042a21d443b851f09de0b041498da48123109c07d81190b8617142508346806711bc2474003884e05b40b380fb0042088410a8481014604340018547033e085c111809103722e8405e852b013200cc3b383c3079e081c1da8b688133000c0b6810d01f6085405e852b066a067c2a280210902088c04880f9000e151c0b38221023202641cd842f067e0ecc11d882707ae1f8c12581a0817b008411080fb042a000c0cf816702da04345d081ab066a1204111809101f20e0404c842f08620a3c5b08b6d0ad6209c3f186611b55026623880fb042a081c304843106c500ce01080fb042a03e42a282a50372))) (q (ReplayFast.packedGroup 6 0x31443c78433110a145c402809f0f9e05942ee85150e42109c45a88c10a9a1abc465409f9d4e1664081865505c228645ab86530b7a22d474988ca810b01cc21888d518a20bdc44080850f9604ac21c8800810b027c0174011810a237c017807318a20bdc2f780bb05c2065400840bb8ef2319419e88b51196028651a85990b510046001888500e623640508489116a1b6436d8da100221ad45ab8293053601dc4028163096210b43e781811196109407a84610d32230407886868143118c59886e50d2e1b6c5ab847f18c62014149842d1a12232a042c003090201cc05d843901421dfc403888705ee0c8c0bc84891b421b9414982a10c9a34343ca82ef05c206940ca82330462041c097807d0e3e02143e8412f834e0c8c039818b07e61e5c0b181b11bc21014267861e820f10ec00284b68143000c2158c510e42028443f87f5110631b42a684611a3a368427282931a1e34ea05dc43900060bd413c8107017604bc149829b052e200c2da8e230bca145c2728d72825f000c2f782f505be0bbc2da860b08be16da083c2f5014202ee59a88068143041c060407382aa01cc0b380a10ba20b8c05d40a1914e0554398815502ce1d7c0b6833d114204bc41d8c5110f60a742e68c65113a119c05082df0a4e0cb41f788a282ff1b540af417981820c8c159830c825f0284452817902aa04bc451816d18ca197c44f80ad113904be0b680a102aa10cc3af84270ff222841718413025d05b603988aa82cf0284452412f8a4e0cb445440a18142228c0aa816710f60bf470e88a7025e1cc20b3c167107601cc4558323183205e20b3c0a102da1f0c4fe88a28143059c0aa8073115605b43e180a102fe22a42f784711cce188428b854d167638fa0b3c83b02aa01cc4558431114e0bdc0bf88a91d4e31442cc8bd910f504be0aa8073115604bc41d8c5110f610c4451894b11422cdc3728697087211fc3fc412f80e6055445584311146252c4508b370db22dc45f4818480e704bc0aa8e450ff201cc21988a2825f01cc0b388a280e719240aa8481025e229c452815500e605e20c2c4390ff105fe171815482fb000c19341798e6205520b6c09502a9059e21888a682ab000c445412f825e228c17d87b508c210b4450412f9c8a1fe205dc75f115222ac45382e10175043e00181f48217000c0bc410785c208a2081c1150cb103f6001889881d3000c44a40d985b21792061c0c304b6096451640c39542097450540c185fe046405e82e5017502f600182e68177055c4b240a38006014435686af105101e60ca8d6680e70b8416f822905fd017e001888c80ab0d9413b404781ce264a017c0030549008e001814100463ae401780030026017c3e984890db22dc407488e305ee02847248ac3029220242218423086e35dc455402f80060504011c16302ed008602386a08037000c0c18187002100262f781890012006c0c181190ef210e42da8c1504e900662b085630675000e1108003066e006401082150a72165c0f440198042000c05182148007000c0108215056a08542cb802f0007008410a820700e6008c0018433023e01e402a850b0032340c13b8427156d01e61038021020e0852039c023040e00840e9804b042a000c2198431084e39e42d28ebe80ab0084189402f842a00841134029856e2d2c02a85d701850086011802100e60cd4014822300760854297858f08de1cbc0fe810e8053008c01480210446085421381b9036e17dc237809b00060664145819b0c6a10cc38c80788053109c2fb81b7005e071c014402f80e60cd410387328043000c0cd8073066a06d40d58223037200840c18215194210bc0178207068e182440584e30a0e26dc07e82b8805f040c1eb802e804300840114073842a008c248800300420ce40cd8199037206dc11181ab002602ec0398ac70a72026c142830108de122c2ac85ac80e702ec011833902ce085403980c1085e02f4103828a817b11bc1eb8383084e2092039c0bb042a0a2c01180210672059c10a8207017a329406c807313ce0a1439a40d98046000c0c184e3020502f65b0856a8177008c19c816702da00840c1821501b209142d2858f08de1cbc087842705ba042c05d83a916be00ba05dc0230672109c21780210026059c0b68215115e15ac05e8b4b078626144fa81230175043e011802100260a142fc8cc5194a1cd44a689f481c307ac5874079836a06ac10a8029038e077c140823506c60cfc4d689bb131a081c0238123033d01ce188830f0d9d01560f08ad0804708540e4807300aa06ac5518023042a0a2c01d817f13c2082c0d48335098101ce02a80d9042e085456381c7030601e404d81990336088c0db849f08be00a41428dd111b6235403988870e1a072c47140558046146c10a4023840e085401180e1050a2354039822100aa370c0db823501e616241d284ab11b60d8c0878915118608540e48553159d043e6e188a903720d9c19f40f3958a077c4e5405587520ebc2d281d915b6015439740238922081c10a810f035606dc0dc80f30a8e04a40e48022821f085410381078a72012a079c21508ee173c079410388ee0b7408185af0c15040e16e82c9185d03ce02581b7035606e40798335020e2ae4248832f047e2ad45648aa312ee136c13e8047020605f2083c1c90429040e33b82a90d122444155826d01f7) (q (ReplayFast.packedGroup 6 0xfa409540a1814a1f3c00e80a10165029603d801d07ee04aa048ca8f11c217a4226815480f7040c00e807b11b210cc40281130176048203dc07b0a9a040c00e83030156047c45a862d0d7e19a468d8433100901ee03d88d90206154c00e83030156024203dc01d0156047c45a842706fe232c233842f00e60d6c71283430d6e1ae43588c67072601ec1b4401d820600741de8a8f0a9a1c842c1401d908a00740af80a502da2362052c0a511a605941f680c111690596081857102ce234c1de87cf080211dc3828e5b02ca23820b6c0a511a60fe41f587cf0f1222d20afc01d02060ef40af88d90aaa160c469816d116a03043c487ce818303040b1416d88ee396c0b2c6f50a2e399a0afc16502ce040c3bc8b1d05c228642ad85570676057a0b3c8df05c6040a0b2c103108a007405288d311c20c140b381651ca9059e2308429119505963948b991662234a052c8d3020601cc04288e1060a14c46ec8488803b040c422801d014a10bc04282f911c102960528165077a04444b640a5877a040c3e780a5085e0214081856b11c20c14048c09115fd007600e816d0f9e0294651862d00e60fa445a401d908a05e41fa801d023e059c03941798d761c9c35a86f70206211446c816d0f9e05e41f48073010a0d6c47083190dea1e9c2f38517185e237a0bcc7cf11b222d40528e4d11be1aec39386b50dee1bd428b878f1abd05b6081884507ee0fc4039808502cf22d460b88e082ab02ac2f484fb06361124332841f078d053619d8608826f0f54535412b839e01ca032c3d7018a01cc0328d30824310bc0394111885e0022081c003112d03c610e8a6b01c6267a060c685011502ee18a853281431afc33486c4802306541734009800601cc00480110862021400e88951132225c27680a10fee02ec4478cb30aa61f04185816510f23bb4213813719f618740888c370b7e2c5a05dc003010a02843fb801100e614543e080510176157444640bb8006021400e889500e61f0405087f7001222640088431112e13b428e87150af6224409086f8814310cc008408585c602840428011001201cc4438433100e02ec40c87d0817702ec46d82f71de502ee757863b0866230c2a683c5100d028600482e30142021417a8073002202ec46d80c10fa23bcc75540c180e613b446684070a2a230c23d835b0f363aaa05dc00300120ee417182f5002201cc05d821f016102ee0958eaa8143109c00840779a12224202ec0031d660172008c011003b002400183b904310046001800900e6007404282e3081a236c2768011110e18ec2a68ecf0911017643c829f0fed0076001800901fa0ba400e81630f8100760018073001203f400e840d01d232dc36f86fb0db21ad45e582e7018a109404f805d184e0f4202ec0030a9a15842b18e4b0af2225c27282c701b1007600180e9003a02d43e0809d001201cc02e8517000601dc07e405d800603a400e80b50f82027400480fd00e6017403bc40d08ca32dc3f586e5112e193471384390fed0176001801d001201742068003001203f405a87c1013a01cc65b86e50c9a389c3fb8003001203f423280e900e617f421c88970c761c042ec405d8006007405a810f0f82027400480fd0d8e10341738cb7032a1b940c5864d180d0076001809d001203f40748073013e172435a86d9196e1032008c5cd01e1002600180a10bde01cc62a8009085611d460a805d05de1c4c16f800310f203a444b822d09da2b72004c003014200742fd80770022002405d814d00bd02ee039838f1ce610140518b0a80ef000c2f78c550142007403985d100ee030427686230936234414e81031ce622cc1a18489146a351457386d90b320b840c780f5058a1a04381822b0175040e2f78c2f05c212ba060c5d100ba01cc17086531ce62c3474c8c130e222e640608bab116103061a18489118d01de05085d100ba17bc03980e909da030461784af00ee072456440c180e639cc02f8b0d01470d0c448405d8bde338c7414009800617bc2fd8011003a225c31080a10a9a01740518009016a058c2f786210ac2158c16b88e907ce1b8c54283cd09a21d746e1405d800617bc329805d00ee012a051c003013e01cc739805f07fa1e7472e8940803b000c21880c1112e17bc0518165003a058a051c0030182109c44880a100e61f040838103014605360fa865281471e3c28b8471086617bc03983ff091e3064390814d0a9a1174051838d105e25fa083c0030eb1040e00187c1086607d44488ea70f1e13343298721061216bc00187f7111a225453088648183109c0018c51014210c40428c6d086611c41c580c1054a101c753878f0bde0284218808508e20e2c2198c5100e63acc2cc810709da188c40185cd1cfa04543838711183a196c45f81030a2a0742083caf11886098456482d515b9030603988c910fe126c3ff895312a21e6c779835b0f92145445d40a18bde01cc0508c59087a0b84001878f0a2e3a9c2cc85ef087a041c632828311221acc44640a1800617ec0508011112e345c06040a18142041e2f78c1502320cf2050c10718a231940398da902aa0284448887f05c2173414e874302bd05560838c5118ca017c43e82e10b9a0a740bf412f92061822083c00304f6224a078c29d121102ee759880317f6220a04fc003111d0216171801180e6004404288df11a6) (ReplayFast.packedGroup 6 0x44403480950a2a0f94423803317be22dc37b81cc8283211c5e4800082230504471811111aa236c07e8305086200045a681208283044446a80fd0282211c2178084828310c400080fd1c923aaa09bc3dd00e5044608884890db22dc450d80090d8a211a088c095026e03f445b8437100e044459986e50d2e03f419982f701f904461538435000102a60b58068812b025421c8110812b044404a88e301fa0004054884702c238f446a40a982ba01a404a88e30002172c05486e7118502a607e809511c605740a081130002072c03980a91316236a0aec09511c604440b5815d11aa211c2168df71199072e21b8110812b044404a8847039603f204ac0fd012a050408884330225073e21c8000839710dc042411181fa201c088888705fa072c59a88d48397044444384310002173440381cb01fa0bf408a829b14823b7c4858b6504561a440b785990cae384c38141cb85c203f2088c1110216072604a80fc822303f408884310002201c15382f70392211c57082af1d35044608888db100e03f44718e4f0325044607e80a9023e230c45b811111c610bc2f682fb14be01ca088c111108e07260a08103100e03f461282a7032506c604e8636835310dc03941a5921a25c20d1c2c704dd067e2768000833725f45844181886a01ca06bc589021d011e02389a681630b6c251406d86ce01ca034c0d700d21f4c17d806d016205e421880010b9610cc3d982a7030101a6396806d016205e4218800105c60b8416f87d10ca601a460c8ea70f1e1f142dd85af05e6166428b872106121f1c7288c5f0f722f6462887be832710c400040ad89da0482036c0ad00d9060606b861b0fa502b606b802f032602b43e581810f921f4c0cd8c331afe05e20cdc0ad01ae1f2c0c087c908c21f4c76d8000832702b406b87c50f9606043e484610fa617b417d8b371b221ed436c86dd0f7e00045e88c670b6a185c20f843500e6311c2728594830302b406b87d30bda0bec0c086d917a233342158000830312243e540ad8302035c0c981130f721f2c0cd8439135231942f786210f8a157c05687c683371f2c0c981130f7205e421b84890db22dc40cd8bed0f7d066e039843909121b7463386d10db62d5c36c8b71000226a427685ef085a1f24230819b00d20ac44f58bc10f8a0b842118c410961066e1518ea2832701b42f78c5503021f2c21c80d70f7e063e3338000830b0a643724181855a035a0bfc78f0a2e0ccc34987210df615342bb417981f21f320bbc59901ea08ac38140f9812a03a205dc8db05c603a2054c0bb0152146c10c40bb843208941f180a9037202ec08f831f0b1a152c1454003800603e20bac003052905c60018c6e82df000c177416d8006111a0b3c0030a050596001851082bf000c2064157800607720aac0031a81052600186a4828f000c61b4139800631b2095c0031795048e001827e822f000c2644113800605da081c00302e903ee001817081df000c44940db800621e206bc0030f810356001875a81a3000c3ab40cf800620e205dc00307c602a410c83cd00320ee2054c58700063abc1f1811f015210bc03984271d2216041e880bb09ba30ec30f40c1800630ea05dcead091d02a605480bb043100460018010817706dc2c083e307a22e4c6e140b380061fda054c3e30152033c06d8e59091d02a606b81fa8137295458f406d80061d52014c029013600f403680a8813702cc0148455013502ce29a80ab80060ee2054c22519dd00a600180290a6a0ee2053cd5b03be05bc07d833e8053029c01483a30137026c14540a7800600a41dd8bcf0771015e21a868a8053089405381f3014e33841d681b50372015c014800080af029c0dc81b519c2151c1cf83ad074e047c1a085990a521644132841516ce352c63284370b1a06ac0da828d00060c9c0da8b4b00ae06a40f18473066213c4068812319b224e2053c3ad007a2d7415a40a1825a269a048c00300be0d0c51a85990c12145c0ab8283072d01ee001889a807f000c52c803f146e0944177403f8006152400181191406135c20c803f003e03bc529824105dd01960ca82af04ed00761bd80728033114422b860c800301ec3e78019100a000400e88c1012210bc0324091800210bc0008019100a01ec3e7807300a20244050848d12fd028600088b500e6109c4658cc31cba000403d87cf00e61234048c8b5003220140008a6b084e39d446583751b8901ee000842f00060074460800100e60f9421388cb00f622d41a18b0b1ce60ca203dc01d118200041f283830bba03541e6406380c601ca00cc4330003234c00e88c102061dec3bb82f702ce006442282e105be01ec4658b370db21b745b88c670d8a35f46ff8bc10f9e029c05488050842045c2d58437116a01cc1a18d4506d60094000407b82060bdc2168e191009006603d88d911a6006432488e08033000c08188d3143218f400e88c10ef200242f780910dbe1bec00c88b5014218ec4428753086e2012050c07b11b2007446087790a9a158c2b08577067618ba00cc5ef122a006425840919666185445a407b800618f410c401d82060ef400e807b11a6029446c80a10121029618180ab0aa61b2c0a48799028e108422583c08143040c03d88d3003a02b445a8c650b0501ee081801d00f6028446c83f5023e01cc09c88b4814301ec00e80a1116a)))) (q (q (ReplayFast.packedGroup 6 0xf240ac41638cb61aac1b640e9823e004a05dc0d70c1101be26980a080db0864009c01301d205e405d88d100de01b440180fb1802313c441406d839e01bc00980bb02c60c8c31d8c55103a14342fa8bf100e201b40d3856882c702ec46880e9110610b44648185166d02ee0098431000203a403782f7017631447538bdb110501be074806f02c30b8c01940c5818a093a0aec0c519e5029e06280a68227031420040bf818a02fa085c0c5022503ee062810a8127031407d4069812601a2046c08d00d1053e1f8806882870f9403440e781ce01a2071c0e300d105060b18068816b02d4034413f88d6344a09ac01707f504a623b8ce48223118c63e40878952021a087c1bd168d03f606b84168133005c04c40f9802e11a2035c01700d503ce00b861881e3035c47940ed802e0b0a075c017027d039606b8c2e81c3005c05540df802e13d2029c01700a5037600b84f881af005c25740d3802e137a053c35f080502961af835081430d7c1ab409786be0d4a039c3d500e502561a5807281270f84039409186e201ca045c37900e5021621480728103053c222406f81d2210c00b806f0c1212bc07c817900263a9c390811314d615fc3b6406f8026166416f85270b5e16ec2da806f11a203e43b9847102da005c3298721061236b2037c5ef182a005c32980011b522cc436d86dd16ae1b4473e88830c42153403783090312060c3d582af0d3101be2408179018a3622010c02112fd002619186250ac61584004879f002e267419d82c318d201bc691407180120c8c600879f00df10dc085406d851e0a44158823a80b317ec0af404789fa01ca021c7151d2e3b84019403f802e194a01dc3e900e500e600b80928017005c0054035954a2ac41028aea8053259c1b38a3080432c641b38b0a8037260c1b38b0e802f008400b82250036060c0dc81ab006a163c67b8535005201c41d885850c122f3c26a84e305b900d601a80f3006a005c2c4828a806b005c0108541006a162430640358a82143c00d8021006a183c47984d50072151c02185bd16e900e60dc8081036e01b402c807303d6066a01ac017044a006c0db897f0a8206e429a8b930c8e022a00dc017044a00842e780ed0b1e028200bc10f002e011c00d80850c61006e00b80470341005e0238017009606e400d8017021e011c02581b707da0dec1d680f28037043c0398035008e005c00d80f900720c5c00084ed067e025c58c4039808e00e400b4035808e005c02581b7037204a42a3803500e601bc01d8047002e012c0db81b50a7a04d401f4035808e005c02581b90a7e00d41f6810e8077039c087401782ce02540cc809509a2008429b85c105ba00ec0db8091085e10c400081b9008e005c039835500de0ffc07c80e709da1f6a048c09509a206e401085370b820b7401d81b7008e005c048807307fa0d5403740918042025429b85c109a20b7401d8047002e0244200806d0d7a10b40858744812302540db81b901220b3c1bd4091812a008429b85c109a20b7401d8047012100ee01d8606812b011c6e1809703b1022e034806d00b201cc063895e81030afc5894017802e011e2a080210a72183200bc10f008e034c0718b5f021e011c07185d30c22005c040803b1c22007a040c047021e038c06f871a808f043c04081b9008d02066e1810f01e603941f0807301ce0f6c32881a480df01bc02c81df12e901be4e281df157d00e60dc804a804300e403e806f044e01bc045803908e211d423b8d33036e07ac04a80e700d2042c04081b9035604745908aab01c200844c14095807207ac538806f811601bc2c480e5021d01be01c81e5011601f40378dc312e62e4c4ef80c700d2039c4d9406f8372134401c8605011601f423b85890f5e01ba048c0e70e8101be0da806e811700e403e8477011608dc07984d103562e4c075820e811736cc01c406d83721caa01cc47700da11d401c80731a9a1d74585808b03b206e40db846d12fd022e0e98b1b1cbe079c6eb8a98810b037c0b4403980da11dc2c78475044a038c06e803906b20dec0dc84c50f5e076201cc58f01ba038c06f803906f606e437740398b1e038c699803d00721b82036c0f100d201b4238847508ee117c228889100be03bc59b86db0dbe1ac437d808501d2022c1ef81710c6d022e036845108be11dc23880f101de11d44488b370db61ac436f86fb010a03a40488072810b03bc02f806901160e642a6837f013e06c41e9406d88ee03c42c7806d01ae272a037c52b014e0002036c47701e2163c11380f108ee163c23a8d33036a06dc0d581b912b20bac0b784770b1e270c4e689cf1c46050c4d6800100de136c14e8dee80b327044ab89c506f601b2019c0fd04f6025446d80331186016466088e280b3025402c88471802221c052800101fa016442380851dbe1a5421788d4814b03f402c8847012a10c446a8c01110e0bf459a8439100d016601988c311b603f402c8431014a235202cc03311860724034805911aa122448c86d880b3000401988c301fa0724034830301fa32743478333054e3aaa019c11100d2016401988d480b3025407e851508620502019c033022201a402c884709121b645b880fd02ba2fa4403415d81fa02545e481ce80b3025407e8059010900ce088806911b60254471803311aa1b4c45b83db14d500ce47188db0aa2) (q (ReplayFast.packedGroup 6 0x424077400f80ea012407d800f022e01ac31283610792029c0d4400f81c201d402480fb001e03cc10c80c281e701cc1ec801309da073a007c00f07b2004c02480e1000e03e4019815f08ca35cc68e85170a9a038e1d58620801f01d402480e1000e03e401980c30b16003c4f840c3814e02360d480fa80931234024803b00ea01441eb811f002603fc03a40498092047c00983d7007601d407184e5018602340b08c99013d03c6171806e8187047c1eb80c281c7012408f8013007605e44b540c3878625ba024c0490a2e013c08f801307ae00ec03a84330862000427686a70af6027c3fe86ff054e058a024c0e1000e03e401d8075038611bc07080071ab2047c1eb80330092003c009817913e102ee0338118814b259c4ec80c7131d02865378a37149a267c27581da812f01d41c780bb012e13ac0ed89c306ce256204bcabd042625da048c2c7017901d6070814080e3005c39b4007800e0242037c553013d01862e180c280830bdc077403d820e1dbc49b82f31b4100de2ea89d3018e018200ac5050711001e00380e7000e02940788037007a0864050849d012e125c24a806f01f60d040208015013101060538105074e062c75e8d34807b03c401e83a3074a010401b80a5000e03ec1a08219002610e400080e309da16646a881290e4a1b740968489029d00f6052821902b900de00380a5085a03ea007c2e302e1001e10c803700ea003c6f8800f020a001c000801309da05ac05280f106820e8c0a080a7007a01c41b7805101c62004216806e80e303bc00980010d46319c3548bd10df21c3c0a78579182600cc440815500e224b446b403d820a000400984ed01c60d042cc80f31aa200cc36e8cb6801f001c000801309da05ac05280f1068200f41d2834d01c616640948d510dba04b4007848901de050437e8801054e193a0a7c0ef1cce38b446b412d8002004c2768d510dba00cc65b85ff17c6231a071c001002613b430480330186323c0b781c104ed00f6052814e806f01d405280f101c600f40c5812d006d001e03a80f1000e038c01e812d0305038e082818b01c60e9c6f64183800e0294078803d031600de1d2814e800f01d401b8007030500de10c8189006e01d40b580a501e205040ae83a3073a0d3c1a681f103aa15b425285130332066c16381a31c7209e40cf8b85146e29c44b88a3d035a29ca0cfc627018229720cdc00f0b8d066603c816f173a09220c4c0750307075424b842b014101d60a08219000a041400680a501e205741d3818b00ea031600980c50386060a062c183018a10e40c2cdcf0001060e4ee8971018e267a0b5c041020a0bc407a80a506820504304803302be0b8c65b8cb10dba22445ff842d0165053e0ae8140820b133c0b540eb8016158c39040bb939a27c40638980814b03ac05d84cf01ae0292079c4d300de327c2de800e8177053c075878f020a004c1a08183001e0f5c07983c30002392c27686f91aa2166405d418381d6372464f41738aa201ea0a7c0f1007a062c00280eb08e2202c32e410581d6047c6e480a481d701b4019834101d6053c1eb81730bfa064c1a08ddb0d7204120bec6b5020b0b8c082417382e605e627681928093012405f41738af61bfc355836f00a203fa082c425013d03fe21980fe81d7050408280ea825313b46ed8d14820b134c052c427014903ae0948041000e03c421380a506e61264075816f04aa092412f823909da0af400040eb808200cc0788341020a09dc03c80650526000427680eb02e6147438a8a13189505ce3fd863f10f904a6213809681b3323c06c819e8233190404140ff8ffa32cc0c940fd80be23ec04f40f1832a02f400782ce81d70004019889102ca0dda072c2e3016502660e7803302be0b8c65c8890811b17bc2188182808f0b1c02381c48043008400e406b8312061c03582d305a22ab2035c189030e2b62025caf315e215cc57a4039801e02f201ac10b14d5003e00780170431005623b809919ae29b401c400f811a0054000816f0026003c23b80d7002e021c0788c7b070a05b402581b503da06ac0358ba916da15a41468175006901ae035809501fa13b457482531441012e00780870095023600780870372012e078804b070a0e1c0ea4087802e05e202bc891166e03ba01fc0fb14d5005600780d7002e039430483bb01fe16c40478056801f02340b780bb002a003c23b80d7002e03ac0728ed1007e0bc41d580890cb900fe01f80e50be202ec00a80d7002e021c04a81ef07550436108809e807f02ec00785b3007e02340b78439021a090c15e8b7f02fa3a2a046c01703da005606b8609002a012c007816f0b72012c06b81b502520bc44134015810a035c30481810232012c26a8ba905ba0392007c0bb001e021400a804b03022db2043c0d70032005c2e28dc903de282200ac01701ae003c04881ef0251003e05d81730336164c075808716ee003c00a8007011a13540cc408d82de039406b80170b8a0b2c20a8129011a031407d818512e1066e06b80170bc616cc2d8843916ee003c00380a10252023406280fb034906660ea804a82e7035c304842702e5061602882df016505ce0b9843116d905ce23b8173070a17cc5ce41738b2605cc02541839762372a0bcc1ef03ee012a0b6c4511a4105ae1d28c9e82d313142638a710bfa29d20b3c3231dda) (ReplayFast.packedGroup 6 0x10c4016404b8096019a002c067000a03f2037c06f00cd032606c8066806f001401b80668087010c03340ad815a019a018c067000a00c2063c005028903162ba80668187001443e40bf82fe019a011c02300cd000e0028002817735cc03340b9800a20f2015c067000a00aa014c0050052019a009c01300cd02de0028baa8163001445840ab800a36a2008c0050022019a053c9eb00cd029668e8066814300143b140998d86019a04bcc9300cd025638a806681273a04033408f800a22e2045cb4d00cd02262ec8066810f1fac033408391de019a040ce4b00cd003e0338005001d01ce625806680db38ac033406b9956019a032cc8100cd018e03380051bd50186604806680bf3174033405b988a019a02cc4e900cd015e273806680ab1464033404f8a3a019a026c0051706019a024c0050ff5011e00288ac808b15dc033404189da019a01ec00500bd00ee2bc8066807315ec033402d80020014016803310fa00e46288e45117100e60028067054e391445c85ef021e05fa016c00500020a9c65d88b0803b001400e88b910fa29ac08e803318a2024a00ec01d023a10c401f401f8b32019200ece45000100660ff8e24800b0064074801f000a10c4000882302410066016806d003e001403a8019007e208c0e74019800a29ac03a801f000a03ec031801d0682025400c8098805b0064055401f838200b401d80390032038405e842d0872007a01dc433005900e600c8160805b070c00c803305c6001403a80b312fe0144535812101f5007e01981470ade03d40354019800a11dc06b808700320eda002c075009200141eb803b01d2007c000803301e2392c0be86f6803f10c4002c083005a04740248067008200140708001007a00cc1d4808f011200e41c7842d02020b14138801f008a016c02385990b3a17f42ea88c7161e1a846b9404781ea0b8c035402d8092019c020800501c2000401e80f500660ea401c8075071e03ec5388a630bfe17f453a804702de065451b87b106920614204816913fe00b2023c2ed01de33e40594041885600f407a80490066010407788911c7605bc00280e1058e065401e80f5011e1bb42cc843900a901060248160807b019c00280e10092023c0448075007a03ec085842d087202f400080330c8a166417180ef1122119459886d90db61b745e88bc50da235d403d808101b61f640d4403d80ea00f4024800c807b012400280e103ee013c01e842d087238dc030816e807b010401e82930839010602780490072011c14981c1035e069400280e100ea00cc03e808f010a010432580c9013a013405840418d261b7c65b805700820cca023c00501c201d402781f7009200cc0478ddf02de25c402c8073010a022c36081c5008e34ba045c2db01623b3471c405980a20392027c005009200cc03e8075009e033432586df196e0162041c0490179019e070806c8093021c002403981c2001a01bc57102b900c62b88112805b15c46e540238ae2008a015c5711ce100a62b880de802715c40ab40118ae2247a007c5710a85001600780e1000a13cc24b81971d7a062a007c0e1000e00142798c310022062c007846f1ab21972007c0e1000a13cc03a800701f200cc00784c7038600da007c075001e03ec0d480e1000e004400284f309b203e408f8075001e03ec618801307560e3c0538663087200042e184ed047e2a6c4e689f1161a063401880ba801f03840038011071e298c007899e80230384002819d0071001600281050092003403a400f805a28dc4ee80bb02f50036019815f05c632dc38b80ce800b003c03a808b00e60f64008800d000a02dc0624011820a0384008800f0116019c0b383d900ea004c03981050066012407080070052027416d80bd02be04ac1718cb7012e036c36e80b317f2045432b8051000204941638d8c805303840038049020a01d404583d90026003c05286fb0c9600ac039838f019603240148c310106054a014c51703e215ec1b384eb0052076c521408381160f2403380e1000e038a033c02b01160f6403a801300e6041400780e1000e0e3c531899f034a25c40dc81c100a2031c51b8a5913ba130c12883c90172076c0b78a73149a307c0c38119022d00ae04583d9002601cc00780e1000e0e3c0db81c314c6267c0508a6f146e00b40f8802b14e219bc2b9864314e6020c1e4806713b9029609480328117047c082800f0092038403a808b013a029405f8013006602f40af82e3032a32dc061818b0db2348c0e3867b0272043205fc11f0026041401980490a2e057c171806f1db9029603a808b023e041400780e1000e115422d8c31027a04ec0a88c4301e602f405f862704ae39fc30e823c8117022c03a8049001e041408f80a700660384003838f02a630c40fc82e3014a05c407f408b80ea012408f80a7011504a636f8cb702bd047e0708218823302f40808e36812f054c22a845b1862310c08c80b100b601340d981ab012e28da08cc6fd0179045e37e801e81e7012407084f703f203ca082c0e1000e03e207fc7b113b5030e077807b0292027c232871c801f038400380f9006601d40618013001e012407f80fb01de01ec0b98a3f039d03fe070800701f20582079c0e1000e01d41c783c3014e15ac58887b1153d030e007804900ea038400383d901f200cc17180ef013e01ec2328b8a80d7))) (q (q (ReplayFast.packedGroup 6 0x3bc00380090002118c59886dd0da2195c36d86b10db2004c03d85ef002e001404f847901aa03440598c571672049c663805700b21664012860f08ea2244203859b081603dc3648111072a0d7402a849300fe0502004c01300f6252c711860902de166421c81230211001e0078517000a03bc2318b310dbe1bec0378044800b003c07784630062153459886df0df6001428b8044800b003c08380db002601ec01885610ac6001400080ef000e00cc2318b310dba1b440058009005a006c634815a8017166419d8d5502dd002600780ef08c600140008b310dba1b4436c8681002601ec00380330bde036c2e680310ac6158408382f3001222445c8816f0676182400f813501660174608400980a6002a002c439006200b4077801300f6158c2b0854d0302003c59986db16ae004c03d8107000a005c16b894b112238cc07a812300f205ba002c00f16661b7c37d86db178a00cc0028097003a002427280bd0b320322018c00f005a004c03d80ef08c60f4c1be80310e4200cc0278cb70db61ac41c981810856028a018c00f002601ec00387210065007e00f81a8805b03bc00d802d005f02d42a683c9007e06a4007846316621b7c37d8081039d00b600d80b501de036c0168037007e0f2c21c800f08c6000400385cd010e00cc04485170b3205b2016c01300f61c84007802b806600a60c08006804f003c07786b50959008621388908037006c213800f0036008401984310002008e44880950241008600784330166041c009807b0f1e034c06e85ef0c423a9c218800101b6033c08d8751013e158c075833b112202bc0b7401f801e03bc231800116621b7436886db16ae001c019801701b61734049806101660a4c0ba816f085a065403b401b81de033c06d841b001d00560a1809e8027003c00980ef005a2cca009c311008e064a007c03d001b003403881408013005451c804c800f0b8c07780010012013c2358b310dbe1bec0358039010e1534272846b16621b6c5e2804f0bd60ba430085990b3a175c0258aed03f2001c3a5819115cd00262fd80058382006c009800f0066001400f8009001e00cc06385228027003c01981b5028201c4113801300ca00f200fc0070135006e0078033000a058401e804f004206ec00f8891191e006c0424021800a058400f800f006600f402781bf191e2a74587801b0321007e007803302c200f4027800508120084594400f80520504019800908d6003400f800f0a2e0084213806d01dd00860a38891058e168c0b7401f801e00a40198091000201040a0800d010a051a007c1c1000a2c94007801f059a10c401a401f8012003400f8033000a000402080210576048407d8a74804300040b7800d0526036c2e680ad0b3e03ba00fc293058e0abc00080db008217344d8812101dd003e0148140800b1664149800509ca00cc048801f0001001603a80330012013c048800108d6003401085990526008c00782af058a036c05981bf005617344c18b1b000a367c028813701dd003e0198009009e0244000800f0b862c84020808480470244011800f036a062a011c00d006600240278091000211ac2cc829304d20abc0c580db099a013428480630b9a00146cf807301de0104008402180fa02442cc829300660004004800d009e11ac09f87090db62cc407785db0b9a036c15784270b85007e2f08709178a00762f582e3007a013c6c14011826e0f2a004c00900790036008843300190026171800880230034218800d002202b40004011801a01c42188001005e004415382e30066007406083330d221b446ce8acb0bc203d400f8bbc803b02fc1798c18802300bc00680110e76012440482e300663a9c3c787210b5e16ec28b830901061ff2008c01108620032008c2fb00b60002006c00d01f600740388023087206a4216813302621224000804101561b7405d80a50da2304c00882a302de065432285991aa20d0425e80270041004600680fb087200040d48041003a36841798010804f2a644bf81b3004e2aa2008c4890dbe1bec36e86d1017600ec2ef85e10a2e15342e585990c4a18240084023801a03ec01b81a8801b29ac01b81a900ce00745358037006201c40c08001001a0bdc0118da1054e1fba006c01d001a0b7c2f7816f021e305402f8621055e26742b08563096603b40a64067803a29ac01b80310302000403381670272017a033c01d14d600dc0c0800109121b9434b8b15054e012423e880880bf01746d04035819600fa00ec035003a10e407d4035803a032c535401d806a00744404035806a019c17b805f160200c401b808d02cd017e17b800111ae3914045805e80cf00d400082f3003a2204191806711ae00fc04581a8803b00740b04067806e0c8c46b8e4500bd00d60008841006a392401b805f8352200200ec0011dbe1a3c34886570da21a0417a85cd002e00744008da7024e129c75a817702dd007614e85cd00c206a2004c009003a063c00e8009189e10e4024401d8162002400e84310066000460c829d05e602fa00ec08f001210cc5e680488013007400480b108660122023c0ad00b500260618033003a012402f8481085a02dc36f86fb0dca193436c867b16e2028400b82df02de0ac417b86c5017200240ca8099008d017e0478e3d039d00b636c8bd100bd007600e802d00ce032e01b818080cf) (ReplayFast.packedGroup 4 0x2e007800901de001c002801300f60c8c7768159004e153404e862d005e027a004c00f001215340038005002601ec2138891001600cc219878f18a232840598517019e04840a586af0029002e00784310002109c0114009801e004c03d843100021c840198009013e03140904009884e003c009807b000e1c84019846b009e001477680cf086200044488165080e010c227837d0021001e007801300f6002c077843100020024003400b801e002c0038005002601ec240810301f60c8c00b878b02b6153422c879d013e039c1e64017801e027405a8019013d002e0e7800f002e002c05480ef08c6021c0034017801e002c05480ef000e145c0278033085a04bc448400b801e001c002801300f6002c28b804f006617bc216878f112203bc0858439166e341400086df0a9a1bec040400b801e001c00580ef08c6021c0e7400b886200040038041045e00e466886f6800f0484007802b002e04840d480fb02810016007801300f600142188001000e00260218020800f0484002c007006600240078005013e03bc037879c801300a40074007801e03bc23180db000e002400085cd0016006c2cc80890351006e007800b01b603bc00380090002118c59886dd0da2004c03d85ef002e183c23a8891172205bc32280f51a8a06a2005c00f01b6)) (q (ReplayFast.packedGroup 2 0x24077800b019e000404f806f090d0006009800f0016033c00480ef08c6001c002800116621b6c36e8a6b16ae319c008842d1122000c0b782b118ea029c0344003801e002421680ef08c62cc436d8b57000606a2008c00f001203bc00580cf08c60042009c00f0016033c00480ef08c610e4008c4850165) (ReplayFast.packedGroup 0 0xd001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23808 : (runProg 6 (evenMask 217) (s23808,get4 s23808 0) p23808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h40 h64 h78 h84 h87 h88 h93 h108 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23808 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4916 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1159 23),(R Z7186 u16 16),(R u23 Z1159 23),(R u23 Z1159 23)⟩,Z2099,(R Z3179 u64 64)⟩,⟨⟨Z263,(R (R Z5133 u14 14) u78 78),Z263,Z263⟩,⟨Z1382,Z7434,Z1382,Z1382⟩,Z2435,Z3572⟩,⟨⟨Z488,Z5296,Z488,Z488⟩,⟨Z1579,(R (R (R Z7807 u40 40) u64 64) u128 128),Z1579,Z1579⟩,(R u49 Z2682 49),Z3843⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6877 u64 64) u128 128),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u45 Z1905 45),(R u88 Z2870 88),(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,Z4989,Z35,Z35⟩,⟨(R u88 (R u84 Z1244 84) 88),(R Z7278 u40 40),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,(R u43 Z2223 43),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨(R u23 Z308 23),(R (R Z5159 u14 14) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1425,(R (R Z7488 u64 64) u128 128),Z1425,Z1425⟩,(R u113 Z2512 113),Z3641⟩,⟨⟨Z573,Z5629,Z573,Z573⟩,⟨Z1608,(R (R Z7845 u64 64) u128 128),Z1608,Z1608⟩,Z2750,Z3881⟩,⟨⟨Z936,Z6933,Z936,Z936⟩,Z1979,Z2962,Z4604⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5068 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1308 30),(R Z7322 u16 16),(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u45 Z2300 45),Z3375⟩,⟨⟨(R Z350 u87 87),(R (R Z5175 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1451,(R Z7619 u40 40),Z1451,Z1451⟩,(R u49 Z2530 49),Z3707⟩,⟨⟨Z724,Z5774,Z724,Z724⟩,Z1731,Z2780,Z4104⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R Z7016 u40 40),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,(R Z2018 u40 40),Z2994,(R (R Z4758 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5101 u14 14) u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1337,(R Z7379 u16 16),Z1337,Z1337⟩,(R u45 Z2330 45),Z3462⟩,⟨⟨Z394,(R (R Z5191 u14 14) u78 78),Z394,Z394⟩,⟨(R u30 (R u29 Z1521 29) 30),(R (R Z7747 u64 64) u128 128),(R u30 (R u29 Z1521 29) 30),(R u30 (R u29 Z1521 29) 30)⟩,(R u113 Z2614 113),Z3762⟩,⟨⟨Z810,Z6746,Z810,Z810⟩,Z1840,Z2827,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R u30 Z1104 30),(R (R Z7106 u64 64) u128 128),(R u30 Z1104 30),(R u30 Z1104 30)⟩,Z2082,(R (R Z3078 u44 44) u64 64),Z4836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4920 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1164 23),Z7200,(R u23 Z1164 23),(R u23 Z1164 23)⟩,Z2155,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z283,(R (R Z5137 u14 14) u78 78),Z283,Z283⟩,⟨(R Z1407 u75 75),Z7445,(R Z1407 u75 75),(R Z1407 u75 75)⟩,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z3585⟩,⟨⟨(R Z506 u78 78),Z5441,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z7819 u40 40),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,(R u113 Z2713 113),Z3859⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6895 u40 40),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z1930 109),(R u88 Z2882 88),Z4224⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5013,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (R Z7289 u64 64) u128 128),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,(R u108 (R u107 Z2270 107) 108),Z3317⟩,⟨⟨(R u23 Z317 23),(R (R Z5163 u14 14) u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R Z1434 u20 20),(R (R (R Z7556 u40 40) u64 64) u128 128),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u113 Z2517 113),Z3656⟩,⟨⟨(R Z589 u44 44),Z5636,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1621 u93 93),(R (R Z7851 u64 64) u128 128),(R Z1621 u93 93),(R Z1621 u93 93)⟩,Z2763,Z3885⟩,⟨⟨(R Z988 u87 87),Z6942,(R Z988 u87 87),(R Z988 u87 87)⟩,Z1985,Z2973,Z4648⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5072 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 Z1313 30),(R Z7328 u16 16),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u45 Z2309 45),Z3394⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z5179 u14 14) u78 78),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u84 Z1456 84),(R (R Z7626 u64 64) u128 128),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u113 Z2551 113),Z3716⟩,⟨⟨(R Z749 u16 16),Z5814,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1756,Z2784,(R (R Z4130 u14 14) u78 78)⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R Z7024 u40 40),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,Z2032,Z2998,(R (R Z4762 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5119 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1348,(R (R Z7385 u16 16) u40 40),Z1348,Z1348⟩,(R u45 Z2335 45),Z3467⟩,⟨⟨Z401,Z5214,Z401,Z401⟩,⟨(R u30 (R u29 Z1528 29) 30),(R Z7754 u40 40),(R u30 (R u29 Z1528 29) 30),(R u30 (R u29 Z1528 29) 30)⟩,Z2639,Z3794⟩,⟨⟨Z820,(R Z6766 u16 16),Z820,Z820⟩,(R (R Z1858 u40 40) u44 44),(R Z2836 u87 87),(R (R Z4165 u14 14) u78 78)⟩,⟨⟨Z1114,(R Z7152 u40 40),Z1114,Z1114⟩,Z2086,(R u45 Z3108 45),Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4958,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u23 Z1172 23) u24 24),Z7238,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,(R Z2178 u44 44),(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R Z294 u78 78),(R (R Z5151 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1412 u75 75) u123 123),(R (R Z7452 u64 64) u128 128),(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,(R u49 Z2496 49),Z3616⟩,⟨⟨(R Z511 u78 78),Z5507,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R (R Z7831 u64 64) u128 128),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,(R u113 Z2720 113),Z3863⟩,⟨⟨(R Z907 u20 20),(R Z6918 u16 16),(R Z907 u20 20),(R Z907 u20 20)⟩,Z1962,(R u113 Z2924 113),Z4456⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5045,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1283,(R Z7300 u16 16),Z1283,Z1283⟩,(R u108 (R u107 Z2274 107) 108),Z3326⟩,⟨⟨Z331,(R (R Z5167 u14 14) u78 78),Z331,Z331⟩,⟨Z1442,(R Z7591 u40 40),Z1442,Z1442⟩,(R u113 Z2521 113),Z3672⟩,⟨⟨(R u108 Z604 108),Z5651,(R u108 Z604 108),(R u108 Z604 108)⟩,(R u30 Z1626 30),Z2771,Z4000⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R Z6965 u40 40),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,Z1990,Z2983,Z4696⟩⟩,⟨⟨⟨Z159,(R (R Z5093 u14 14) u78 78),Z159,Z159⟩,⟨(R u30 Z1318 30),(R Z7349 u16 16),(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u109 Z2315 109),Z3418⟩,⟨⟨Z381,(R (R Z5183 u14 14) u78 78),Z381,Z381⟩,⟨(R u30 (R u29 Z1467 29) 30),(R (R Z7632 u64 64) u128 128),(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,(R u113 Z2555 113),Z3724⟩,⟨⟨Z764,(R (R Z6685 u64 64) u128 128),Z764,Z764⟩,Z1778,(R u23 Z2796 23),(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R Z1091 u87 87),(R (R Z7035 u64 64) u128 128),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R (R Z2047 u99 99) u111 111),Z3052,(R (R Z4766 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5123 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1355 u94 94),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u109 Z2358 109),Z3496⟩,⟨⟨(R u65 Z449 65),Z5221,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1537 30),(R (R Z7762 u64 64) u128 128),(R u30 Z1537 30),(R u30 Z1537 30)⟩,(R Z2652 u20 20),Z3813⟩,⟨⟨(R Z824 u78 78),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z824 u78 78),(R Z824 u78 78)⟩,(R u108 Z1874 108),Z2840,(R (R Z4172 u14 14) u78 78)⟩,⟨⟨(R u88 Z1125 88),(R (R Z7166 u64 64) u128 128),(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z2090,(R u109 Z3137 109),(R (R Z4906 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4979,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z7255,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,(R Z2206 u105 105),(R Z3235 u64 64)⟩,⟨⟨(R Z298 u78 78),(R (R Z5155 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1417,(R (R (R Z7478 u40 40) u64 64) u128 128),Z1417,Z1417⟩,(R u113 Z2508 113),Z3620⟩,⟨⟨(R u43 Z530 43),Z5611,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1591,(R (R (R Z7836 u40 40) u64 64) u128 128),Z1591,Z1591⟩,Z2737,Z3873⟩,⟨⟨(R u84 Z923 84),(R (R Z6926 u16 16) u40 40),(R u84 Z923 84),(R u84 Z923 84)⟩,(R Z1967 u40 40),Z2946,Z4572⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5063 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1304,(R Z7307 u16 16),Z1304,Z1304⟩,(R u108 (R u107 Z2278 107) 108),Z3351⟩,⟨⟨Z344,(R (R Z5171 u14 14) u78 78),Z344,Z344⟩,⟨Z1446,(R (R Z7611 u64 64) u128 128),Z1446,Z1446⟩,(R u49 Z2526 49),Z3683⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5666,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R Z1674 u94 94) u128 128),Z2776,Z4044⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z6997,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,Z1994,Z2989,(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5097 u14 14) u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u30 Z1324 30),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u109 Z2326 109),Z3436⟩,⟨⟨(R u88 Z389 88),(R (R Z5187 u14 14) u78 78),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u30 (R u29 Z1473 29) 30),(R (R Z7711 u64 64) u128 128),(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,Z2574,Z3758⟩,⟨⟨(R (R Z775 u75 75) u111 111),(R (R Z6730 u64 64) u128 128),(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,Z1782,Z2816,(R (R Z4150 u14 14) u78 78)⟩,⟨⟨(R u30 Z1100 30),(R Z7053 u16 16),(R u30 Z1100 30),(R u30 Z1100 30)⟩,Z2078,(R (R Z3073 u44 44) u64 64),Z4801⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5128 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,Z7415,Z1360,Z1360⟩,(R u45 (R u43 Z2383 43) 45),Z3506⟩,⟨⟨Z474,Z5248,Z474,Z474⟩,⟨(R u29 Z1575 29),(R Z7797 u40 40),(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R u84 Z2669 84),Z3828⟩,⟨⟨(R Z829 u78 78),(R (R Z6862 u64 64) u128 128),(R Z829 u78 78),(R Z829 u78 78)⟩,(R u108 Z1881 108),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z4178 u14 14) u78 78)⟩,⟨⟨(R u88 Z1134 88),(R Z7175 u16 16),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2094,(R Z3153 u93 93),(R (R Z4912 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4917 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1160 23),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2100,Z3189⟩,⟨⟨(R Z272 u14 14),(R (R Z5134 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1383,Z7441,Z1383,Z1383⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),Z3575⟩,⟨⟨Z489,Z5299,Z489,Z489⟩,⟨(R u23 Z1580 23),(R (R Z7814 u64 64) u128 128),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u49 Z2688 49),Z3848⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6880 u64 64) u128 128),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z1918 109),Z2872,(R (R Z4186 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4990,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z7281 u40 40),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,(R u43 Z2224 43),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨Z309,(R (R Z5160 u14 14) u78 78),Z309,Z309⟩,⟨Z1426,(R (R Z7500 u64 64) u128 128),Z1426,Z1426⟩,(R u113 Z2513 113),Z3652⟩,⟨⟨Z579,Z5630,Z579,Z579⟩,⟨Z1617,(R (R Z7847 u64 64) u128 128),Z1617,Z1617⟩,Z2754,Z3882⟩,⟨⟨(R Z960 u20 20),Z6936,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1980,Z2965,Z4608⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5069 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1309,(R Z7325 u16 16),Z1309,Z1309⟩,(R u45 Z2301 45),Z3378⟩,⟨⟨(R Z351 u87 87),(R (R Z5176 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1452,(R Z7620 u40 40),Z1452,Z1452⟩,(R u49 Z2532 49),Z3708⟩,⟨⟨(R Z746 u16 16),Z5782,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1742,Z2781,Z4108⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z7021 u64 64) u128 128),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,(R Z2020 u40 40),Z2995,(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5115 u14 14) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1341,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1341,Z1341⟩,(R u45 Z2331 45),Z3463⟩,⟨⟨(R u88 Z395 88),(R (R Z5192 u14 14) u78 78),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u30 (R u29 Z1523 29) 30),(R Z7748 u40 40),(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,(R (R Z2626 u99 99) u123 123),Z3763⟩,⟨⟨Z811,(R Z6748 u16 16),Z811,Z811⟩,Z1841,Z2830,(R (R Z4158 u14 14) u78 78)⟩,⟨⟨Z1105,Z7133,Z1105,Z1105⟩,Z2083,(R u108 Z3092 108),Z4837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4922,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1165 23),(R (R Z7201 u64 64) u128 128),(R u23 Z1165 23),(R u23 Z1165 23)⟩,Z2175,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z285,(R (R Z5148 u14 14) u78 78),Z285,Z285⟩,⟨(R (R Z1409 u75 75) u123 123),Z7449,(R (R Z1409 u75 75) u123 123),(R (R Z1409 u75 75) u123 123)⟩,Z2476,Z3591⟩,⟨⟨(R Z507 u78 78),Z5451,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1584 29),(R (R (R Z7822 u40 40) u64 64) u128 128),(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u113 Z2714 113),Z3860⟩,⟨⟨Z883,(R Z6901 u16 16),Z883,Z883⟩,(R u109 Z1931 109),(R u88 Z2885 88),Z4236⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5014,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,(R (R Z7291 u64 64) u128 128),Z1254,Z1254⟩,(R u108 (R u107 Z2271 107) 108),Z3319⟩,⟨⟨(R u23 Z320 23),(R (R Z5164 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1435 u20 20),(R (R Z7563 u64 64) u128 128),(R Z1435 u20 20),(R Z1435 u20 20)⟩,(R u113 Z2518 113),Z3658⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5637,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z7852 u64 64) u128 128),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,Z2768,Z3886⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z6945 u64 64) u128 128),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,Z1987,Z2976,Z4678⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5089 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1314 30),(R Z7330 u16 16),(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u45 Z2310 45),Z3395⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z5180 u14 14) u78 78),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u84 Z1457 84),Z7628,(R u84 Z1457 84),(R u84 Z1457 84)⟩,(R u113 Z2552 113),Z3719⟩,⟨⟨Z750,Z5839,Z750,Z750⟩,Z1768,Z2786,(R (R Z4131 u14 14) u78 78)⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),(R (R (R Z7026 u40 40) u64 64) u128 128),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,(R (R Z2043 u99 99) u111 111),(R u43 Z3005 43),(R (R Z4763 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5120 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1349,(R (R (R (R Z7387 u16 16) u40 40) u64 64) u128 128),Z1349,Z1349⟩,(R u45 Z2337 45),Z3488⟩,⟨⟨(R u1 Z414 1),Z5215,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1530 30),(R Z7756 u40 40),(R u30 Z1530 30),(R u30 Z1530 30)⟩,Z2640,Z3799⟩,⟨⟨Z821,(R Z6774 u16 16),Z821,Z821⟩,(R (R Z1859 u40 40) u44 44),(R Z2837 u87 87),(R (R Z4166 u14 14) u78 78)⟩,⟨⟨(R u30 Z1115 30),(R Z7158 u40 40),(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z2087,(R u45 (R u29 Z3115 29) 45),Z4892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4959,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u23 Z1173 23) u24 24),Z7240,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,(R Z2179 u44 44),Z3211⟩,⟨⟨(R Z295 u78 78),(R (R Z5152 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1413,(R (R Z7467 u64 64) u128 128),Z1413,Z1413⟩,(R u49 Z2505 49),Z3617⟩,⟨⟨(R u43 Z519 43),Z5597,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u29 Z1588 29),(R Z7833 u40 40),(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u113 Z2725 113),Z3864⟩,⟨⟨Z908,(R Z6919 u16 16),Z908,Z908⟩,(R Z1964 u40 40),(R u113 Z2928 113),Z4476⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5054,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1284,(R (R Z7301 u16 16) u40 40),Z1284,Z1284⟩,(R u108 (R u107 Z2275 107) 108),Z3328⟩,⟨⟨Z333,(R (R Z5168 u14 14) u78 78),Z333,Z333⟩,⟨Z1443,Z7593,Z1443,Z1443⟩,(R u49 Z2523 49),Z3675⟩,⟨⟨(R u108 Z609 108),Z5652,(R u108 Z609 108),(R u108 Z609 108)⟩,(R (R (R Z1650 u16 16) u24 24) u64 64),Z2772,Z4016⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z6967,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,Z1991,Z2984,(R (R Z4733 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5094 u14 14) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u30 Z1319 30),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u109 Z2316 109),Z3432⟩,⟨⟨(R u88 Z382 88),(R (R Z5184 u14 14) u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u30 (R u29 Z1468 29) 30),Z7694,(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,(R u113 Z2556 113),Z3733⟩,⟨⟨(R (R Z772 u75 75) u111 111),(R (R Z6687 u64 64) u128 128),(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,Z1779,(R u23 Z2797 23),(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R Z1093 u93 93),(R (R Z7036 u64 64) u128 128),(R Z1093 u93 93),(R Z1093 u93 93)⟩,(R (R Z2048 u99 99) u111 111),Z3054,(R (R Z4767 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5124 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1356 u94 94),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u109 Z2360 109),Z3498⟩,⟨⟨(R (R Z455 u75 75) u105 105),Z5235,(R (R Z455 u75 75) u105 105),(R (R Z455 u75 75) u105 105)⟩,⟨Z1572,(R (R Z7765 u64 64) u128 128),Z1572,Z1572⟩,Z2659,Z3817⟩,⟨⟨(R Z825 u78 78),(R (R Z6792 u64 64) u128 128),(R Z825 u78 78),(R Z825 u78 78)⟩,Z1875,Z2841,(R (R Z4174 u14 14) u78 78)⟩,⟨⟨Z1127,(R (R Z7169 u64 64) u128 128),Z1127,Z1127⟩,Z2091,(R u109 Z3139 109),(R (R Z4908 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4985,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1241 88),(R (R Z7256 u64 64) u128 128),(R u88 Z1241 88),(R u88 Z1241 88)⟩,(R u43 Z2217 43),(R Z3236 u64 64)⟩,⟨⟨(R Z299 u78 78),(R (R Z5156 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1419,(R (R Z7482 u64 64) u128 128),Z1419,Z1419⟩,(R u113 Z2509 113),Z3632⟩,⟨⟨(R u43 Z531 43),Z5622,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u23 Z1592 23),(R (R (R Z7839 u40 40) u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,Z2745,Z3874⟩,⟨⟨(R u84 Z924 84),(R Z6927 u16 16),(R u84 Z924 84),(R u84 Z924 84)⟩,(R Z1969 u40 40),Z2949,Z4584⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5064 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1305 u93 93),(R Z7316 u16 16),(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u108 Z2294 108),Z3352⟩,⟨⟨(R Z347 u87 87),(R (R Z5172 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u84 Z1447 84),(R Z7612 u40 40),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u49 Z2527 49),Z3684⟩,⟨⟨(R u109 Z657 109),Z5754,(R u109 Z657 109),(R u109 Z657 109)⟩,(R u49 (R u1 Z1688 1) 49),Z2777,(R (R Z4050 u14 14) u78 78)⟩,⟨⟨(R u84 Z1029 84),(R (R Z7000 u64 64) u128 128),(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z1995,Z2990,(R (R Z4753 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5098 u14 14) u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u30 Z1325 30),(R (R Z7371 u16 16) u40 40),(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u109 Z2327 109),Z3437⟩,⟨⟨Z390,(R (R Z5188 u14 14) u78 78),Z390,Z390⟩,⟨(R u29 Z1477 29),(R (R (R Z7722 u40 40) u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2579 49),Z3759⟩,⟨⟨(R (R Z776 u75 75) u111 111),Z6731,(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,(R u43 Z1789 43),Z2818,(R (R Z4151 u14 14) u78 78)⟩,⟨⟨Z1101,(R Z7061 u16 16),Z1101,Z1101⟩,Z2079,(R (R Z3075 u44 44) u64 64),Z4810⟩⟩,⟨⟨⟨Z244,(R (R Z5129 u14 14) u78 78),Z244,Z244⟩,⟨Z1362,(R Z7417 u40 40),Z1362,Z1362⟩,(R u45 (R u43 Z2393 43) 45),Z3536⟩,⟨⟨Z475,Z5253,Z475,Z475⟩,⟨(R u29 Z1576 29),(R (R Z7802 u64 64) u128 128),(R u29 Z1576 29),(R u29 Z1576 29)⟩,(R u84 Z2672 84),Z3829⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6868 u64 64) u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1886 u99 99),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z4179 u14 14) u78 78)⟩,⟨⟨(R u88 Z1137 88),(R Z7183 u16 16),(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2095,Z3158,(R (R Z4913 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4918 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1161 23),Z7191,(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z2101,Z3201⟩,⟨⟨Z276,(R (R Z5135 u14 14) u78 78),Z276,Z276⟩,⟨Z1385,Z7442,Z1385,Z1385⟩,(R (R (R Z2457 u16 16) u40 40) u44 44),Z3578⟩,⟨⟨Z499,Z5312,Z499,Z499⟩,⟨(R u23 Z1581 23),(R (R Z7816 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2708 113),Z3854⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6882 u64 64) u128 128),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z1924 109),(R u88 Z2876 88),(R (R Z4188 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5000,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1246 84) 88),(R (R (R Z7282 u40 40) u64 64) u128 128),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,(R (R u43 Z2225 43) u44 44),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R u23 Z310 23),(R (R Z5161 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1429,(R Z7525 u40 40),Z1429,Z1429⟩,(R u113 Z2515 113),Z3653⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5634,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z7848 u64 64) u128 128),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,Z2759,Z3883⟩,⟨⟨(R u84 Z970 84),Z6938,(R u84 Z970 84),(R u84 Z970 84)⟩,Z1981,Z2968,Z4620⟩⟩,⟨⟨⟨Z88,(R (R Z5070 u14 14) u78 78),Z88,Z88⟩,⟨Z1310,(R (R Z7326 u16 16) u40 40),Z1310,Z1310⟩,(R u45 Z2306 45),Z3380⟩,⟨⟨Z353,(R (R Z5177 u14 14) u78 78),Z353,Z353⟩,⟨(R u84 Z1453 84),(R (R (R Z7622 u40 40) u64 64) u128 128),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u113 Z2549 113),Z3712⟩,⟨⟨(R Z747 u16 16),Z5787,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1754,Z2782,(R (R Z4124 u14 14) u78 78)⟩,⟨⟨(R u84 Z1039 84),(R Z7022 u40 40),(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R Z2021 u40 40),Z2996,(R (R Z4760 u14 14) u78 78)⟩⟩,⟨⟨⟨Z189,(R (R Z5117 u14 14) u78 78),Z189,Z189⟩,⟨Z1342,(R (R Z7383 u16 16) u40 40),Z1342,Z1342⟩,(R u45 Z2332 45),Z3464⟩,⟨⟨(R u88 Z398 88),Z5210,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u30 (R u29 Z1524 29) 30),Z7749,(R u30 (R u29 Z1524 29) 30),(R u30 (R u29 Z1524 29) 30)⟩,Z2628,Z3764⟩,⟨⟨Z812,(R (R Z6763 u64 64) u128 128),Z812,Z812⟩,Z1847,Z2834,(R (R Z4160 u14 14) u78 78)⟩,⟨⟨(R u30 Z1112 30),Z7150,(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z2084,(R (R Z3100 u123 123) u128 128),Z4886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4930,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1166 23),(R (R Z7214 u64 64) u128 128),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R Z2176 u44 44),(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z289,(R (R Z5149 u14 14) u78 78),Z289,Z289⟩,⟨(R (R Z1410 u75 75) u123 123),Z7450,(R (R Z1410 u75 75) u123 123),(R (R Z1410 u75 75) u123 123)⟩,(R u108 Z2479 108),Z3613⟩,⟨⟨(R Z508 u78 78),Z5453,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1585 29),(R (R Z7826 u64 64) u128 128),(R u29 Z1585 29),(R u29 Z1585 29)⟩,(R u113 Z2718 113),Z3861⟩,⟨⟨(R Z904 u20 20),(R (R Z6916 u64 64) u128 128),(R Z904 u20 20),(R Z904 u20 20)⟩,Z1939,(R Z2887 u128 128),Z4340⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5020,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),(R (R Z7292 u64 64) u128 128),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u108 (R u107 Z2272 107) 108),Z3323⟩,⟨⟨Z328,(R (R Z5165 u14 14) u78 78),Z328,Z328⟩,⟨Z1440,(R (R Z7587 u64 64) u128 128),Z1440,Z1440⟩,(R u113 Z2519 113),Z3660⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5649,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R (R Z1624 u87 87) u93 93),Z2769,(R (R Z3978 u14 14) u78 78)⟩,⟨⟨(R u84 Z1019 84),(R (R Z6958 u64 64) u128 128),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1988,Z2978,Z4680⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),(R (R Z5090 u14 14) u78 78),(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨Z1315,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1315,Z1315⟩,(R u45 Z2311 45),Z3399⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z5181 u14 14) u78 78),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u84 Z1459 84),(R (R Z7629 u64 64) u128 128),(R u84 Z1459 84),(R u84 Z1459 84)⟩,(R u113 Z2553 113),Z3721⟩,⟨⟨Z753,Z5852,Z753,Z753⟩,Z1775,Z2787,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R (R Z7030 u64 64) u128 128),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,(R (R Z2044 u99 99) u111 111),(R u43 Z3009 43),(R (R Z4764 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5121 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1353,(R Z7388 u16 16),Z1353,Z1353⟩,(R u109 Z2356 109),Z3491⟩,⟨⟨(R u65 Z437 65),Z5218,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1532 30),(R (R (R Z7758 u40 40) u64 64) u128 128),(R u30 Z1532 30),(R u30 Z1532 30)⟩,Z2645,Z3800⟩,⟨⟨Z822,(R Z6775 u16 16),Z822,Z822⟩,(R (R Z1862 u40 40) u44 44),(R Z2838 u87 87),(R (R Z4168 u14 14) u78 78)⟩,⟨⟨(R u88 Z1122 88),(R Z7160 u40 40),(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z2088,(R u45 (R u29 Z3121 29) 45),Z4901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4962,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z7246,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,(R u108 Z2195 108),(R Z3232 u64 64)⟩,⟨⟨Z296,(R (R Z5153 u14 14) u78 78),Z296,Z296⟩,⟨Z1414,(R (R Z7473 u64 64) u128 128),Z1414,Z1414⟩,(R u113 Z2506 113),Z3618⟩,⟨⟨(R u43 Z522 43),Z5608,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u23 Z1589 23),(R Z7834 u40 40),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2726 113),Z3866⟩,⟨⟨(R u84 Z920 84),(R Z6922 u16 16),(R u84 Z920 84),(R u84 Z920 84)⟩,(R Z1965 u40 40),(R u113 Z2937 113),Z4496⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5058 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1301 u93 93),(R Z7303 u16 16),(R Z1301 u93 93),(R Z1301 u93 93)⟩,(R u108 (R u107 Z2276 107) 108),Z3337⟩,⟨⟨Z335,(R (R Z5169 u14 14) u78 78),Z335,Z335⟩,⟨(R u84 Z1444 84),(R (R Z7596 u64 64) u128 128),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u49 Z2524 49),Z3680⟩,⟨⟨(R Z612 u75 75),Z5663,(R Z612 u75 75),(R Z612 u75 75)⟩,(R u88 Z1659 88),Z2774,Z4020⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R Z6970 u64 64) u128 128),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,Z1992,Z2985,Z4736⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5095 u14 14) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u30 Z1320 30),(R Z7354 u16 16),(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u109 Z2317 109),Z3433⟩,⟨⟨(R u88 Z387 88),(R (R Z5185 u14 14) u78 78),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u30 (R u29 Z1471 29) 30),Z7695,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,(R u113 Z2557 113),Z3735⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R Z6715 u16 16),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,Z1780,(R u23 Z2807 23),(R (R Z4144 u14 14) u78 78)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z7049,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,Z2076,Z3061,Z4781⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5125 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1358 u94 94),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u109 Z2361 109),Z3500⟩,⟨⟨Z459,Z5244,Z459,Z459⟩,⟨(R u29 Z1573 29),(R (R Z7767 u64 64) u128 128),(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R u84 Z2663 84),Z3823⟩,⟨⟨(R Z826 u78 78),(R Z6812 u40 40),(R Z826 u78 78),(R Z826 u78 78)⟩,Z1876,(R (R Z2861 u40 40) u64 64),(R (R Z4176 u14 14) u78 78)⟩,⟨⟨Z1131,(R (R Z7171 u64 64) u128 128),Z1131,Z1131⟩,Z2092,(R u109 Z3143 109),(R (R Z4909 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4986,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1242 88),(R (R Z7271 u64 64) u128 128),(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R u43 Z2221 43),Z3237⟩,⟨⟨Z300,(R (R Z5157 u14 14) u78 78),Z300,Z300⟩,⟨Z1420,(R (R Z7485 u64 64) u128 128),Z1420,Z1420⟩,(R u113 Z2510 113),Z3633⟩,⟨⟨Z565,Z5623,Z565,Z565⟩,⟨Z1604,(R (R (R Z7841 u40 40) u64 64) u128 128),Z1604,Z1604⟩,Z2748,Z3875⟩,⟨⟨Z927,(R Z6928 u16 16),Z927,Z927⟩,Z1970,Z2958,Z4592⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5065 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1306 u93 93),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u45 Z2297 45),Z3357⟩,⟨⟨Z348,(R (R Z5173 u14 14) u78 78),Z348,Z348⟩,⟨(R u84 Z1448 84),(R (R Z7617 u64 64) u128 128),(R u84 Z1448 84),(R u84 Z1448 84)⟩,(R u49 Z2528 49),Z3686⟩,⟨⟨(R u109 Z659 109),Z5755,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u113 (R u65 Z1714 65) 113),Z2778,(R (R Z4052 u14 14) u78 78)⟩,⟨⟨(R u84 Z1031 84),Z7012,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z1996,Z2991,(R (R Z4755 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5099 u14 14) u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u30 Z1326 30),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3439⟩,⟨⟨(R u88 Z391 88),(R (R Z5189 u14 14) u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u29 Z1492 29),(R (R Z7726 u64 64) u128 128),(R u29 Z1492 29),(R u29 Z1492 29)⟩,(R u49 Z2588 49),Z3760⟩,⟨⟨Z808,Z6741,Z808,Z808⟩,(R u43 Z1802 43),Z2819,(R (R Z4152 u14 14) u78 78)⟩,⟨⟨Z1102,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1102,Z1102⟩,Z2080,(R Z3076 u44 44),Z4812⟩⟩,⟨⟨⟨Z247,(R (R Z5130 u14 14) u78 78),Z247,Z247⟩,⟨Z1365,Z7419,Z1365,Z1365⟩,(R u45 (R u43 Z2394 43) 45),Z3540⟩,⟨⟨(R Z480 u14 14),Z5257,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u23 Z1577 23),(R Z7803 u40 40),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u84 Z2674 84),Z3830⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6870 u40 40),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1890,Z2867,(R (R Z4180 u14 14) u78 78)⟩,⟨⟨Z1140,(R Z7184 u16 16),Z1140,Z1140⟩,Z2096,(R u30 Z3176 30),(R (R Z4914 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4919 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1163 23),Z7192,(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u45 (R u43 Z2103 43) 45),(R Z3205 u128 128)⟩,⟨⟨Z277,(R (R Z5136 u14 14) u78 78),Z277,Z277⟩,⟨Z1397,(R (R Z7443 u64 64) u128 128),Z1397,Z1397⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3579⟩,⟨⟨Z501,Z5435,Z501,Z501⟩,⟨Z1582,(R Z7818 u40 40),Z1582,Z1582⟩,(R u113 Z2712 113),Z3858⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6883 u64 64) u128 128),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z1925 109),(R u88 Z2879 88),Z4220⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5001,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1247 88),(R (R Z7286 u64 64) u128 128),(R u88 Z1247 88),(R u88 Z1247 88)⟩,(R u108 (R u107 Z2269 107) 108),(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u23 Z314 23),(R (R Z5162 u14 14) u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1432,(R Z7554 u40 40),Z1432,Z1432⟩,(R u113 Z2516 113),Z3654⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5635,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z7850 u64 64) u128 128),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,Z2762,Z3884⟩,⟨⟨(R u84 Z971 84),(R Z6940 u40 40),(R u84 Z971 84),(R u84 Z971 84)⟩,Z1982,Z2971,Z4636⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5071 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 Z1312 30),(R Z7327 u16 16),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u45 Z2307 45),Z3392⟩,⟨⟨Z354,(R (R Z5178 u14 14) u78 78),Z354,Z354⟩,⟨(R u84 Z1454 84),Z7623,(R u84 Z1454 84),(R u84 Z1454 84)⟩,(R u113 Z2550 113),Z3715⟩,⟨⟨(R Z748 u16 16),Z5803,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1755,Z2783,(R (R Z4129 u14 14) u78 78)⟩,⟨⟨Z1042,(R Z7023 u40 40),Z1042,Z1042⟩,Z2022,Z2997,(R (R Z4761 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5118 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1343,(R (R Z7384 u16 16) u40 40),Z1343,Z1343⟩,(R u45 Z2334 45),Z3465⟩,⟨⟨(R u88 Z399 88),Z5213,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u30 (R u29 Z1526 29) 30),(R (R Z7753 u64 64) u128 128),(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,Z2633,Z3773⟩,⟨⟨Z813,(R Z6764 u16 16),Z813,Z813⟩,Z1853,(R Z2835 u87 87),(R (R Z4164 u14 14) u78 78)⟩,⟨⟨(R u30 Z1113 30),(R (R Z7151 u64 64) u128 128),(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z2085,Z3105,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4954,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1167 23),(R (R Z7226 u64 64) u128 128),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R Z2177 u44 44),(R Z3209 u94 94)⟩,⟨⟨Z292,(R (R Z5150 u14 14) u78 78),Z292,Z292⟩,⟨(R (R Z1411 u75 75) u123 123),Z7451,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,(R (R Z2485 u111 111) u128 128),Z3614⟩,⟨⟨(R Z510 u78 78),Z5505,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R (R Z7829 u64 64) u128 128),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,(R u113 Z2719 113),Z3862⟩,⟨⟨(R Z906 u20 20),(R Z6917 u16 16),(R Z906 u20 20),(R Z906 u20 20)⟩,Z1943,(R u49 Z2902 49),Z4356⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5043,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1278,(R Z7294 u16 16),Z1278,Z1278⟩,(R u108 (R u107 Z2273 107) 108),Z3325⟩,⟨⟨Z330,(R (R Z5166 u14 14) u78 78),Z330,Z330⟩,⟨(R u84 Z1441 84),Z7589,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u113 Z2520 113),Z3671⟩,⟨⟨Z603,Z5650,Z603,Z603⟩,Z1625,Z2770,(R (R Z3980 u14 14) u78 78)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z6963,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,Z1989,Z2979,Z4692⟩⟩,⟨⟨⟨Z141,(R (R Z5092 u14 14) u78 78),Z141,Z141⟩,⟨Z1317,(R Z7345 u16 16),Z1317,Z1317⟩,(R u45 Z2312 45),Z3417⟩,⟨⟨Z380,(R (R Z5182 u14 14) u78 78),Z380,Z380⟩,⟨Z1462,(R (R Z7631 u64 64) u128 128),Z1462,Z1462⟩,(R u113 Z2554 113),Z3722⟩,⟨⟨Z758,Z5857,Z758,Z758⟩,Z1776,Z2795,(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R (R Z7033 u64 64) u128 128),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,(R Z2046 u111 111),(R u43 Z3018 43),(R (R Z4765 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5122 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1354 u94 94),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u109 Z2357 109),Z3495⟩,⟨⟨(R u65 Z440 65),Z5219,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1534 30),Z7759,(R u30 Z1534 30),(R u30 Z1534 30)⟩,(R Z2651 u20 20),Z3811⟩,⟨⟨Z823,(R Z6776 u16 16),Z823,Z823⟩,(R (R Z1863 u40 40) u44 44),(R Z2839 u87 87),(R (R Z4170 u14 14) u78 78)⟩,⟨⟨(R u88 Z1124 88),(R (R (R Z7162 u40 40) u64 64) u128 128),(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z2089,(R u109 Z3134 109),(R (R Z4904 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4965,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1239 84) 88),(R (R Z7247 u64 64) u128 128),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,Z2201,(R Z3234 u64 64)⟩,⟨⟨(R Z297 u78 78),(R (R Z5154 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1416,(R Z7475 u40 40),Z1416,Z1416⟩,(R u113 Z2507 113),Z3619⟩,⟨⟨(R u43 Z525 43),Z5609,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u23 Z1590 23),(R Z7835 u40 40),(R u23 Z1590 23),(R u23 Z1590 23)⟩,Z2734,Z3868⟩,⟨⟨(R u84 Z922 84),(R Z6925 u16 16),(R u84 Z922 84),(R u84 Z922 84)⟩,(R Z1966 u40 40),(R (R Z2942 u105 105) u123 123),Z4556⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5060 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1302 u93 93),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z1302 u93 93),(R Z1302 u93 93)⟩,(R u108 (R u107 Z2277 107) 108),Z3339⟩,⟨⟨Z341,(R (R Z5170 u14 14) u78 78),Z341,Z341⟩,⟨Z1445,Z7608,Z1445,Z1445⟩,(R u49 Z2525 49),Z3682⟩,⟨⟨Z618,Z5664,Z618,Z618⟩,(R u88 Z1668 88),Z2775,Z4032⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z6996,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,Z1993,Z2987,Z4749⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5096 u14 14) u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1321,(R Z7358 u16 16),Z1321,Z1321⟩,(R u109 Z2325 109),Z3434⟩,⟨⟨Z388,(R (R Z5186 u14 14) u78 78),Z388,Z388⟩,⟨(R u30 (R u29 Z1472 29) 30),(R (R Z7696 u64 64) u128 128),(R u30 (R u29 Z1472 29) 30),(R u30 (R u29 Z1472 29) 30)⟩,(R u113 Z2558 113),Z3756⟩,⟨⟨(R Z774 u111 111),(R Z6725 u40 40),(R Z774 u111 111),(R Z774 u111 111)⟩,Z1781,Z2815,(R (R Z4149 u14 14) u78 78)⟩,⟨⟨Z1095,(R (R Z7052 u64 64) u128 128),Z1095,Z1095⟩,Z2077,Z3067,Z4782⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5126 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1359 u94 94),(R (R Z7410 u64 64) u128 128),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u109 Z2363 109),Z3503⟩,⟨⟨Z463,Z5245,Z463,Z463⟩,⟨(R u29 (R u23 Z1574 23) 29),(R (R Z7768 u64 64) u128 128),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,Z2665,Z3826⟩,⟨⟨(R Z827 u78 78),(R (R Z6817 u64 64) u128 128),(R Z827 u78 78),(R Z827 u78 78)⟩,(R u108 Z1880 108),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z4177 u14 14) u78 78)⟩,⟨⟨(R u88 Z1133 88),(R (R Z7172 u64 64) u128 128),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2093,(R u109 Z3145 109),(R (R Z4911 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4988,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1243 88),(R (R Z7277 u64 64) u128 128),(R u88 Z1243 88),(R u88 Z1243 88)⟩,(R u43 Z2222 43),Z3252⟩,⟨⟨(R u23 Z306 23),(R (R Z5158 u14 14) u78 78),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1423,(R (R Z7487 u64 64) u128 128),Z1423,Z1423⟩,(R u113 Z2511 113),Z3639⟩,⟨⟨Z567,Z5624,Z567,Z567⟩,⟨Z1605,(R (R (R Z7842 u40 40) u64 64) u128 128),Z1605,Z1605⟩,Z2749,Z3880⟩,⟨⟨Z934,(R (R (R Z6931 u16 16) u64 64) u128 128),Z934,Z934⟩,Z1976,Z2959,Z4600⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5067 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1307,(R Z7321 u16 16),Z1307,Z1307⟩,(R u45 Z2299 45),Z3359⟩,⟨⟨(R Z349 u87 87),(R (R Z5174 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u84 Z1450 84),(R Z7618 u40 40),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u49 Z2529 49),Z3688⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5762,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,(R u113 (R u65 Z1723 65) 113),Z2779,Z4084⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z7015 u64 64) u128 128),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,(R Z2017 u40 40),Z2993,(R (R Z4756 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5100 u14 14) u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1327,(R (R Z7377 u16 16) u40 40),Z1327,Z1327⟩,Z2329,Z3460⟩,⟨⟨(R u88 Z393 88),(R (R Z5190 u14 14) u78 78),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u30 (R u29 Z1520 29) 30),(R (R Z7729 u64 64) u128 128),(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,(R u113 Z2602 113),Z3761⟩,⟨⟨Z809,(R Z6742 u40 40),Z809,Z809⟩,Z1837,Z2821,(R (R Z4154 u14 14) u78 78)⟩,⟨⟨(R u30 Z1103 30),(R (R Z7081 u64 64) u128 128),(R u30 Z1103 30),(R u30 Z1103 30)⟩,Z2081,(R (R Z3077 u44 44) u64 64),Z4835⟩⟩,⟨⟨⟨Z251,(R (R Z5132 u14 14) u78 78),Z251,Z251⟩,⟨Z1381,(R (R Z7422 u64 64) u128 128),Z1381,Z1381⟩,(R u45 (R u43 Z2395 43) 45),Z3553⟩,⟨⟨(R Z484 u14 14),Z5295,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1578,(R Z7805 u40 40),Z1578,Z1578⟩,Z2675,Z3831⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z6873 u40 40) u64 64) u128 128),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u45 Z1892 45),Z2869,(R (R Z4182 u14 14) u78 78)⟩,⟨⟨(R Z1146 u94 94),(R Z7185 u16 16),(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2098,(R u30 Z3178 30),(R (R Z4915 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23808 ok23808)
