import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s34067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1711436586065690716) (lf 1071986466303623276) (lf 57349)) (node (lf 1302683) (lf 12886237248) (lf 1302683) (lf 1302683)) (node (lf 1126004373065187482) (lf 9298059819944828796958) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2056395) (lf 90169349013516) (lf 2056395) (lf 2056395))) (node (node (lf 79791760533807327459983364) (lf 3522845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035920284480454790) (lf 774698303697944592) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14295801989) (lf 113262583201856) (lf 14295801989) (lf 14295801989)) (node (lf 7852564517) (lf 93468420816916) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961376916589078724614) (lf 3359063) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 59926403964965) (lf 9371657641756916432920) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472298741900) (lf 9372081019704308629600) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1941613) (lf 129754989854828) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 864780748316999696) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 954857684640038940) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834406084) (lf 846753704886501384) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132506789224625) (lf 114360350015526) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1335443) (lf 14093884496544365527102) (lf 1335443) (lf 1335443)) (node (lf 105014166282395) (lf 17046683683) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114341567) (lf 116559507521576) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 1062952875548573708) (lf 794719) (lf 794719))) (node (node (lf 110511187435657) (lf 3326247) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999397) (lf 9297915697060171284496) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166948361) (lf 139651802185806) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 103365100175396) (lf 7449927719) (lf 7449927719))) (node (node (lf 13892837519) (lf 3228003) (lf 13892837519) (lf 13892837519)) (node (lf 130304007577765) (lf 113259898847256) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092016033906830) (lf 14161182740) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177901) (lf 7674593222366639472676) (lf 16175177901) (lf 16175177901))) (node (node (lf 2080579607) (lf 1135014318682636312) (lf 2080579607) (lf 2080579607)) (node (lf 12953460881) (lf 1135012667535654940) (lf 12953460881) (lf 12953460881)) (node (lf 2023641) (lf 6125057697579801018376) (lf 2023641) (lf 2023641)) (node (lf 1675407238955417700) (lf 1098981674580869162) (lf 1675407238955417700) (lf 1675407238955417700)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 123705863905425) (lf 1135014321366990912) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691421873) (lf 9371900844932887904296) (lf 106115691421873) (lf 106115691421873)) (node (lf 8302034753247350751392) (lf 765699907113009166) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11476770955) (lf 3375425) (lf 11476770955) (lf 11476770955)) (node (lf 101716705222821) (lf 139647641436176) (lf 101716705222821) (lf 101716705222821)) (node (lf 7969930299079227113608) (lf 9371846814931498893376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960349040680) (lf 11141382182) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10035389090457605734408) (lf 3342703) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11879669903) (lf 8855364980474223640600) (lf 11879669903) (lf 11879669903)) (node (lf 16174948559) (lf 122608164323366) (lf 16174948559) (lf 16174948559)) (node (lf 16175194343) (lf 8560118002699601379364) (lf 16175194343) (lf 16175194343))) (node (node (lf 10330428896601853558792) (lf 138551552344092) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825623079) (lf 1144030862041055260) (lf 3825623079) (lf 3825623079)) (node (lf 6510288969) (lf 101164197019656) (lf 6510288969) (lf 6510288969)) (node (lf 2089207) (lf 1062952877964492848) (lf 2089207) (lf 2089207)))) (node (node (node (lf 11208302727) (lf 3326223) (lf 11208302727) (lf 11208302727)) (node (lf 55528357437477) (lf 1135039055815114787) (lf 55528357437477) (lf 55528357437477)) (node (lf 581699) (lf 7600959372857044434988) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 127552879132686) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743115) (lf 3424585) (lf 95117487743115) (lf 95117487743115)) (node (lf 1342096881098178570) (lf 10200776728) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 13624713357) (lf 9371954905720602493000) (lf 13624713357) (lf 13624713357)) (node (lf 15638012073) (lf 1098975076840013872) (lf 15638012073) (lf 15638012073))) (node (node (lf 114910844559501) (lf 3441021) (lf 114910844559501) (lf 114910844559501)) (node (lf 16040386703) (lf 927828389891653660) (lf 16040386703) (lf 16040386703)) (node (lf 132505178546321) (lf 130856045215854) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722695761) (lf 846773498109362214) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 119307817394313) (lf 1144021518340046878) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115288604825) (lf 8264916051025648255006) (lf 106115288604825) (lf 106115288604825)) (node (lf 680011) (lf 747685508469276684) (lf 680011) (lf 680011)) (node (lf 8523849851) (lf 114361557975096) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1106053) (lf 139105067180221) (lf 16376103028) (lf 1106053)) (node (lf 10478164980977407000588) (lf 13826023502) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559213) (lf 8855392005370522796062) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 8707628891700623392780) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605869320014209028) (lf 3473695) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 22542605918217) (lf 927820693310242832) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302181895) (lf 138551351017536) (lf 5302181895) (lf 5302181895)) (node (lf 15638241477) (lf 882808890990297108) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365067) (lf 3490135) (lf 87420906365067) (lf 87420906365067)) (node (lf 59926672416781) (lf 9297915701458217795608) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465414) (lf 116009215295500) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429734148749317144620) (lf 936853186835775550) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 46731190542357) (lf 1144003925214478352) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124835161333661736) (lf 13422362652) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9003002017000365523092) (lf 846754804398145544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919390896) (lf 846773498377797674) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 872488965) (lf 1148555360443547838) (lf 872488965) (lf 872488965)) (node (lf 8191075032088930599054) (lf 900825489529700416) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564831) (lf 139649252048936) (lf 1564831) (lf 1564831)) (node (lf 1843423) (lf 7674701295563557027852) (lf 1843423) (lf 1843423))) (node (node (lf 7379382255801213173892) (lf 3309867) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128457) (lf 7822194185559232315408) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135164195684672269221896) (lf 139652204838996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 1071946882005975076) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854093) (lf 3211625) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915460010125) (lf 138548666662936) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523123217) (lf 14161510560) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298240007368016167084) (lf 846770199440212004) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 188435) (lf 107213658325020) (lf 188435) (lf 188435)) (node (lf 97318390276241) (lf 1008916274136809500) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728663) (lf 8560027915313891016712) (lf 1728663) (lf 1728663)) (node (lf 16443662549) (lf 114360618450986) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221601413) (lf 3227913) (lf 13221601413) (lf 13221601413)) (node (lf 1008894837821472912) (lf 1080973874818842696) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115691323553) (lf 9372080988917983051816) (lf 106115691323553) (lf 106115691323553)) (node (lf 843877) (lf 846767998940528654) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3506497) (lf 1155085) (lf 1155085)) (node (lf 128105521160357) (lf 8855301925681393827856) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443753096) (lf 9298086860234290741312) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960214593576) (lf 882798996190953514) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 114908697059469) (lf 3457393) (lf 114908697059469) (lf 114908697059469)) (node (lf 16040468647) (lf 9371900836136794882072) (lf 16040468647) (lf 16040468647)) (node (lf 114912858284177) (lf 950367285326413872) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114718443) (lf 936852087592583204) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330573028832560971784) (lf 878296495940796446) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228276263) (lf 1135039055815114780) (lf 4228276263) (lf 4228276263)) (node (lf 14564368585) (lf 1044938476770623496) (lf 14564368585) (lf 14564368585)) (node (lf 16577896681) (lf 8707718983484380266544) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13355835527) (lf 3457297) (lf 13355835527) (lf 13355835527)) (node (lf 95119098552453) (lf 1144046259834699888) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 9298059827641410191404) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 747685509006147604) (lf 1925315) (lf 1925315))) (node (node (lf 9731940485) (lf 3457359) (lf 9731940485) (lf 9731940485)) (node (lf 1342130965958639626) (lf 954846689523630104) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15906611409) (lf 9298113889528636407886) (lf 15906611409) (lf 15906611409)) (node (lf 7315742763) (lf 11946688562) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844690577) (lf 3408255) (lf 114910844690577) (lf 114910844690577)) (node (lf 1071953479747289230) (lf 1134993975837704220) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 942163) (lf 1540191) (lf 942163) (lf 942163)) (node (lf 13577312605488510992464) (lf 846774597621006374) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7969714099905612644488) (lf 954855490918711336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105565532782744) (lf 109961766567966) (lf 105565532782744) (lf 105565532782744)) (node (lf 614427) (lf 103364831576076) (lf 614427) (lf 614427)) (node (lf 16980599027) (lf 936856487249707076) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1597573) (lf 1139548161054703804) (lf 127557308317776) (lf 1597573)) (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (node (lf 138551351550124) (lf 9298167906335885885470) (lf 138551351550124) (lf 138551351550124)) (node (lf 6241820701) (lf 7010555458514021908492) (lf 6241820701) (lf 6241820701))) (node (node (lf 92919001325703) (lf 3195173) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727649128487) (lf 1143993478645252112) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490512007) (lf 123158724870216) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 8781532965983954173972) (lf 15906676901) (lf 15906676901))) (node (node (lf 113809185431687) (lf 3408225) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318390292621) (lf 7379472332187444281368) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644899552838074382) (lf 14966423564) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873069) (lf 1044949473497514064) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 83572884127876) (lf 878296495538143256) (lf 83572884127876) (lf 83572884127876)) (node (lf 91882494649641645356941328) (lf 16107044892) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 778263) (lf 747685508200841224) (lf 778263) (lf 778263)) (node (lf 7852679219) (lf 846777896424374314) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1409392645) (lf 3162371) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 954870336271843392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 8265006128515753967656) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 107761535320076) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793767399556) (lf 3211569) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 92919941079177) (lf 9371720687753653223440) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 138554572243056) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 801732003874881574) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398543) (lf 3178861) (lf 44533509398543) (lf 44533509398543)) (node (lf 6936768500368374268044) (lf 8265006119719660945432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192777) (lf 127557510103144) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324303) (lf 846773497975144484) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671562903) (lf 1597468) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833297) (lf 954876376337989660) (lf 132503030833297) (lf 132503030833297)) (node (lf 2023623) (lf 8560036922513145774088) (lf 2023623) (lf 2023623)) (node (lf 1135041812513980628) (lf 134151828045866) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 7231862348606289805445) (lf 3195149) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1008911880453030032) (lf 1008922877850550356) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115288670369) (lf 116559775957036) (lf 106115288670369) (lf 106115288670369)) (node (lf 843843) (lf 855787292823371790) (lf 843843) (lf 843843))) (node (node (lf 15944059559941) (lf 3195205) (lf 15944059559941) (lf 15944059559941)) (node (lf 128104984289417) (lf 9298086833846011674640) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695947) (lf 9371900858127027437632) (lf 1695947) (lf 1695947)) (node (lf 15638257833) (lf 11409817642) (lf 15638257833) (lf 15638257833))) (node (node (lf 97317584773263) (lf 3277173) (lf 97317584773263) (lf 97317584773263)) (node (lf 12819194023) (lf 9298239960631389061144) (lf 12819194023) (lf 12819194023)) (node (lf 15101206729) (lf 116011094655026) (lf 15101206729) (lf 15101206729)) (node (lf 9372026984762366017742) (lf 12617809956) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88520954929289) (lf 900827138461597726) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512781245633052694) (lf 7084306415907579953182) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1843417) (lf 114358336749576) (lf 1843417) (lf 1843417)) (node (lf 15638143161) (lf 129754184122416) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1122313) (lf 3408153) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 83572547584016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 9371873825534146887724) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8929278100447367282850) (lf 855771900063236116) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3293521) (lf 1171471) (lf 1171471)) (node (lf 11611234443) (lf 6198817661073102192664) (lf 11611234443) (lf 11611234443)) (node (lf 14832672909) (lf 8855446078252865290324) (lf 14832672909) (lf 14832672909)) (node (lf 16846266603) (lf 1044936279357980728) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674638256168252850312) (lf 3539327) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1450033) (lf 900812289282998300) (lf 1450033) (lf 1450033)) (node (lf 1990867) (lf 14161576004) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 101166210285606) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7969822190145161560200) (lf 1144006675268616232) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12684976283) (lf 131951999451166) (lf 12684976283) (lf 12684976283)) (node (lf 2056413) (lf 1098966279404814348) (lf 2056413) (lf 2056413)) (node (lf 17114816747) (lf 13154877508) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1597575) (lf 1139544861982818492) (lf 130857722298476) (lf 1597575)) (node (lf 10551960982613777367054) (lf 16912449571) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956063) (lf 9372080983420424912926) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980386013) (lf 846777894411108364) (lf 16980386013) (lf 16980386013))) (node (node (lf 92918464454789) (lf 3162407) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339370061861) (lf 9371657637358869921808) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 116562057658446) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 765702107344224292) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671480971) (lf 3514795) (lf 10671480971) (lf 10671480971)) (node (lf 130303739125925) (lf 9297933715856727310360) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297862) (lf 950356288330924052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177957) (lf 15839002732) (lf 16175177957) (lf 16175177957))) (node (node (lf 116558232961156) (lf 900827138058944536) (lf 116558232961156) (lf 116558232961156)) (node (lf 16174686381) (lf 927847081589604380) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038938879508502) (lf 936836692550746120) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9224480056519836713138) (lf 936852087995236394) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910161) (lf 1080969474624847936) (lf 106113677910161) (lf 106113677910161)) (node (lf 175926223028280) (lf 9298059825442386935848) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 130851279847436) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2885804043) (lf 3359031) (lf 2885804043) (lf 2885804043)) (node (lf 128104984289447) (lf 116557896908816) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595131529) (lf 7822320312737077985344) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 1044926383753330726) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398537) (lf 3342701) (lf 44533509398537) (lf 44533509398537)) (node (lf 8707709974640019669132) (lf 8855337958876459368472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632502259728) (lf 1826976) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140203907735787) (lf 8707655926492527198244) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 711652314142883974) (lf 116561319460892) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8855301943827363070096) (lf 1144027563506122780) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1777753) (lf 846773496096096264) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 101166881374256) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 2617368583) (lf 3162383) (lf 2617368583) (lf 2617368583)) (node (lf 1351843) (lf 1144037459110920227) (lf 1351843) (lf 1351843)) (node (lf 869299194305052832) (lf 139649520484396) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925349) (lf 1062952875682791438) (lf 1925349) (lf 1925349))) (node (node (lf 9887652990688889487364) (lf 3342661) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8560081976655523119240) (lf 9372026932528314974224) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15772246155) (lf 9298239982621621616704) (lf 15772246155) (lf 15772246155)) (node (lf 128108474212521) (lf 882802294725836848) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97316510998665) (lf 3219847) (lf 97316510998665) (lf 97316510998665)) (node (lf 16040583339) (lf 774706000279355420) (lf 16040583339) (lf 16040583339)) (node (lf 15101206673) (lf 116012436914256) (lf 15101206673) (lf 15101206673)) (node (lf 62129856946225) (lf 129753378816036) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715631349909) (lf 1080950779503992862) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543129) (lf 94568603549726) (lf 4362543129) (lf 4362543129)) (node (lf 1777817) (lf 720657313635139596) (lf 1777817) (lf 1777817)) (node (lf 1108019664322756792) (lf 936852088934760504) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 40133852274697) (lf 3375389) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144904496058220550) (lf 9297843639466133225488) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15369576645) (lf 9371900847131911159852) (lf 15369576645) (lf 15369576645)) (node (lf 7852630117) (lf 10738630676) (lf 7852630117) (lf 7852630117))) (node (node (lf 43431850270727) (lf 3424597) (lf 43431850270727) (lf 43431850270727)) (node (lf 26941055131685) (lf 7822131139562495524888) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280788394124) (lf 9372026969911710318676) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040943819) (lf 104466222415934) (lf 16040943819) (lf 16040943819))) (node (node (lf 82814444134824463330082835) (lf 774708755769425936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416605713) (lf 1134999473395925020) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632900) (lf 720652915320127496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074417) (lf 1044938478783889446) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1946378251) (lf 954857689941966892) (lf 1946378251) (lf 1946378251)) (node (lf 12013887643) (lf 7822284265248361283614) (lf 12013887643) (lf 12013887643)) (node (lf 1826971) (lf 846766899294666764) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 13960183888) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 90117) (lf 1711436585663037532) (lf 1099008064067895404) (lf 90117)) (node (lf 1269907) (lf 12885450816) (lf 1269907) (lf 1269907)) (node (lf 1126004373065121946) (lf 7822347315643144585246) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1663131) (lf 846767998806310924) (lf 1663131) (lf 1663131))) (node (node (lf 79791760605864921497911300) (lf 3359007) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 9663905808) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 116561118134336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 846773496901402644) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961593089371192508422) (lf 3408215) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 59926403964941) (lf 92369177608216) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 9372081028500401651824) (lf 1695823) (lf 1695823)) (node (lf 68726792478765) (lf 130854501482606) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 15944596496403) (lf 878307490117713936) (lf 15944596496403) (lf 15944596496403)) (node (lf 62125695639569) (lf 1080958476085461020) (lf 62125695639569) (lf 62125695639569)) (node (lf 8117540287063797563540) (lf 7231754255613330292744) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 127554489745446) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1597587) (lf 14093884494345342271550) (lf 1597587) (lf 1597587)) (node (lf 88521357582479) (lf 17046986878) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575583) (lf 123156577386536) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 1071960074803331084) (lf 778319) (lf 778319))) (node (node (lf 110512261177481) (lf 3162411) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112224777) (lf 94567664025616) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 123159530176596) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 882795697656070180) (lf 7986798631) (lf 7986798631))) (node (node (lf 7600770206283894702214) (lf 3309923) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915728511117) (lf 116558433779736) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 116009483894820) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 8560036937906308562980) (lf 16980484325) (lf 16980484325))) (node (node (lf 1677910023) (lf 1144003925751349272) (lf 1677910023) (lf 1677910023)) (node (lf 16174817457) (lf 1144019866924613660) (lf 16174817457) (lf 16174817457)) (node (lf 1777815) (lf 6493992579054663139336) (lf 1777815) (lf 1777815)) (node (lf 1675403390463279188) (lf 12617859114) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454617) (lf 1144021520621748288) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691421857) (lf 8855446054063609479208) (lf 106115691421857) (lf 106115691421857)) (node (lf 1013431976714764448) (lf 792721504877281294) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 13624254603) (lf 3408193) (lf 13624254603) (lf 13624254603)) (node (lf 97318121808009) (lf 7379562399781945344016) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560226109437932765320) (lf 7822347334334842257472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 792727003643379754) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 79724190736521) (lf 3375473) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040468651) (lf 9298086838244058185752) (lf 16040468651) (lf 16040468651)) (node (lf 14027448465) (lf 14161362986) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735759) (lf 101166076067876) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10330573011789929414664) (lf 139651063988252) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228325415) (lf 1080987063388209180) (lf 4228325415) (lf 4228325415)) (node (lf 6510288921) (lf 855787292420718600) (lf 6510288921) (lf 6510288921)) (node (lf 2023655) (lf 1071960077219250224) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13355786375) (lf 3375377) (lf 13355786375) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 1135039055815114819) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 7822320301741961707564) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 129751902421006) (lf 1892547) (lf 1892547))) (node (node (lf 9731940491) (lf 3457353) (lf 9731940491) (lf 9731940491)) (node (lf 1342130966025822242) (lf 864774695634042904) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 15906463885) (lf 9372026963314640552008) (lf 15906463885) (lf 15906463885)) (node (lf 8855486620552901755048) (lf 11812470832) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 97317584773257) (lf 3506557) (lf 97317584773257) (lf 97317584773257)) (node (lf 16040583311) (lf 954849988058529820) (lf 16040583311) (lf 16040583311)) (node (lf 132506252353681) (lf 134154580099188) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695729) (lf 7674638259462424887334) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 119309428072601) (lf 11275624488) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953526441) (lf 9297933719155262193694) (lf 12953526441) (lf 12953526441)) (node (lf 1007699) (lf 765699906978791436) (lf 1007699) (lf 1007699)) (node (lf 8523833459) (lf 882809993186279486) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1138821) (lf 139104664527037) (lf 130854635290686) (lf 1138821)) (node (lf 1279072873654468628) (lf 14228676692) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 16980123837) (lf 9298113863140357341214) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 9002776796880513089548) (lf 8389402717) (lf 8389402717))) (node (node (lf 84122371432583) (lf 3490079) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241189) (lf 1008885487810871312) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 139650862661696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 936852086518841364) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956875) (lf 3539287) (lf 9731956875) (lf 9731956875)) (node (lf 59926403915789) (lf 9371702677753190219800) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 116011094343692) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788191944845590572) (lf 12751994942) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 46731190509573) (lf 1144021517400522768) (lf 46731190509573) (lf 46731190509573)) (node (lf 11216124826914660876304) (lf 13825064988) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 729159) (lf 8781289765007005958152) (lf 729159) (lf 729159)) (node (lf 1085498367650955440) (lf 7674638261661448142890) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1409359877) (lf 1148555359906676926) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843104918) (lf 900827140743299136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2089151) (lf 7379562412976084877352) (lf 2089151) (lf 2089151)) (node (lf 1827023) (lf 8707718963693170966540) (lf 1827023) (lf 1827023))) (node (node (lf 7379454313395251101828) (lf 3326251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 8264916043329066860560) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877768) (lf 131956428636256) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 11007164452) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 3228009) (lf 44531361898509) (lf 44531361898509)) (node (lf 130304812884133) (lf 139648178307096) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192783) (lf 14966816928) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 8707628904894762926116) (lf 1957999) (lf 1957999))) (node (node (lf 253975) (lf 286748) (lf 253975) (lf 253975)) (node (lf 132503030833321) (lf 1080973869248479260) (lf 132503030833321) (lf 132503030833321)) (node (lf 1827015) (lf 90169080578056) (lf 1827015) (lf 1827015)) (node (lf 16980549861) (lf 127554758180906) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 11074183301) (lf 11074183301)) (node (lf 1008911880453079192) (lf 1135017070347386952) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557171377) (lf 105564659515436) (lf 106115557171377) (lf 106115557171377)) (node (lf 876645) (lf 846770197963816974) (lf 876645) (lf 876645))) (node (node (lf 15944059559947) (lf 3522881) (lf 15944059559947) (lf 15944059559947)) (node (lf 128104447385737) (lf 9298023783451228373008) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 8265096213702441074752) (lf 1663051) (lf 1663051)) (node (lf 16175145191) (lf 1044928582776586282) (lf 16175145191) (lf 16175145191))) (node (node (lf 88520417992841) (lf 3482023) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819243151) (lf 8855446045267516456984) (lf 12819243151) (lf 12819243151)) (node (lf 132506252353743) (lf 1098994319367241776) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718439) (lf 1044938478649671716) (lf 17114718439) (lf 17114718439))) (node (node (lf 88520954929301) (lf 10940039198) (lf 88520954929301) (lf 88520954929301)) (node (lf 7986470963) (lf 1144046255204073500) (lf 7986470963) (lf 7986470963)) (node (lf 1777877) (lf 1062952875280138248) (lf 1777877) (lf 1777877)) (node (lf 16577798329) (lf 107763951239216) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 11208417415) (lf 3522833) (lf 11208417415) (lf 11208417415)) (node (lf 125905692598437) (lf 1144052856904466556) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042054213) (lf 9371846803936382615596) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925283) (lf 765699907515662356) (lf 1925283) (lf 1925283))) (node (node (lf 11611021453) (lf 3490127) (lf 11611021453) (lf 11611021453)) (node (lf 1417387) (lf 1080947480969052184) (lf 1417387) (lf 1417387)) (node (lf 14832771213) (lf 9371900865823608832078) (lf 14832771213) (lf 14832771213)) (node (lf 7449960491) (lf 103366442352696) (lf 7449960491) (lf 7449960491))) (node (node (lf 6493974569610265067656) (lf 3441023) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1071961176731369614) (lf 1144001175226662940) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 679955) (lf 1827004) (lf 679955) (lf 679955)) (node (lf 13577312605488510795824) (lf 846777896155938854) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7969822190145161576596) (lf 954870334661230632) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819341491) (lf 113260301500446) (lf 12819341491) (lf 12819341491)) (node (lf 1007643) (lf 882793497290637324) (lf 1007643) (lf 1007643)) (node (lf 16980599019) (lf 1044942878306795588) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1138823) (lf 1139548161054572732) (lf 129756331606096) (lf 1138823)) (node (lf 10551960965571011592206) (lf 15033983072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 9371954882630858309662) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 7674638245168773726220) (lf 8389369885) (lf 8389369885))) (node (node (lf 110511187370119) (lf 3227941) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833174537) (lf 86871082516496) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503843527) (lf 131954818023496) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 129752305074196) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671497359) (lf 3440993) (lf 10671497359) (lf 10671497359)) (node (lf 130304007577771) (lf 7600833261072361553944) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405666967751) (lf 116011094360078) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484331) (lf 1062977066146562152) (lf 16980484331) (lf 16980484331))) (node (node (lf 954846693886673028) (lf 10939990040) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11879686313) (lf 16912449564) (lf 11879686313) (lf 11879686313)) (node (lf 974919) (lf 765699906710355976) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 7674674290458467172394) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483134469) (lf 3195139) (lf 2483134469) (lf 2483134469)) (node (lf 88521357598865) (lf 1008911880586788928) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738356228145) (lf 8855301938875533361192) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 114358605185036) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3244337) (lf 1138699) (lf 1138699)) (node (lf 128104447402149) (lf 105562780467216) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 139654083887216) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 828753601639153702) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175837705) (lf 3195245) (lf 26939175837705) (lf 26939175837705)) (node (lf 8707709976289488486564) (lf 9298023787849274884120) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750363153) (lf 129756533358700) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438291535) (lf 7010555471708161441828) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10268893319) (lf 107215269134364) (lf 10268893319) (lf 10268893319)) (node (lf 132504104607913) (lf 1008919572671741980) (lf 132504104607913) (lf 132504104607913)) (node (lf 1630359) (lf 91268592222216) (lf 1630359) (lf 1630359)) (node (lf 2023543) (lf 97868346441776) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1006706695) (lf 3244301) (lf 1006706695) (lf 1006706695)) (node (lf 303139) (lf 1080980471888609364) (lf 303139) (lf 303139)) (node (lf 7121298999747529801888) (lf 123156845821996) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 942115) (lf 882808890587643918) (lf 942115) (lf 942115))) (node (node (lf 24740957921293) (lf 3227973) (lf 24740957921293) (lf 24740957921293)) (node (lf 128105521160329) (lf 8855446040869469945872) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925323) (lf 8855446067257749012544) (lf 1925323) (lf 1925323)) (node (lf 128108608430249) (lf 828759099197292592) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114909770817679) (lf 3252619) (lf 114909770817679) (lf 114909770817679)) (node (lf 11476983951) (lf 9372026936926361485336) (lf 11476983951) (lf 11476983951)) (node (lf 16174948553) (lf 14161428530) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 8707718976887310499876) (lf 1974385) (lf 1974385))) (node (node (lf 101715631349911) (lf 954870333990141982) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437512784544570589206) (lf 7379454321087469649950) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 15101272217) (lf 129751499767816) (lf 15101272217) (lf 15101272217)) (node (lf 135256306680024) (lf 134152230699056) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 13745036271623) (lf 3424537) (lf 13745036271623) (lf 13745036271623)) (node (lf 1026913085091496068) (lf 7379382255796850196496) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115941660810297348) (lf 8265096202707324796972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1044923084413141012) (lf 7315726437) (lf 7315726437))) (node (node (lf 17043571204107) (lf 3342673) (lf 17043571204107) (lf 17043571204107)) (node (lf 1400971) (lf 6346391613663047041048) (lf 1400971) (lf 1400971)) (node (lf 15906414733) (lf 9298167936022699835476) (lf 15906414733) (lf 15906414733)) (node (lf 15906726091) (lf 1062950677867495480) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674638256168252833928) (lf 878285499884830736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416605737) (lf 927833887449874460) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 1099008065611399276) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 855787294433984550) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269787) (lf 11544059948) (lf 1269787) (lf 1269787)) (node (lf 16845873323) (lf 138549069316126) (lf 16845873323) (lf 16845873323)) (node (lf 1810587) (lf 10738565132) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 1044949475376562256) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204363) (lf 2089087) (lf 134156391448686) (lf 1204363)) (node (lf 86441664369572064459407374) (lf 16912769148) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 94569274638376) (lf 8523341855) (lf 8523341855)) (node (lf 1810645) (lf 882808890453426188) (lf 1810645) (lf 1810645))) (node (node (lf 110510650499205) (lf 3211559) (lf 110510650499205) (lf 110510650499205)) (node (lf 26940786647049) (lf 92368640737296) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 123159127523406) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 792723705108496420) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124955787) (lf 3539297) (lf 113810124955787) (lf 113810124955787)) (node (lf 130303739125901) (lf 9371720692151699734552) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191291231262545068174) (lf 116011094409236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823917) (lf 6494001601647080685604) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 116558434312324) (lf 954870333587488792) (lf 116558434312324) (lf 116558434312324)) (node (lf 12953460905) (lf 954868679756480540) (lf 12953460905) (lf 12953460905)) (node (lf 1777875) (lf 1044923083607834632) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 1044938479052324906) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630814725) (lf 3293443) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954577) (lf 1080969471201927232) (lf 123705863954577) (lf 123705863954577)) (node (lf 175926223028272) (lf 8855364989270316662824) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 134149814779916) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 5033287691) (lf 3424567) (lf 5033287691) (lf 5033287691)) (node (lf 101716168335497) (lf 123154966773776) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035209) (lf 8265042170506912530496) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454227529) (lf 1062940782262845478) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10035389073414974177288) (lf 3162479) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8707709976289488437388) (lf 9371846792941266337816) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716465226540187664) (lf 116011094540324) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194347) (lf 96768029491236) (lf 16175194347) (lf 16175194347))) (node (node (lf 1253401) (lf 123158389325852) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 1008922871206674460) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 8560081958509419560968) (lf 6510288981) (lf 6510288981)) (node (lf 1040503) (lf 882808892869345328) (lf 1040503) (lf 1040503)))) (node (node (node (lf 4765048839) (lf 3211535) (lf 4765048839) (lf 4765048839)) (node (lf 1368227) (lf 1144037461594194016) (lf 1368227) (lf 1368227)) (node (lf 869299194036617376) (lf 7822284272944942678060) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1990885) (lf 1071960074937548814) (lf 1990885) (lf 1990885))) (node (node (lf 9887652997286160605194) (lf 3162439) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8560118009301034123400) (lf 9372080975723843518480) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906513099) (lf 9372081002112122585152) (lf 15906513099) (lf 15906513099)) (node (lf 16175145161) (lf 936845490254381104) (lf 16175145161) (lf 16175145161))) (node (node (lf 114908697043081) (lf 3375485) (lf 114908697043081) (lf 114908697043081)) (node (lf 16040419471) (lf 10603446300) (lf 16040419471) (lf 16040419471)) (node (lf 16174948497) (lf 122609506680912) (lf 16174948497) (lf 16174948497)) (node (lf 62129856913489) (lf 134151425392676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101715094446217) (lf 1080971123556745246) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825541145) (lf 7379472335485979164702) (lf 3825541145) (lf 3825541145)) (node (lf 761931) (lf 846758103201513484) (lf 761931) (lf 761931)) (node (lf 135255501242552) (lf 1071960077756121144) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 40134926016521) (lf 3391773) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766215) (lf 9371630615761105649680) (lf 11342766215) (lf 11342766215)) (node (lf 13490495621) (lf 9298167914032467279916) (lf 13490495621) (lf 13490495621)) (node (lf 7315693637) (lf 846766899831537684) (lf 7315693637) (lf 7315693637))) (node (node (lf 43432789811215) (lf 3473749) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941055131661) (lf 8264852997332330070040) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963874826322060) (lf 9372081013107238862932) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040943787) (lf 107764757299268) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 878296495001272336) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 1144006672784883740) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762089264516544363790356) (lf 6051162634893771505672) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 1071960076548161574) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080595987) (lf 954870334929666092) (lf 2080595987) (lf 2080595987)) (node (lf 16845791403) (lf 8265006123018195828766) (lf 16845791403) (lf 16845791403)) (node (lf 1728715) (lf 7010501415318493364236) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347548) (lf 1062977068025610344) (lf 14020088513050675347548) (lf 14020088513050675347548)))))) (node (node (node (node (node (lf 90119) (lf 139105067245805) (lf 15839232108) (lf 90119)) (node (lf 1269899) (lf 13087801408) (lf 1269899) (lf 1269899)) (node (lf 1126003272882405530) (lf 9298086841542593069086) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2056347) (lf 6494019602851450667020) (lf 2056347) (lf 2056347))) (node (node (lf 79791760605869319544422404) (lf 3408159) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786663461) (lf 864770297587531792) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 123158187999296) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 96766955749396) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961593097067841052678) (lf 3424599) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 26941055082509) (lf 7084306412609045069848) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806735) (lf 116011094310920) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930605) (lf 134153036365940) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46731190509587) (lf 1080953530431176720) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446929) (lf 1144008871808172060) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002018649834406036) (lf 76974940848136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587504) (lf 129753513033766) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 7158066364012550996100) (lf 115457101795695841518534718) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105014166282383) (lf 17046683715) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114341567) (lf 131952670539816) (lf 17114341567) (lf 17114341567)) (node (lf 1040479) (lf 1098981672567603212) (lf 1040479) (lf 1040479))) (node (node (lf 110512261243017) (lf 3195179) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061833) (lf 7379472327789397770256) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874249) (lf 131955623329876) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 936838893184614436) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 3342691) (lf 1187857) (lf 1187857)) (node (lf 130304812916909) (lf 123155503644696) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750412361) (lf 122606553661476) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676909) (lf 91270471270436) (lf 15906676909) (lf 15906676909))) (node (node (lf 204823) (lf 1144021517937393688) (lf 204823) (lf 204823)) (node (lf 16174686353) (lf 927851479636181020) (lf 16174686353) (lf 16174686353)) (node (lf 1728711) (lf 846766899026231304) (lf 1728711) (lf 1728711)) (node (lf 13724936101522781798484) (lf 7674701312056231444522) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 10000375941) (lf 3178761) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454609) (lf 954873085252239432) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691389105) (lf 9371954888128416448552) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714698912) (lf 10738581518) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 11476885643) (lf 3440961) (lf 11476885643) (lf 11476885643)) (node (lf 128104984289445) (lf 7600923328666862616592) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262138234951729288) (lf 8265069192104676802624) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282128667113555558440) (lf 828755800662409258) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 88520417992845) (lf 3408241) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819243175) (lf 8265096191712208519192) (lf 12819243175) (lf 12819243175)) (node (lf 123709085573321) (lf 14966669354) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114734831) (lf 855787294299766820) (lf 17114734831) (lf 17114734831))) (node (node (lf 10330573028832560988180) (lf 878294296917508126) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228325399) (lf 1135030259721961500) (lf 4228325399) (lf 4228325399)) (node (lf 5973286937) (lf 882808890184990728) (lf 5973286937) (lf 5973286937)) (node (lf 17114783987) (lf 1098981674983522352) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 10134610055) (lf 3408145) (lf 10134610055) (lf 10134610055)) (node (lf 10773348921001831055364) (lf 1135039060579942512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630403) (lf 8265042159511796252716) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 130851414065166) (lf 1892515) (lf 1892515))) (node (node (lf 11610988683) (lf 3359055) (lf 11610988683) (lf 11610988683)) (node (lf 10994736873683535806474) (lf 900803493189877784) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15906513093) (lf 8265096221399022469198) (lf 15906513093) (lf 15906513093)) (node (lf 1925227) (lf 1044932980823097394) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817673) (lf 3359103) (lf 114909770817673) (lf 114909770817673)) (node (lf 855780697633505422) (lf 1008893184392282140) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8855446076609906933904) (lf 1540179) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722499121) (lf 8560081975002093977638) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119309428007049) (lf 864783498371137576) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526425) (lf 9371720695450234617886) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 792721504743063564) (lf 679963) (lf 679963)) (node (lf 8523833451) (lf 1071961177536184382) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1204357) (lf 139104664395965) (lf 129755526299716) (lf 1204357)) (node (lf 1279072873654468620) (lf 15033172003) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 16980091053) (lf 9371900839435329765406) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 93467883945996) (lf 6510321693) (lf 6510321693))) (node (node (lf 92918464454791) (lf 3522847) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061863) (lf 1080943082922541072) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893181639) (lf 113263120072776) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 1062952876085444628) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365063) (lf 3318163) (lf 87420906365063) (lf 87420906365063)) (node (lf 11068532859376786292772) (lf 94568200896536) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100949364644900102929465358) (lf 950367282910494732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 1062957274937262148) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108257235091) (lf 107212584484888) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124835161333661712) (lf 14227767324) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 974937) (lf 720657313366704136) (lf 974937) (lf 974937)) (node (lf 1085497268139327664) (lf 8707655929791062081578) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 2483101701) (lf 1148553160883421374) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140627843104910) (lf 927847087293972544) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 7600923341861002149928) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 104463000387596) (lf 2089183) (lf 2089183))) (node (node (lf 7379454317793297612932) (lf 3391789) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 8855211853688846254096) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 138553498501216) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 765703206855852070) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854089) (lf 3309929) (lf 26939175854089) (lf 26939175854089)) (node (lf 130303739076749) (lf 7379562404179991855128) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412305) (lf 116011631378500) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574823) (lf 93469494558756) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 188423) (lf 1335324) (lf 188423) (lf 188423)) (node (lf 106114751766673) (lf 1135017065582231580) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023647) (lf 6494001586253917896712) (lf 2023647) (lf 2023647)) (node (lf 16980549845) (lf 129753781469226) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 13221666949) (lf 13221666949)) (node (lf 1008911880453079184) (lf 1144024269602144328) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115557171361) (lf 109962706092076) (lf 106115557171361) (lf 106115557171361)) (node (lf 876647) (lf 846773496498749454) (lf 876647) (lf 876647))) (node (node (lf 24740152582155) (lf 3547567) (lf 24740152582155) (lf 24740152582155)) (node (lf 101716705222793) (lf 9371810759746200797200) (lf 101716705222793) (lf 101716705222793)) (node (lf 7181295691) (lf 8855392024062220468288) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404873) (lf 1062942981286101034) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 97316511015049) (lf 3506545) (lf 97316511015049) (lf 97316511015049)) (node (lf 16040583345) (lf 9298167903037351002136) (lf 16040583345) (lf 16040583345)) (node (lf 123709085573265) (lf 14161412144) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911055) (lf 1062952877159186468) (lf 16040911055) (lf 16040911055))) (node (node (lf 84122774184073) (lf 13087522846) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228177943) (lf 1144052852273938460) (lf 4228177943) (lf 4228177943)) (node (lf 14564368537) (lf 1071960074534895624) (lf 14564368537) (lf 14564368537)) (node (lf 16443580633) (lf 114361021104176) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 13356032135) (lf 3391763) (lf 13356032135) (lf 13356032135)) (node (lf 774711505958748292) (lf 684626310076760080) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 46734143692805) (lf 7822347323339725979692) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990851) (lf 828750302298963988) (lf 1990851) (lf 1990851))) (node (node (lf 11610988677) (lf 3539279) (lf 11610988677) (lf 11610988677)) (node (lf 11611234443) (lf 1134990677302804504) (lf 11611234443) (lf 11611234443)) (node (lf 15906513037) (lf 9371954909019137376334) (lf 15906513037) (lf 15906513037)) (node (lf 7181262891) (lf 855785095008075832) (lf 7181262891) (lf 7181262891))) (node (node (lf 7674638247921714299016) (lf 3473791) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1071961176731336846) (lf 11274616860) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1745107) (lf 14161526846) (lf 1745107) (lf 1745107)) (node (lf 13577312605488242360368) (lf 7674674288259443916838) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7969822186296669536392) (lf 1080971124227833896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819341467) (lf 116558836432926) (lf 12819341467) (lf 12819341467)) (node (lf 1810643) (lf 1044923083876270092) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 1062957276816310340) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1204359) (lf 1139548160517701820) (lf 130855843250256) (lf 1204359)) (node (lf 10551960982613777399830) (lf 16107462768) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 9298239963929923944478) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 8707655913298387664908) (lf 15101305045) (lf 15101305045))) (node (node (lf 110512261111943) (lf 3309861) (lf 110512261111943) (lf 110512261111943)) (node (lf 57728185999399) (lf 7084261372214724771856) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893165191) (lf 138551887888456) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 130851816718356) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124972175) (lf 3473761) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915460059301) (lf 7822194189957278826520) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967695) (lf 116009215361044) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726061) (lf 1099005863165591656) (lf 15906726061) (lf 15906726061))) (node (node (lf 116558434312338) (lf 13087473688) (lf 116558434312338) (lf 116558434312338)) (node (lf 12953460909) (lf 17046683676) (lf 12953460909) (lf 12953460909)) (node (lf 581655) (lf 792721504474628104) (lf 581655) (lf 581655)) (node (lf 16577880243) (lf 101166478721066) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630618117) (lf 3227907) (lf 4630618117) (lf 4630618117)) (node (lf 106113677910169) (lf 1008913531800387648) (lf 106113677910169) (lf 106113677910169)) (node (lf 1441187619047669808) (lf 9298023796645367906344) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 127552744914956) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3309873) (lf 1006739467) (lf 1006739467)) (node (lf 101716705222823) (lf 109960827043856) (lf 101716705222823) (lf 101716705222823)) (node (lf 114912455598217) (lf 139654889193596) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 103365234393126) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 3244397) (lf 44531361882121) (lf 44531361882121)) (node (lf 8707655931444491223180) (lf 7600959361861928157208) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843385361) (lf 130856850292846) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503584177088541573222) (lf 7674638258362913259556) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671546515) (lf 109964249595932) (lf 10671546515) (lf 10671546515)) (node (lf 132503030800529) (lf 1080977167783411740) (lf 132503030800529) (lf 132503030800529)) (node (lf 2023575) (lf 6789167505832317108232) (lf 2023575) (lf 2023575)) (node (lf 8523800691) (lf 7674674293757002055728) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 2617319431) (lf 3293453) (lf 2617319431) (lf 2617319431)) (node (lf 319523) (lf 1135023667417153620) (lf 319523) (lf 319523)) (node (lf 869299194305118384) (lf 131952938975276) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106994141370981130044981282) (lf 936852086116188174) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 80999653353768227677749252) (lf 3260741) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6789194545579406164104) (lf 9298167898639304491024) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1663115) (lf 9298167925027583557696) (lf 1663115) (lf 1663115)) (node (lf 16175145189) (lf 103365905481776) (lf 16175145189) (lf 16175145189))) (node (node (lf 114910844559503) (lf 3449251) (lf 114910844559503) (lf 114910844559503)) (node (lf 16040419495) (lf 9372080980121890029592) (lf 16040419495) (lf 16040419495)) (node (lf 14027399313) (lf 116011094704184) (lf 14027399313) (lf 14027399313)) (node (lf 62129856946281) (lf 107763145932836) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094462601) (lf 1008895937332641822) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515577) (lf 8855193846986918133790) (lf 1515577) (lf 1515577)) (node (lf 1777865) (lf 130851011411976) (lf 1777865) (lf 1777865)) (node (lf 135256306679992) (lf 12617924658) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13745036271621) (lf 3473689) (lf 13745036271621) (lf 13745036271621)) (node (lf 1026915284114751620) (lf 7600743184681767469072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940565910645915652) (lf 8855392013067104190508) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 1062937482922655764) (lf 7047258181) (lf 7047258181))) (node (node (lf 43431850270731) (lf 3375445) (lf 43431850270731) (lf 43431850270731)) (node (lf 1925291) (lf 86871619387416) (lf 1925291) (lf 1925291)) (node (lf 15906611341) (lf 9371954912317672259668) (lf 15906611341) (lf 15906611341)) (node (lf 15906726059) (lf 1071957877122252856) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 107212047613968) (lf 1204243) (lf 1204243)) (node (lf 26941055115281) (lf 1008898681950502940) (lf 26941055115281) (lf 26941055115281)) (node (lf 1744981) (lf 15972810835) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 882808892198256678) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080612379) (lf 13087637548) (lf 2080612379) (lf 2080612379)) (node (lf 12819194011) (lf 139648580960286) (lf 12819194011) (lf 12819194011)) (node (lf 1827019) (lf 6272631652368769122316) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 1062963873886077008) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1335435) (lf 14093884496544902529118) (lf 1335435) (lf 1335435)) (node (lf 88521357615255) (lf 16912449603) (lf 88521357615255) (lf 88521357615255)) (node (lf 1581247) (lf 105564391079976) (lf 1581247) (lf 1581247)) (node (lf 16980353237) (lf 936852085981970444) (lf 16980353237) (lf 16980353237))) (node (node (lf 110512261111941) (lf 3227943) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727649128485) (lf 7084306408210998558736) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 131955220676686) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 801730904363253796) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480967) (lf 3162467) (lf 10671480967) (lf 10671480967)) (node (lf 103915728511141) (lf 105563317338136) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297806) (lf 950367283447365652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980517101) (lf 6789149506826970382372) (lf 16980517101) (lf 16980517101))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 1237015) (lf 1237015)) (node (lf 11879653521) (lf 1008911876090232860) (lf 11879653521) (lf 11879653521)) (node (lf 1827033) (lf 1062937482117349384) (lf 1827033) (lf 1827033)) (node (lf 68727329415253) (lf 1062952877561839658) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 9463472261) (lf 3326211) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454623) (lf 1080971125838446656) (lf 123708011454623) (lf 123708011454623)) (node (lf 1441187619047669808) (lf 9298086847040151207976) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709622460577) (lf 8781316789903305113614) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9597722763) (lf 3178809) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160359) (lf 131951059927056) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906121) (lf 8855337980866691924032) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129453998121) (lf 1071947981517602854) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10035389090457605750796) (lf 3244399) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879669927) (lf 7822347312344609701912) (lf 11879669927) (lf 11879669927)) (node (lf 14027448521) (lf 14966620196) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735783) (lf 846777896021721124) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 31337759285257) (lf 131954482479132) (lf 31337759285257) (lf 31337759285257)) (node (lf 133052920774802) (lf 1080980466318344220) (lf 133052920774802) (lf 133052920774802)) (node (lf 5973385289) (lf 96766150443016) (lf 5973385289) (lf 5973385289)) (node (lf 974951) (lf 936852088397889584) (lf 974951) (lf 974951)))) (node (node (node (lf 9597689991) (lf 3244303) (lf 9597689991) (lf 9597689991)) (node (lf 1400995) (lf 1144037459110920259) (lf 1400995) (lf 1400995)) (node (lf 869298094524989600) (lf 8265006130714777223212) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1876163) (lf 12617629710) (lf 1876163) (lf 1876163))) (node (node (lf 9887652997285959254020) (lf 3342663) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8560118009301034107016) (lf 711652306021744664) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027415693) (lf 9371873840927309676616) (lf 14027415693) (lf 14027415693)) (node (lf 16175145129) (lf 1044931881311469616) (lf 16175145129) (lf 16175145129))) (node (node (lf 97317584773261) (lf 3391869) (lf 97317584773261) (lf 97317584773261)) (node (lf 12819161231) (lf 864777994168942620) (lf 12819161231) (lf 12819161231)) (node (lf 132506252353737) (lf 127557510332520) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913457) (lf 846770199574429734) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307280490633) (lf 1134996726899245086) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953443865) (lf 7600833264370896437278) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007709) (lf 81373255860236) (lf 1007709) (lf 1007709)) (node (lf 134155989614776) (lf 12617973816) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 40134926082057) (lf 3440925) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503532199) (lf 711647907975233552) (lf 15503532199) (lf 15503532199)) (node (lf 117111478853765) (lf 9371954890327439704108) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 90169885884436) (lf 7315693605) (lf 7315693605))) (node (node (lf 43432789794827) (lf 3490133) (lf 43432789794827) (lf 43432789794827)) (node (lf 59926672416811) (lf 8855148807692109463576) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472298791052) (lf 9298240000213807661152) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 15772246187) (lf 114361827065936) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403094675) (lf 10939924496) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672337) (lf 11543085084) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726248130400632852) (lf 6124949611188743929864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 12617826342) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671579283) (lf 1144008874291871788) (lf 10671579283) (lf 10671579283)) (node (lf 855787295240175770) (lf 9298023791147809767454) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2056403) (lf 7231862344203410636812) (lf 2056403) (lf 2056403)) (node (lf 1711436586065756268) (lf 1071984267280367720) (lf 1711436586065756268) (lf 1711436586065756268)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139105067245757) (lf 15973449838) (lf 77978150488493595035746308)) (node (lf 1279038238836817932) (lf 13825761358) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1126004372394033306) (lf 8265096195010743402526) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 9224371956932425629850) (lf 846770197829599244) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 79791760605869320014209030) (lf 3440927) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833174565) (lf 900799095143366672) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302198343) (lf 131954281152576) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 101165002326036) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961593097067773902854) (lf 3473751) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 59926672416805) (lf 8855193843688383250456) (lf 59926672416805) (lf 59926672416805)) (node (lf 43435743043599) (lf 9127485448) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792429613) (lf 1540256) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 15944596496389) (lf 1080971122617221136) (lf 15944596496389) (lf 15944596496389)) (node (lf 11215908654132547092496) (lf 12885426204) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9002984002601856041108) (lf 720654014831771656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8892402629997261095088) (lf 6789194546121779052586) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1089541) (lf 1148555360443678942) (lf 1089541) (lf 1089541)) (node (lf 87421577519247) (lf 17047249022) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200686117023) (lf 138549740404776) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 12617613324) (lf 778271) (lf 778271))) (node (node (lf 6198790635083801870468) (lf 3244331) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728186064937) (lf 7600833256674315042832) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485877828) (lf 138552693194836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 1062939682751217700) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 3178857) (lf 9346855575561) (lf 9346855575561)) (node (lf 130304007577741) (lf 131951596797976) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434569) (lf 116010289201200) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980484269) (lf 6494019616045590200356) (lf 16980484269) (lf 16980484269))) (node (node (lf 2080563219) (lf 107212987154460) (lf 2080563219) (lf 2080563219)) (node (lf 106114751766697) (lf 954873077803057180) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023635) (lf 7231862342004387381256) (lf 2023635) (lf 2023635)) (node (lf 16980549875) (lf 107763548586026) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 11074117765) (lf 3211529) (lf 11074117765) (lf 11074117765)) (node (lf 864779649745617040) (lf 1080973872671359048) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691389089) (lf 9372026945722454507560) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013431976446263456) (lf 846766899428884494) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7453250302387237781643) (lf 3473729) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716168319113) (lf 8265006115321614434320) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769480) (lf 8855365002464456196160) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960348811304) (lf 103365502828586) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 97316511015053) (lf 3441009) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879637135) (lf 9298113859841822457880) (lf 11879637135) (lf 11879637135)) (node (lf 132505178595529) (lf 116011094638640) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194319) (lf 882808892064038948) (lf 16175194319) (lf 16175194319))) (node (node (lf 10330573028832560988168) (lf 774708756708950046) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7986470969) (lf 1144037459110920220) (lf 7986470969) (lf 7986470969)) (node (lf 15101272277) (lf 936852085713534984) (lf 15101272277) (lf 15101272277)) (node (lf 17114783975) (lf 12617908272) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11208351879) (lf 3440913) (lf 11208351879) (lf 11208351879)) (node (lf 10773348923200854310916) (lf 1144046257687216240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663171) (lf 8855337969871575646252) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 738678309751390228) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743109) (lf 3440975) (lf 95117487743109) (lf 95117487743109)) (node (lf 10994736873683535806474) (lf 927825091356753944) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14027366541) (lf 8855392031758801862734) (lf 14027366541) (lf 14027366541)) (node (lf 7449976939) (lf 1062947379332612146) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844559497) (lf 3383707) (lf 114910844559497) (lf 114910844559497)) (node (lf 1071961176731369638) (lf 1080950779503951900) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 696403) (lf 1728700) (lf 696403) (lf 696403)) (node (lf 62129454063665) (lf 96768163708966) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6789122479188201341064) (lf 900827139132686376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416524441) (lf 105563719991326) (lf 12416524441) (lf 12416524441)) (node (lf 1007691) (lf 828750301762093068) (lf 1007691) (lf 1007691)) (node (lf 17114833147) (lf 12752224318) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1335429) (lf 1139548161054703836) (lf 130855037943876) (lf 1335429)) (node (lf 1279072873654419468) (lf 15033720928) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 139101174472877) (lf 8855446048566051340318) (lf 139101174472877) (lf 139101174472877)) (node (lf 8389369941) (lf 846773496364531724) (lf 8389369941) (lf 8389369941))) (node (node (lf 110510650499207) (lf 3178789) (lf 110510650499207) (lf 110510650499207)) (node (lf 26940786663433) (lf 1134986279256293392) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503794375) (lf 116561655005256) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 12617678868) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731956871) (lf 3375457) (lf 9731956871) (lf 9731956871)) (node (lf 97318390292645) (lf 7084324427007554584600) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929432590) (lf 1004410478438940684) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177963) (lf 13154648132) (lf 16175177963) (lf 16175177963))) (node (node (lf 117108257235077) (lf 774708756306296856) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124835161333628944) (lf 15033171996) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 729111) (lf 738678308946083848) (lf 729111) (lf 729111)) (node (lf 1990771) (lf 96768432144426) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630585349) (lf 9408965512754617893054) (lf 4630585349) (lf 4630585349)) (node (lf 8191210140627843072142) (lf 954868685058244672) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 7822284270745919422504) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 7674728317161321299980) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793767399558) (lf 3178801) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716168335525) (lf 9297933711458680799248) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147973) (lf 139653010145376) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 792724804620124198) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 3342697) (lf 44531361898505) (lf 44531361898505)) (node (lf 130304812884109) (lf 7822284261949826400280) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434513) (lf 114359947386960) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574799) (lf 6789194542823244169252) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10268893331) (lf 548892) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607917) (lf 1144024264971190300) (lf 132504104607917) (lf 132504104607917)) (node (lf 1826967) (lf 846767998537875464) (lf 1826967) (lf 1826967)) (node (lf 16443547861) (lf 130853293113386) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221798021) (lf 3178765) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624741008) (lf 1080977171206242382) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557105825) (lf 113261241024556) (lf 106115557105825) (lf 106115557105825)) (node (lf 942183) (lf 846777894545326094) (lf 942183) (lf 942183))) (node (node (lf 24740957888523) (lf 3178821) (lf 24740957888523) (lf 24740957888523)) (node (lf 128105521225897) (lf 9298059812248247402512) (lf 128105521225897) (lf 128105521225897)) (node (lf 5302214667) (lf 9298113881832055013440) (lf 5302214667) (lf 5302214667)) (node (lf 15638257865) (lf 1098971778305130538) (lf 15638257865) (lf 15638257865))) (node (node (lf 114908697059465) (lf 3178869) (lf 114908697059465) (lf 114908697059465)) (node (lf 16040468623) (lf 9371954879332323426328) (lf 16040468623) (lf 16040468623)) (node (lf 132505178595473) (lf 14966718512) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718415) (lf 1071960076413943844) (lf 17114718415) (lf 17114718415))) (node (node (lf 101715094462613) (lf 878307491057238046) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512784544570687510) (lf 92369580261406) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 15101272265) (lf 12617580552) (lf 15101272265) (lf 15101272265)) (node (lf 16443580601) (lf 127555160834096) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 7305658333200028598407) (lf 3375385) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1026915284316102818) (lf 5829855753602429288464) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 11953868501719538221060) (lf 8855364991469339918380) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1597603) (lf 103364831641620) (lf 1597603) (lf 1597603))) (node (node (lf 774698310208405636) (lf 3244369) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15772000427) (lf 1143997876691763224) (lf 15772000427) (lf 15772000427)) (node (lf 15906611397) (lf 9372026966613175435342) (lf 15906611397) (lf 15906611397)) (node (lf 16040960235) (lf 936849888300892216) (lf 16040960235) (lf 16040960235))) (node (node (lf 7674638256168252850316) (lf 3506559) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1071961176328683662) (lf 864783491727163420) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1728707) (lf 1062965523690389572) (lf 1728707) (lf 1728707)) (node (lf 13577312604388730732592) (lf 8560118003799113007142) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7969822190145161576584) (lf 1134999476013858856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16845889725) (lf 123155906297886) (lf 16845889725) (lf 16845889725)) (node (lf 1810635) (lf 1062937482385784844) (lf 1810635) (lf 1810635)) (node (lf 17114816755) (lf 1071964476071067716) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1335431) (lf 9335178535360133824700) (lf 130857453863016) (lf 1335431)) (node (lf 10551960982613777399822) (lf 16107724912) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 9372026940224896368670) (lf 8523358271) (lf 8523358271)) (node (lf 1843421) (lf 96766418878476) (lf 1843421) (lf 1843421))) (node (node (lf 84122371432581) (lf 3326245) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241161) (lf 9297870661063897497616) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 139651399532616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 747687708834709540) (lf 15369543845) (lf 15369543845))) (node (node (lf 13892722831) (lf 3490145) (lf 13892722831) (lf 13892722831)) (node (lf 95119232770189) (lf 8264916047727113371672) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 122606285127700) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091621) (lf 15570567272) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954846693886673028) (lf 878307490654584856) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11879686289) (lf 900825483422728220) (lf 11879686289) (lf 11879686289)) (node (lf 974871) (lf 103364831543304) (lf 974871) (lf 974871)) (node (lf 16846315699) (lf 882808892466692138) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 123705863954585) (lf 1080969471201902627) (lf 123705863954585) (lf 123705863954585)) (node (lf 1441187619047669808) (lf 9371810772940340330536) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348696) (lf 129751768203276) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 2885787659) (lf 3326257) (lf 2885787659) (lf 2885787659)) (node (lf 97318121824393) (lf 113259361976336) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906181) (lf 7600959383852160712768) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 936839992696242214) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398541) (lf 3309933) (lf 44533509398541) (lf 44533509398541)) (node (lf 8707709976289488486540) (lf 7822320290746845429784) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192721) (lf 134154579869812) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143666995278) (lf 8560081973902582349860) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10671546503) (lf 116559171977244) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607889) (lf 1135020364117164060) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002143725928598) (lf 846770197561163784) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 974963) (lf 8560118009296671146032) (lf 974963) (lf 974963)))) (node (node (node (lf 4764803079) (lf 3326221) (lf 4764803079) (lf 4764803079)) (node (lf 352291) (lf 1135030264486920288) (lf 352291) (lf 352291)) (node (lf 869299194305118368) (lf 138550008840236) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892581) (lf 1044938477173276686) (lf 1892581) (lf 1892581))) (node (node (lf 9887580933094851559428) (lf 3293509) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8560118009301034123428) (lf 9371954874934276915216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893197963) (lf 9371954901322555981888) (lf 13893197963) (lf 13893197963)) (node (lf 15638241449) (lf 855780696961564720) (lf 15638241449) (lf 15638241449))) (node (node (lf 88520417976457) (lf 3187075) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819193999) (lf 756691601501437980) (lf 12819193999) (lf 12819193999)) (node (lf 16175079633) (lf 116011631607876) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946257) (lf 114360215797796) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 88520954912905) (lf 1008913529518686238) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543145) (lf 9297915704756752678942) (lf 4362543145) (lf 4362543145)) (node (lf 14564270233) (lf 846754804666581004) (lf 14564270233) (lf 14564270233)) (node (lf 135256306548920) (lf 882808893406216248) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 22541666230281) (lf 3522841) (lf 22541666230281) (lf 22541666230281)) (node (lf 1368103) (lf 8855121781696298680336) (lf 1368103) (lf 1368103)) (node (lf 14295834821) (lf 9298113870836938735660) (lf 14295834821) (lf 14295834821)) (node (lf 7047258149) (lf 1071944682177413140) (lf 7047258149) (lf 7047258149))) (node (node (lf 17043571204103) (lf 3391829) (lf 17043571204103) (lf 17043571204103)) (node (lf 1417261) (lf 7379409281792660979736) (lf 1417261) (lf 1417261)) (node (lf 1062970472298791108) (lf 9298239993616737894484) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16846282987) (lf 12349341752) (lf 16846282987) (lf 16846282987))) (node (node (lf 3422724115) (lf 878288798419763216) (lf 3422724115) (lf 3422724115)) (node (lf 62125695672361) (lf 1080956277062172700) (lf 62125695672361) (lf 62125695672361)) (node (lf 64327135043605) (lf 16376291444) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 936852087726800934) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1946378259) (lf 900814488306286627) (lf 1946378259) (lf 1946378259)) (node (lf 16845889707) (lf 7379562407478526738462) (lf 16845889707) (lf 16845889707)) (node (lf 2056415) (lf 6493992581253686394892) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 1071971073140834384) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1597579) (lf 14093884496544902398014) (lf 1597579) (lf 1597579)) (node (lf 88521357615247) (lf 16913031292) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575583) (lf 113260972589096) (lf 12953575583) (lf 12953575583)) (node (lf 2072797) (lf 1044938477039058956) (lf 2072797) (lf 2072797))) (node (node (lf 92919001391241) (lf 3309863) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833158153) (lf 8855193839290336739344) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 138552290541646) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 828752502127525924) (lf 7449927751) (lf 7449927751))) (node (node (lf 13892706439) (lf 3195235) (lf 13892706439) (lf 13892706439)) (node (lf 97318390243469) (lf 109961363914776) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125265038) (lf 1062965520469164052) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091565) (lf 846768000416923684) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1677910035) (lf 1080971123154092056) (lf 1677910035) (lf 1677910035)) (node (lf 16174686377) (lf 1080969471201902620) (lf 16174686377) (lf 16174686377)) (node (lf 1777863) (lf 10738532360) (lf 1777863) (lf 1777863)) (node (lf 68727329300565) (lf 1071960076816597034) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 106113677861009) (lf 1135012670153392192) (lf 106113677861009) (lf 106113677861009)) (node (lf 175926222979120) (lf 9371873823335123632168) (lf 175926222979120) (lf 175926222979120)) (node (lf 1013431976714764496) (lf 738678309348737038) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10403029131) (lf 3350935) (lf 10403029131) (lf 10403029131)) (node (lf 128104447402121) (lf 138548129792016) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 9298059838636526469184) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282160193960349040712) (lf 1098969579281874982) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10035389090457605750792) (lf 3285391) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12819243179) (lf 8265069170114444247064) (lf 12819243179) (lf 12819243179)) (node (lf 15101206735) (lf 116011094556710) (lf 15101206735) (lf 15101206735)) (node (lf 132507192058063) (lf 7674674287159932289060) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 48932092846089) (lf 138549404860444) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228325427) (lf 1135023662652096540) (lf 4228325427) (lf 4228325427)) (node (lf 5973385241) (lf 846777894142672904) (lf 5973385241) (lf 5973385241)) (node (lf 2023667) (lf 1044938479454978096) (lf 2023667) (lf 2023667)))) (node (node (node (lf 10134560903) (lf 3293455) (lf 10134560903) (lf 10134560903)) (node (lf 1466531) (lf 1144037463741677664) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 9371810775139363586092) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 114358739402766) (lf 1925351) (lf 1925351))) (node (node (lf 9887652997286160605188) (lf 3375433) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1400875) (lf 756688302966538264) (lf 1400875) (lf 1400875)) (node (lf 15906463941) (lf 9298113886230101524552) (lf 15906463941) (lf 15906463941)) (node (lf 132506789159081) (lf 1062946279820984368) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114909770817677) (lf 3416479) (lf 114909770817677) (lf 114909770817677)) (node (lf 16040583335) (lf 900806791724777500) (lf 16040583335) (lf 16040583335)) (node (lf 123709085524113) (lf 129756533588076) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856716849) (lf 6789194543922755797030) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715631349897) (lf 1135014319085289502) (lf 101715631349897) (lf 101715631349897)) (node (lf 1405158271937216536) (lf 7822194193255813709854) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 761883) (lf 738678309214519308) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 104465953177656) (lf 2056315) (lf 2056315)))) (node (node (node (lf 79790579942186610048679940) (lf 3490077) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15503515783) (lf 756683904920027152) (lf 15503515783) (lf 15503515783)) (node (lf 15369674949) (lf 109964048269376) (lf 15369674949) (lf 15369674949)) (node (lf 7852564549) (lf 846770198366470164) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789794823) (lf 3539285) (lf 43432789794823) (lf 43432789794823)) (node (lf 24741897609229) (lf 9297870665461944008728) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970471896088716) (lf 9372026976508780085344) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9224444023324234301610) (lf 127555966599272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 13087408144) (lf 12013707411) (lf 12013707411)) (node (lf 35737416572945) (lf 900814488306286620) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470204565) (lf 6789032397843495747592) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057660081) (lf 107763280150566) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671579275) (lf 12885426211) (lf 10671579275) (lf 10671579275)) (node (lf 1126004373065187498) (lf 7822320294045380313118) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728667) (lf 8707601870102859120652) (lf 1728667) (lf 1728667)) (node (lf 1711436586065756252) (lf 15570796648) (lf 1711436586065756252) (lf 1711436586065756252)))))))
set_option maxRecDepth 524288 in
private def p34067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c28c5c3ff225525764af895d100146263f09120a30f1fb440951858b3221bc4b38900a307230446489671232220c48b82150bbe18da875d0eb0429448620b9121226143a68748964886f230421b517f8c5e45fa8c0c41722c545fe2149028a2c718943069162a2fb18bc8bdc42921ad45268a48882a2f31fc43f78670a2ef15c43f78798a0e715b4839517592ce220c81551598c5a45628b9c1150a3545c62b6861b0b0945be2b685848b0311dc2c0516d8a86134427c516b8c161884460890f12b610ec31c8765100145a63428728a2cf15b42c051659232245a8b1c5c3227e18da8b0c1a50389457e8798870a1bb07d40d090dd042940c681881c4816318b42178745105902be0578009016145763f9862d085e20a28adc61910254566217882ca1f71b5487d51579106259c8aac8c108751f7635386850fb9454e2c78636a2a31ea43d7914f8e921d2c338473d8f8218b43d387ab0fce1cf2880c1890ace440239ec8270e731ce439e8670a29b1884811890f12ce220c810514b8bb207aa885c625221545264b3890ea28f1ecc3ed510b8c6e243c4b3888312ca442a887c625221d4516309911ca24b18a4892514383fe0424114510d8b7e159c8865141a04644fe21c89171232232289ec90f2277259c4b251398fc2408c487896712ca44aa89bc127041144d630f871d102944ce3f091318c4a1eec20b881ea25f08043179029080206d41de512d921e408a895c6250f76106c40f512985ea19c2893c5c30c6d44962e586150c85448e40f912192ca259c4608438a23f1064313910f8c164384887895d0b1a257c4888636a23b1eec20b910ea23718a48815119891a131a88bc95f12b9445630b864291f3255447c51138c2244462b385bb0afa411e8239022a21f18943f090e1103e25744af8968a21b15f40e288f791ee257c438510b842a165c40f51099106259c4878636a20f1fcc3e0862d084220a2882c8f712be2212881c5d121e144062be88f912aa21f410550ff8d4e209a87ec7ff0c6e410e821895ca1f71f0431686cb0ce21fc439c8826a1f315b43d786f70ce143de3cd87fea1eb1e9c3d586709117246444550f392be21ea878c6190c8543be2da87d6a1db105481590eb8872220c874c9671181439e3f990e58856438e31687c1105143863f087fea1bf07d481590dd8416436e44190d992ce21e286bc1b1205120263148808a1ab172c3eb42638076098a869c61b08ee160a44cc0830d6b22644ab88448d671ad435985b680db096c35a806ca1a30bbc33850cf818203ba866c14701dd432e1c3893992722242864cc4b07ae306a863c6eb05c9431603285b685cb02e417250c38c2a1612860c5d50dc21f6223ac45f08e942fe280888ea17b097c3c983bc91af243446b50bba10e223a85cc4e309ea181a85bc04503211c2e374870aa16b124401250b3816e0372858c45f0aee11ca6fec25f1bf942be05a812901a942b634386e28fbb1dc4371406d80da0a023eac7d50b421f72495c953125542ae3778728a15308141018024a14f10741fe485192b22142852c61f1025428e453883720bd20c64188006a14304a41c3509f8406100284ec89912ae426e4578386906720cc00350998d221ca284bc9531269425683e838ea127117c33f857708e921de12c804b04e9210e27784df0c0d20664218876902320442f88818a12301a42db508f80da16da4a8c6a70dc51e9622f84750f4a235449fc93f12a1423649c89329073235441c89510f45422e12c8047065209b2842c6e904ae4212451c8a312ae233a844c85112732564458483f907e24e2843c9571131421605b906305cd420e12c804f0d2e09ca44ec9310e1120de41b889c924b195441f89248a2f119403485170d5e125a840c6e905c51bce37886f30c0d41fe1c4907d9132255c457507b84b21e4c34a8275001a0ef283cc89b114b256445250778a02213a83ac463009e1a5c24150738b96161a280c957114513ee28085ef09f541c606e906f926e21564868854a0db214c835c95311a541a612c804f0d2e09c2833c9351127254c44950658cfa00dc1334921906e248432a50638e12418645189571261202630a85c70c810c9640483250e51417e12b805904f14176431905b92ce220a82cc599110e2554482505780aa1a7413c48e39296238a6d4c291050a36a282ac6290ba2190a829c6290a7e134428d50518c2e093281cc62b207112de060831101dd12be25b84af0b6d413e37b8750a09b1fdc3fa86708df340b411884c983fe0092261c4c90b3e130a37bc6f90dee181a825c5d703d941262eb81eea08f2444364c95f11ed1b1e36486490d8d411643d904392be2442820cea305823b6281fcddf05823792475c7c30f7e1fac3384841908223aa2c8c5970b22207a81ec62b091a134429e851aa0771fb4175840d080540e6246851ea06f1fcc41550358c52154430b863ea0671fb440b50319106259c43746fd903e0ffe445891912dd07c637e860683cf07c42d181e687fb0ffc30283fca05f1a6c3758736a05b06d40fe82308e271c4c3918670a057189c0fa9026a05308041155027882a4082812c75b0eae3fea811c6210b76182431b50218356085280fc6210a6e170c31d501d8b8618ca061c0bf0186181a6fec17f0779369e12982629b07369c019802d1b05369e6fe80291b4d) (ReplayFast.packedGroup 6 0x964136428184b60a02322c6290c89190e31486428c8318a4320463f8c5218fa2c4c56d0b11160e2b685828b0f15b42c3451b8c56146a323c6290c8d125e23284968a3b18ac28e45198c56146228fc62b0a3d14863158520905f18b441748278c5a209a415c62d10550ef612f83bc845f18bc11742298c5e08a2814c62f205108ae317822a845b18bc11648298c5a20a2416c62d1059484e2e79212a1c71f9c87151778f8a45da816c62f205948a602180aca44f1ae43ea52258baa1b6c3ec42318c5e08c2911c48f0b6d488610985e90a15487e2468549098d487600a8196a437069480ec5c30c42071c8c8901ca43300f4053521782ca02ba87fc7c721fd4856315848d0b6d476e03d8dcea28707ac0f7818d23a9352e317914292cf15dc6a548839106259c8ed52138c52185c2a88640a06b175481a51f38c420f6c8f952118aaa130284bc70911a7425c469520f83ea462a47ec8fd12c544563149114a41b1e6c3ea51b38c5246ca905c1f5041547fe34586e2a3d71f8430987fea1fb188487e519d8c424672084c109021a009231bc6210c6d477626886170a7e13da8e6c627034208528e1c5250b0946a612c91a8a36306048b751a38fd61fa433851758a8613da470c95511c145ce33890f50f7e1f4a886c43523fe071a466cb0f086922064668880a21718648e6510980fa2a920f4c1b1046602840f4510383ea2c424b2c9670c4a259440f50f18c5243c2632c5d118c94326885858f0b1a1bf27efc62f091a15248b949f381d200922bdc5670af5245e31786190ba608dc32143dd922e08441ee86290c3227cc88185d1048e156431f48739fbe21ca62ec6290c8618fc2b1824698b7062488649f398960f7448b91092192306c20a8629220609044f98aad18b927d603d814093e7174c3a98c5b18b227cc4fa873ca24f105462e51099836312c1ee86292206090448b9109155a432420c8c5ca213174c632c6190c5246c262ed175086d2c3e87988c28b731cac81c4585890e12aa1eec91718362c3c2c28c5d162e0f740d0902b1106259c43791090b7217142df8c6523d631ca884d1c3038a31cc0c090fb8b96468a62ec58518ba170c586458598a631742dd8917161e18340fa858521f6189c20a9153221143ee87d85d90ea6316a2c2cc5d0b76245c587858f0b1a170430681f50c4e10648a991dd12ce21e42c29108989b0f5c62651099836432462a8c4d870210f22c2d0fb0bb231342d3858518a131362ec87d30db6313287dc7ad18a1317648b8c5d161d40863ed86ab0b6d317630681f518b9316e3f689f313ea315462c862d0f82438c41390fb18b61f4a62fc7c10fad31763139109204d316e3b883eb10212c3e48b81f50c4e1fb462e860d18b62c3c8938c5f121d316e48b8c5d03ea1fb42ec8c5b18bf259c4418c5e98b7183443c890f2046316c2b687ad0b09317e3138b112042317c20990e29077001c486883aa4130f5c21e52078c1a07d48ccc6272331480e20c8438a3db45d448745858c3a1612588c627083640822c2c20b0302161243dc91112be21ec1064917922e2c445ec4fdf92aa47b247ec91911f921ae466886a962318a460d8c4b220608dc58883dd1619219e8c7886691cb259c4724b118c3218a4881823b046e312c3f68c1b07d210a48718b111fbe2ac2588d20316220ee2902c6f70d4e1d42901cc1b06fe3ee2588d1cd015e2c446e04aad87020dfc5564b1180ee01ec58841c9807a03ba0e0c1c90b1e07028bdc629046e45ea48bc91717b143ee3e0873d0fa645dc87d51fd8c5a47f248bc7ed1836312c629842921c6316448b8b0d07ba460248bc60d0852080431781b121ae08c460d823315460dfc31090c9087e04844648c4f123214b448b8638a40317ac2ee820a9fbf105c7ef51ffa31e23128d1c56d234516062b68580a1a715b486951fd8e8a20aa4a4c94b129143be2d190eea3f71fb48fcc61f0e3a203a8fbc7c30d961f4a8fac5b70fa61b6c24b51f3834a464a8f8c61f101d43963f690e4a3df1fb421690e2a3db231421f51eb8ada1eb430e8580a3471eb48d1519b8c5e40a48cd8230a3d316fc8e151e78c3e20528f2c9171232232421f51e386fe10fa8f0c547207143ae31390ea8dfb189437e51238c4a448a8efc4d10c0d4706310860b0fc247028eec88312ca08542f5881ea3b721e410646fd8dfa08528ecc5f10be61002874d0e90875475e0c0820aa3ab025c04580249173259c45c47498e9247428e9c4871203259c4808598a3a31f143e38670a39f17ac89551cd8c5215742e7863e9197233446551cb92da23a64a588e8a39317a410651c780f2071a8e2c385087d470e0c481c4a317189c20d918aa383207c89e8636a37f18bc21690288c6717042988632a37b045481e51bb8ae2181a8dcc6ad0dc546de03c8dd0a36b1f8489551b38c2e46c62ab863ea35f187c8c3c40b230d46b631485d1222946ae03c81c2a3531a2c13750d9841643644b251a58c5e46928c5c7e1231640828d3c5c10a6618d28d2c41f2051468e30e8584a343045c81e519f92ce2594898519d8c1a449a8cdc11304a1454e46088c912ce2464441891722a60852861c56d2185466689381a112360854446c8cd1119465e30b85590c814656302881291770f3c4aa88baa32718342e19127038a4646489918f92aa21ca8c6c7c30f7e)) (q (ReplayFast.packedGroup 6 0x106c9038c7a98d306840c486110ace189c1088c7d240e46744af91f3078e243c488891318362404364918f0afa15ec0e1879b09364acc634533b8a961d1c3c55339a52a143a99bc5d123654cd63f6840b22694cce8119331a4fa243a90cc06124314cbe2338606a65b1d14416532b88424ca63a29036a64f01ec09f532587464c8e20e8454a643182431a5149a292408a98fc79b230d4c761ff8822a6371f9c3e090e3104e111c2218c5f0fb620543d587a70d4e4c2289cd1392633441c58d4c6997b631a489c8c6aa62f1a9c8bc5315905220b462f87db0fe21fbc35386870ce14c4e0e1807918d14c4636790f4a39f25ac8e7530f808e09d236cc6d30db219c2986cc79239e2f7a985c68d26131bbc3385307920e235c2385305a0da11c295ac0fb256a1432981c2f508054c0607d8212a56701c40de92b324814bfe13892fd8d5a002414052fb85363ee297cd2f9162a170c63952f98b7e16ec58b52f791b2225a8a1c0770c16450a97acfcb0aee3a12979c1f504294bc624b85b6a5774aec10952ef818603ba08fc495023e414a976c1ab04254bae8228636a5d3459431b52e7817a03ba246c48d0a314b968d1880ea48743cc88b9242a5c702440d98f10a5c31efc3cc52df8e3a156c3c652dd8bb20f9c96b92db8b6a07aa96cc0490d26120a96bc5d90dba0f9c3ed5249a49215f296ac4830d1e13f2969c6dd0fa94b4611892cf82320474012524f8a821344927489d8caa2272966d1490c694b2e04f81e6a5931f9c963c7c1104d4b162cf85b303d94b0e3f090858e5e4212960c6d70ce14afe26885209e2317641f381ec9d6f3c4475b828b1d494af64748914a577165428552b9835636a295bc72f0a1e14342ca92b58bd2084a959c4690af54986930904aa56343cc10452898b92187438e855321a611dc94452af8f2e37f246dc625034a1eec46d896f10394ab628491cb10394aae88082dca553068407d81c324e7463c93952a7890e03ec953927291ef23dc2be52a791c212aa952c8e1095149862ea85b30b6a131493087d8a5471eb48b352a18b2a071a94fc60109fd4a7602e80a8a53702a494cc015032145763e0915ca52f1fcc414529591d22222949c7e110394a46262928f8b621f6a946c043007a13ea945c60109fa13dc0248482a51313dc27d84d5250f0114077528589a619c2941c5e710394a062f5881ea4ff0bcc201409d813a11f4260527da0b644ec8e7d1cf162149ee37386730d861c2446e892887f70fec3035279840208c293bc03f015149d600d8190a4e7221c4738da8a257106c92c912aa4e3004c05451b18f3646c2937c48d0a3549b68fb926ba346204a934c4850a1d49863cd9260a4cf135427c5265890e142a482c6c1120a24a2931c68d0e5149862348578a4bf134c303525d8c32495a92dc5d1232d49664b7888b0431495e2e8863ea4ab045c28e5253822e05c2928c1a103ea084a927c7470a394936306863703ea243c82d8212a43f028c2ea86e1243d492e2bd92498d92244431b48418a121da4420894ca48f06d401252458fc2207a921d2010ffd49062ea86e1245f48bc262496192c21ffa91fc4d10a3148f62e886469273369c49c8390a47717a42855239882608c291bc83b120d23de47b81c2a46b22d41c35233809e48c634b8274a45f16c43ec5193a3260362914c4d10a35488626d8606a43717448d3c6170c7d464e41a8852a307225442a80dea2a7123425f50dd8b9643728a1c3db2435444691484f8a20300fc021858280c7018c2db50f988fe459a832c6db20c9437630a863ea10b1eec40e50818f361c043fd506588ee130a82bc7a921f136a63119220955b17348a1495f8c42464a4acc6212305255e31390dc92ab184488049538c42454a3d2c67f0f491be631786f89297182488849418606421249dc373155924ce31091a684c71a0c13142e584aa0b92497c67b08e90c96378832492470a3c6d4491f852e415a48ec257210124661299064842f189c10b463b8c4218ea13cc25504f10b8612b82e085cf095c17342e384ae0b8a174c25705d111c622f847088e7117c239446f88be11ba133c25304cd142e311850a8afb159c2be45798ace15e231cc6210c71207e312881e8437189c10d42138c4e084a10cc627043120863128820903b189440e48258c4a2092288c6230a21143e311850e8a13188c284450d8c461432132c25304c9236e48c88da90ff246443f483592a620d2424c953109124164ac89049067256441948d192b22342448c959112123764ac893290d3252c43448bf92aa23720bcc95f02f122b64af88ac907b22fc41e490d917e2502485c8bf125d23ce45f88f291b322fc46c48f1921a23c242fc90d10bd212e486884a8cab255c32a448b92ae122a418c957106124264ab893a90b3255c42c4655923a1952483c9230ca9241648f86548b33241c2cc49039216166246ec9050b31236e484859890db240c2cc448b91b6122a41ec8dd091505e64368178800f20f40034835906a001a319c6210c6548b60d582158c4e0852915c5c30c6b188431a45818b92186c2c048238c4a208a813c627204d43fe31690fea32f18a48cb41e98bae07a286bc62f21ad424e01c9092a18f095c86350378c5a40da13ac25904e909ce12c82728907118c24147998ae21e62137c25904dd09c612c827084db) (q (ReplayFast.packedGroup 6 0x124c28c53d18c3613442a0871908fe13da9e7c4850e561482917c5d5245d4f362e085250c694f2e2e0863aa793153c1d88786a57b14ac39793c9103a16342c98635257a14229e4c96d12de23a48b285090b1618d29e3ce0f1e620c2c7e053c58dae1f629d3c319274136b64a489149b471a3c34988109b43368c14e8291055236826d1cda305460a2c6d64eb19d623f1a6d1d3a71b453ac67a883051c4d3a7674e8eb105163b929dad3b51ea14f0e7a482ff1c394ebe9e193af1c0e0c046fc53af86064eba9e1ce211e9a0bfc7ce53c186063fd29dfc1d7014d4ef63488270874f0e9c22a53bb90d6246a9dcc23504554ede29f863ea76b389c17f8fa2a1e3090c87853b38d2a09ba9d8cf491c3a0c147de53af86163ca29d6c04704d94eae0948137259a084a9d4c0c3250d3d6679d8e0106123d629d3c2971e354e96161826ca747030c9bd80eea7431a44137539f808a0662107d3431b4d081e10385df041d4e762ed8634823716cc0da81b70a36046c012539b825a39129ccc2eb04e94e5e0258588a72b012c0278582a7274cc431b49c78aa6271a9c8c60b0c694e3e44488e9110e189c07d8487117e178428552b1a56222129c6c5e70a114e2e9078bf0a713483c57a5381a2ce4e048b75387889a190a9c2c20104914e0e8b7916702fe4e060268190a6ff17c42f98402a63b106c98e9102a6fb40b49be82310df2180c24a851aa6fb16cc0db851b09af135c01250d38b92434a9bdc0450092160a084d36502114abe20192af07f9132634282d882130424116d365045e08b40db84c8a3a34744416410f8216043c0125379813202340125139808e44e2415d1790e9320a43a4882aa6ef170c31b53759216225a8a4c1ab03ea106c8a48214a6e7180427b5371840208b29b7c5a30b6613129b6c47111a2216a088c4950222146a9a0c0a326814dae2238f06a6d30d6c11853678f7647029b2c1fd036a08aa924c60924914d8e97b8470a6c306d48d2535f85d60cda9aec61f26b71c9c40a400781a2001a9acc6c301064d5e425892ca6ab0bac1fe53538fda10029a8c72f10454d3e10183bca69b1e5c1de5247836e491a9a5c113045940c60c485bf03ea40c28e9c62323a54d260c48e7898b718440d28c5a98ef102463b534783ea47329a2d33904354aa624392a8a687224c42953418dbe1584261531ba6364d0c9a08f88a6870be41828e06a6830bfc707531b9e624c6c794533f85f20c1c7ce533d86023f0298dc2fb1bf14876004921ca633012c989c69504e940c60d0903123994aa603c92a8a61b177431b513d904644f431a52f98d561aa42db43698ea20da2959c51b06c614623a6c74d0a394a2e12b82f904c5482e3dd896592ca18d289cc691065a09d2884d109181544de20d8ca8a213106c67d48fd91fa43823cac7951bf9441605c82e0a133177c2ee86fc98ef1074634c2eb08052f8e175833092d7128c78748bb8f7622ec4b54bdf914a22c25eec5370c712f6e306920a963310540d58959087101ce0398c509107220c8814ab1907e1c22058c7c1016123fe88586190aae1c74945913480e723fc039933718a925964b2890e8337187c38e84f6832b066c0068194955f01dc88449f78312257a4e4d05b2205271e38e878c9323048481e48ff96fa01cc58688ff18a9263e2ea86db097d23fe97c88ff18a525ee1ea8979834a257a47fc1890c22408c48886c90afa1e6c0d291f312be306c1ea92d291eb156c0b6407398a2312c039897916f922060d081f50b7e062430888f70afa23d447f905b110244dc1094979847a2abc4bc8af312f62c6c881888b12de106c3dd88230e5e2c4c30c853f24ad25ee55789791322263c4bd4979847a25e45ec81890c22106c4ab4979847a25e44e389c917ca25ee30c8b1892f325e40d081f50b7e062430885d117be438c4fb84130f360854882857c92f31864122897912f62ac458cc5d126352abe11e8aaf15e607d458c918b26312abe11e824518d216fc2b385d1155e2f8c3f08617206a18fc5ed853f17ba1cbc24388da955f16fc0c481f5155e06848c59103110e40d48c79312955f462c5574c698b7e062411e82450ba2441c5588be517bf185c81a863f18d6148c29f807918e2121c954407380e63142003c0cb08e223640034b15808e03ba4fbd0e308861f9c8524073989601cc5be92f918a6184481189110d9227dc2be8189161927de3cd91ae907b0484290407398d22df4625807317be31cc58a919d121e44ec63b91070402107c63c87e10f762074395872f107a31b2039cc69189601cc58b8b1915e6408c487913b220e080420f8b1b0fc21eec40e872b0e5e2c4c41ec121046216cc95f472d8a2a1592039cc6925f22df46298c4b2272312c88386110312467448890f3041607e40fb85eb031218448ce89110d9215ec22f857d0f36244c8c7890f227618842b381a523e6257c0e18c1b07aa00bc959909900f201cc63589f7000e1eec40e89010e5a1cbc41e50999562426455251398c2206248ce89110d9215f43cd857b1226463c48786210ace08e40d2895f038647cc1ea8c1b220e4acc5f28bdb21331eec24d890098f71bd484c4c6996fa312c6348b1518e64674487905b22760844883930c98d32df497c8c4b18d22c5c89c8b1898d3312c8838c7b0342062463e895f07aa31a263dc1f52316) (ReplayFast.packedGroup 6 0x243c9e55527921a228289fc415227d4ba697488c8a9eb187c075872729e95496025826caa470bac1b2447d8bae063c23e4be3872e2f8aa90c8c321e64802a8fc55b0f1136b66d6876caa3b47b4811551b851e5072a8cc4331da9545e12f825d07f9409e2f49026aa2b238c48a5513822242a2a88c42b206d543e1b5950d80ce0a02a85c68f0d1a459aa84c0450325541e1cb8c4aaa0b23b44468212aa070e5c0b555018d1e1ca2a68c5b10b421b7ca6852298a8648a2a7fc65f0e51431684184fe80d301a48624b0f88762c3c10652d5a5aa13e2a7ec5db041953ee2ac8808929f19544a754f98ab613ea23fc47f0b1153de2659486a9eb13442a184fca943232c21d493b92765284a4f8a9ea9e70de421d54f181a60832253c487094d53be1bd843e88fb11f4880937b272a01428abd157042953b62d286068c8314fc32052a5a54a244a5a0c4d305ea1bfa59ac60b0c6d29ce539852f0a6a2cd2539ca730a4e29d259ccb39168214a453b54eb8ac21e32a74c2eb0669539e41b8852a9cb4134303532988564ca2861c5c7218542d623290b48ffb1c043fe54e390c604f2a70c851108d537e462843ca9bb0e4c62554db8dbe1e1aa6cc54d1011535e17c8f50a9ab06ac87554d3923e015444c54d18146131aa67c047239d5336359828086d3096c1b454cb835e0092a64c773104d531e03c8d9ea98b012c13952538a92494aa61c04b296153063f6841d080152fe12c825d06614e6e34882728923367c9cd8ee2812b124404a84c4a97b03ec285486790ce04eaa5dc05d014d3bce7798e75037a3672a5cc1a1260152de2ce8606a96b1a343478588a9670e8c22e44d7822e135aa58c69104e952be3808336a39f1a541394887910e473a24ac4950a4152b6175836aa9570bac1b354898d2e4c3a2a3c547291152a624786b6a94f0ebc22a47118e2219c2a52c3a308b14076038901c8843108494b548f8a8e523aa51c39508a944662e785452231528649d83791835527e1c0837b183552761bc843e86d3199412e866b06d1526e232856f0b6d526607080e700494b6e2d092daa92f06cc0375495a74209bc34a880ea927324c3978c8ca9233eec7e285771d0526de02e803d015502264db89b90049021e04380010111523e3a3848c93bb27744ef8024a91b10a49b8526f8a9249baa44c7472071510e2a686410b3e168c28d860304514fae18593eaa7c70a449f153ef8c1a4e4a895c1ab225509fe12d827ea77f059ca21533d85f64f6a2e4c03f277d15ae14d93ee89170be499e409d8b9202720bcc56b02f11186230848aa90318b4a40457f8d2615faa2cc2b728b14ede30b93b6a77306c49dc53a580824e92131c5d118bd094e1298262925f00d4497546d836252229c6c5c728d943c62e990f0a1931cbc9c688208a3f1f8420c90c889af147c28e849509ad522e3198531122a25243b75489846a4692a43c525090e1422a42c2010c5e1fb430f8606a907080411454818ade11942ec87c10b6d51e621290e29b77171c30a91669b631554a3c4da1858609c2491cda11b76248c791829b1b614dbe23184650bae1312824d36f20914f0e9e18f98903f207ca3fc59704290fd61fa8606a8fb1fb440a547b8a82066e2318467033551e623184650142175c260547788c6119c30f871d09fd36ee6d08dbb1e6e0a247b2498f88c611944c754758c1221ec9905473858a5142a38c5cb0b0551be1f2914aa8db18542c1457f8afe120a960c6d1258125562df8954a62b17443e0931490070df4a3647fd8ffa1774401546d8e0a1daa976c0fb25d951ae487905b25d951a605286e105b9519e9988638a33317742f59198a8cb120c27b5463986e106c5e854618e821cec338545f867a1adaa2ec35f05b5516e12f825d0809512637f8670a0fb016483e491f84aa247a2fcd0bb04c917de2fc85f728921002a2cc1592431515e03080a6a8ab056c07753bd808e4ef2a29c5bb27255146345944f808e09c26a7c1570499351669e8d4505f2353a688cd4505fe3442a26c68b0596512e0208270a8630afca185449867e1012a23c895109601faa22c84b11294f9e17d93e6a8870b443c083b8a8831df41dc543f8bf217dc634543d86ca1ac43a8543b8d620a02a1cc4bb015550de2fb85f50e761bfa13fc66304fe0092a1ac6ad050150ce4498918928319ec4a054318d5a50be0308280a85b1ba4173542b8dce1c22a14c505205d509e01f80aaa84b2f7c1c65423824e014c03f43ff87fe2092a10d0bb281d507e2e08cb8a83b0154a04541b81720b9aa0cc12d070d505e37582e6a82b1d74a09c69b0d85504609c838aa81f0164a04540d80b209e2a05c6a70c5618b437787710ea150263508278a80f1bac9fb54058e2a19c2a01c0590d3a09e2a00c1f50c1a0822990c5bb26414ffe3dd85bb23814ff642488b2a7f709e436193f9921622829fbc0b927cb4f941c350bfa17e0b9a9fac5d30c854fce2ec87daa7e300d4238906d01ad4fbe17c93ed805a369a9f5c67d27d2419e8338708a7cf02dc9f353e98066369a9f3c6eb07164f965ef82e6a7c7016434e907d871641f413c53e18c92193438453df81064f7646c884ca7b702dc173534b88464d2a9ecc5d30482465a9ebc4870a4a142a9a5c23926954f561d0823f08a54f4e34386a70df61ea433852a38b961874951473f8e7e)))) (q (q (ReplayFast.packedGroup 6 0x197c371406b80da0a0403585b6a843508413256298d420a1483e56278026002c055562586325132b11c0130016029ab10c7592855587e3ab942aac3b587401b803b1d11587673d80391e8d586e0ac803d096d58660f284bd015d511601794450105585e081885f1151585633b8264ac270a1c1325611914222acb07c279000a0b9ab06cf071e161104771516187b245822afc55f0b9f173c31f560b84824fd28e3c5c5238d42d62eb90b5004a024c260560983fa08a2a71c0fb2a92538ab03c24327e9510e2a69442821b06cc119810d0451499e05085d70c3611dc869855508fa13040c690b501c6499a3d2c7910f495816144829b1ecd580e6e784a31fe1580624784c4abff1d743b19018929b10744a655fd921e57ee39795e2abf31834a35c1f528d618e2afbc1f522995116a228252abeb43cc4888638a7774eec09e5369885a080494b90370b6a4da2af9d3dd08e14e6e9cd833704d957c602095ef8d1609caaf6c5730ada06627e7d5ed1f9e1d6c7e655ed8ebe1d7480855eb80a600a40938082abd319cc34e84a50ec21b0aaf3c6752bae247aaf2c8d11135566629695c0a78f4f1cacc45958b1e16542554d53ab06354aaf1c8e522761432307c60f12ad55be3e187bf0ce243d4ab755e18bb21f5aaefd4710f61577614e93e89e8302d406c40ad80c20ac40564f2f9e5e3d041488f1ca78f57749e383051c41577618583071c1d56667a69599278d563635992f087a71eec1e952bba8c21e128a9c40d2b1925361ca840908a5250e472905b257514f629e91528b17250c4a688e522ca18e431d85db0b161422aedc61d0fce203a0bec17d032157662b685710f61539637080a52231164e29994e48a1b143c28685932505510e08a9443047617bc2f9851b0b6608a2adac7472ab954162f2821a8a2314b4aa4890f2b6a541210bc219042e16542cb85e90bd614448e58824abaf226c4688470abab00a433995d3894611c2ae8c1252ac232ec29a8cd2ab9f0f949f955cd8c3a1eb48c350e9882e43a489955cb882a06ac8abc1f522ad57262b1923ca3cb0e148f28bdcab8f104c8a649578312255a2c8c4190b2149860e981d1039649822c8d13b20b61642ae2c5530db61c743c1554991ca416caa4532786fe4c9aae1c8e90b16143aa82c6390c76176ca8255c18c1618e2adfc419252b14b491dd23b121e4a52aaad2c10fb543e63d785cb21f1510e11d9442a3fb10948fe54d18b7655528fbc56129a126de0a189b6a3eb47dc8fa53a38ada4e8a28fc60b0a3d4f4e12e93d2a71f14a49c748f78b7e23da897d517225d415e82b8580aa03540427c55bd8f1613943c255bb89a61bfaadcc7ad0b0156de03895ab8dc21312947c59f251d55e620c872f28fd52f60d59578a13314dc5ee90990c754a5607d852d2b5618ec2ef85db0b16085c94a94bcaa0b163ca8255b58bbe18e2a82c0fb2a0a1432ad9c74f2b454ad607d852d2b5618e4209890f105e416c472872b256956c61c98c28a943528448d55af8a6e519aad6c6d50fb142662c7858d2131164610b82190bd61642ad5c52d0c7248ec48755a98e42154c27e55a7a47623029cec6cf091e12fa6d4c52d01f617044998487121e4e744728da8ab4b06e497855a3885620b2ad0c6dd0fb551fe82d913b1042208c2f5947ea61b1cacaae4959883223044648959227645949868590ab3f0f543ec559d8d7a522aacdc33727360cc2accc3091bf1565e20e8fe6ab2b1f0c3ed5593921e18e29adc7ed26b5564636787daab1f1a343d8447fa62611fc13a558d85d60e5c19b558b8fea1fdc960904d0f861f62ac4c46708c613faac3c7e1100156163cd90e0ab0715cc2b883bcab03253c3d050c99046164c864557f8f82317cabec7d30dba0fa258cc5c307b22c62abdc4d5018f0bcc06351438a5a450aaa2d03d069e123224ac4d109295006aa29401197955162989544aae701dcab951cda2ca222c9bb85df23991bf62e181a108361eec9c991990bbe1bf2abcc7bb0df955de2e59170aaeb1b6c261557387b6071a483c79d0f3e241aab8c69309ed55be36a87d4a477239482d80fb0432085c2ca923aaadb170c59a54ed8c5613442a094ed247d55ae05281ecaad31354063532f8ade4cbaab3c5370c75559644993e8996f2b0c2968cb6aac3558456185371979558e29985251589558629985311591557e30590e0aabb045caadc5432ab3134428e55578e4e205a821d043100155563048578aaa71c1440055518e0a4012a4bc27b292d553e1bc837f18354f4603881ec8e7f15b431584d10a821cfc9e851df8c56477a2c1c4810b05523e268948ea56f03ec95b554789ba181a95ad54725695536238954b91a224a295ac52d2569552607d92b52a8f165428755378e9e1236268853d0919539603c813ea73b222482d88e9121e4e742854ceb99ba434c67553d1a7a253928ddc671209a46ea95dc0fb25754a9629292a5279950062989536a5d718349759400aa8b14ac65b4493892616daaa1d3ef172d49fe854927f004955063978b98aa7f1f9c89a553d831215f2a9dc00f004206422dcc5490b7154e61b082daaa6f149466355359d560a147604903890e178c4815521a246548421c5533809606622bfc04d0afd54c61bd843aaa5f0c2c76f53cb919245949e555298a6254a2a96c5310c7554ae34b8482aa53) (ReplayFast.packedGroup 6 0x1264141870105ee3b7c7618de3008e4c4c767930f0d163b2c3b186c7125223448588e6b1d76364c0528581032942c601c90b0a46339d47208e9888ff39d474c847f1d92390602782f7246111fe23f8e751d324e5c1628ecb055a3ab434e8e410ce60a0c6c984a32ba71b14a95c92911a23aea9cbc47f1cea3a6417b93972c9a3b2a9cbce751d320bdca928e411b2639d474c82f720d23b242518e6b04da4ecc7678577191e186c9cb447f9cea3a6438082f71dbe378c023826d05ee39d474c8ec31c82364c141847f10ee1a2c34b8ecb1d92128c3b193fbad463aee01795d288ff0bdc73a8e990e023b7c6f180471c82364c7358ebb1d9254ac278847e9d7700ac14182f71cea3a643808edf1bc6011c76193131d9e19e49fd88d711b224b442696b91d8a06f475d84a31d965aee345930ead730a0c15782c91d5a3b2c34e84a30ec61b0a9fdc2f71cea3a643808edf1bc6011c98990931d9d390673a8e990e020bdc020944d1d9619cc9fd8edf1d86378c3b196b505060ac4756869d0d82249c843940d1c825ade0a192e6ad6b0bdcaeac04104d94fee73a8e9925df0bdc9d251b9ac4e03ba866c05f03aa029a406c28b0d3a01649fd4807900e203497750178d3a016480b4f13857246e2786c69d00aa405a773c0bd21993aee042808700a604949738e409ceb0c047684de79d3e0c047624d9d85ee4ecc98c869526264c3c1418027009e01046f38edf1b3a593415682c12baa3b3473a8f0d1e263bcc75d8257016e117c02a8085108a20c40bb907b1dcd57561818e6b1d923b2c7628ead094657540de805511b221340424de785060bdc6ec8de31bde37ac6bc964d055a0b0433d8ded1bc2379c2518055037a57cc04256b38d3a405a6cecd9d0606364a6d0c0411b415ac676882ff1d555abe3df83bcad5b199c3d856ab85824e82b54d3f90d895a9e42296a5a10e247ab24c69d2c913c4e78984a31e195a8eaa586c69dbf3b7c18483031d853b7e76682fb1dbd378e6f28def05fa378a9e5c09f27955a861bf9208a9fb03ec0fa80d306f204f44318865128643cca7e569f887223148c791608b2b2314470918f0b2a471aa3fc41928fd14364468971111223a407d872f0a194a462ea9290a5ef4bdc1295397809e4e5ab4ec251049a06c493c5031882a0f6481853cb8bb24f2a10dc1ab0f76106c10d569b890e14a4287465388be19fc23888cf11aa24fc3d086530f225a660bc8830a5034a0499053cb87ce07ba21ed3cb08795a5e0908c9ea5074a0ca4356958c1a034c1bc93baac6b187c3939634ad2706242bd56918c3a15b43d692a31086203ab47c419240d5a3611c9670a52f1f0494b568b848a4152229c3ad0472114aa9ec2010c0d0fee1fc83fa92c31844a9e48f991f217ac4b0568988ee12fab43c0cb1062233c23a56858c2e14fc27c56838c22062410452778dc259b290ed21d24ed147e0fa851ead03174c30c863f0f5a4a8c0ec95e10faa1f0c34484e525c959fe120911aacfb1c04ac35483836208cca41567b836210a493c49f586ea27d2b3cc395295959de1fe84032ceb080c85e5673a5f21b8a9ddd3bb0c714f4621f813f07aa4f42b38c1132919537e8c794de88f7180c2f9855508f603a427c566f88f6026c260566d8baa131ab35c6952989574e33a95d2acd308043f9842d0805583e35086eb2c1d599e843850120be193417244b18b56167c2d985a525f20b4425886e2accb0b3c371501784f24fe43604dd59baa405c251900e9b0700bc6c156638e3e58d2417c61b08ee13da302c42f024220bc30086050a4216cc11841d9a24a07648615661ab06181ab2fd31b0662312ab2ec4e51021596e09381c2acb316042b250bf8dd2591405b90beacaf00ccb2ac6e9016e0374ad3d07705cd4e3e12f825d080d086e9c7821a927724ec62594ffa9fe30cc1be8a9ca9ff0dd41bb8ac8a67f1054ad35147a0da0372891c1b300c53c9e1818f26a04b195ca7f48f7883207d43f091230b2e43aa43ac4870c4617142b381890c2223dc0e1879b10de21d448088e30f66161435c87d2a0031ae41ea91469e9b172c2414f319e6240947f987551fe93cc67fb8ffd0ec24002245cf31267e122c7c44f319e623d3417e8f28aca7172c30e9638aca33f747a882871ef9593e0ff8228ac9b0b148d45345890e14a407d9344ac97183486f5649aa961b12b23c31d2749591633e830b27d11cf630c873c8c83185c32055538c26554ab21c6570d5a1ec43ec54a5884652928b1c3d922c558f6100963c929f4ba421d47a3929e1e8aa8cc90f227644ca8f5c79b23d554161bd83d9087d239e39795188e7b1cf492e46278c4e239c47688bf111a5412b20c7e12c6d58fe92f8670ac7b10a481d54c98a7e556239ec7e70f82532439e880eac770f9c8605281abc6243a4acc8c112b2254c89d858d250158e640987d50fae1aa48d1563787b24482ab8d0051ea20c047d148ff8aae1c7430c8815102223fc3009570ac6b1fb42068814aa331064a3f91548e331c6433852a58b82121c95253078d0a1f52072c0e501da009277cc45f260d3bae77c95191dd558ce1c488b3106e503a851d0a305c916262798588a89315bc2b885fb0bfa5122b18c6890905506e374941aac5f127c238562d8a022472323c5d30c8d20e62bb8839216114ee3ab85050a7558ae2d1806a80db)) (q (ReplayFast.packedGroup 6 0x2394397852f21913b6620c8ed2845306c408982289da71cbc28680fb042d3b3e39787bb10453b2e85d93ec9d93065473c4d879b0e2df2763c4870e5e03ec99c93009d8b158c92e4ec3848e10c40394ebf8b8a46aa75cc0fb0a52121c0d09273238d3ace30b96069d5f4e549894ead8b8a01e49534ea984b6096416b4ea5a11e563262dc3d918b53a8e86e8dbb0d1212cc2ab86e2842b07d45ed90db042907c60f884069d3f4b5c36e839f2ade1c3439d87849d3b107422d47938f2637f274cc7c30d961f6a74bce971f6a3db41428f3e9d2f3a5c79a828d1e413a5e14382991ec539d63c6930b0f1539ce8af81c288ff18742b692a30f5a43ec3ea90d508c61a24026953b0b5a1f0c3df817d0ce2468c23f4e6b8fd24292733c03f253538fe0c48b7c9be3457c8f44ded83da027c1264deb8032008c0dc949a9bcf172c3ed4de3834a37861ec94df238d37667b7829d1ebd36762aa84fc90531f0481b93171051111e88d90e3088e0fa26cdc5c31b2b0694ab9473f8c361cfa6c8d2a30f5a18746d1926c9b1f4e849d988108c8f090432349578c22255a6c3c18918a1349603c88748e731ea439c4d23a322458223fc6f3101d0fbe34287710e510fb61f683ef2171073605c85052c2e0ba2059ce751d560734059847f06060bf47208ed91bd60bdc023931328e61f523d0c1bd005602120e6c0b308fe0c0c17e8e7505ee07347508efb1daa0b0483441cd839a1e846f5903f20d11e86987908b0d2e41020e6c1cd1d36377c75187a109ce3a923d0cd870092349469187a11b1e0b348668d911d2e0184a2c81e583ca53326c8c2cd1c8601243b086730dd236444938d95093246e26cac69d0d7d364671f80b90a020ba26bcc69d1af11e863b08673094a1e8471f8d91068e3a5c6c9834f1d51364e34d86c32d4a249a6c8c2971d591e8603880f10172014c09787a09b0f19cc0928159028e05846c78e3f1d4a02e402987610f43361c7548505205e1e840814d879b1e38fc2528d8706923a5a6c3c69d052e35e636193f920bd07360e68eaa921b1d5c350850502061cdc3d0c90d10c107363d08ed929123792059c47f06060bf473a82f71e0e02cc0e68eab0f423794b5d8edc8f430b04b26908b1bd907763c081610771073673a8eab03ba02cc783847f06060bf417b87a11dba37b477881cd10ee196c84582ad1d7237f41e08ee4839b0bdc02393131e2a3bc403884691ce6079c0de857703991e8623f83030e020bdc12b964d1bc5095e17b96ba83bb02cc783847f06060bf417b81dd04ae36546bc94731b35095e17b944d2c8e3b720eece751d5505de484873682eb1f2c89140b39e0e11a423f83030dd20bf473a82f702ea1264251849d0166095c0bb81dd211609b40208d7883bb0b041638d9482ef3a6c6ef8d8f02ee0b3401e91b88167077474d8ddf1b1e05dc02280ef25ce02ccb138e3f0506364402c869d04f21b1e44d86c5914a0ba20eec04b26321b146f28d951db6056c07784eb0026006c054819903ba459a362d3190096591c6bc8d9902ee03bc275801b03320644327c5cd22cd095e73a847f04ae05d417b83031bbe127425182fd1d3605dc6c784990d7200f4077801301524b6c9f942578e02367491341cda0e62c8a0bbc15902c236620bacf0708fe0c0c17e8e750c9e05d474d908b1bc905d63278f0702ea422c23f8f070c9e05d433d83030e020bdc6ce826d2c8e09bc6f88009009635e432b8dd92162233c843891f050237820bace750c9e11fc1818ddf02ea3a5c6928d230cf60d24754817708e2009c01780391b1e399c0ac806128b202ac0e685d7299905de34d875511ae1e820bace7502ea23546c741758d8a1a7473a847f0606377c32786b90cf61ba417b8159007a1b1c74f8e431c7e03bcb11817503b6399a0bac059017209dc22f82571df211c43c788cf210e20c482f817502ee0ef474e46c78606377c01e869d05ee0a54735905f25ce38fa362c69d1cea11fc1818ddf0c9e19ec17b8027005e00e46c78e6702b203bc97396231c7e076c6f382950d89193e33d847f060639d417b82830c9e009c01786c71b221a746c38ddf1b1e056497386c51c7d361e3638d910d3a0a0c33d830305fa0b0c3628d868d8f0a0c33d830305fa3a6c6ca82b11b263abc34e86c5ad52417a327c47f06060bf473a82f70d8a193c34e8e991d3637947578047055e0ac49898ed31b2a1b1c7704e998d8a1a74327847f060639d417b8d911d320b041568eb31bc2011c98986c71d7d3a6673a86c50d3a1a6c74c4ead868e3a5a362c67b2a9a0a0c33d86c49d333a5c1a48ea89b233a646c882ad1b1d3a6615b82c31d2d39ae33d95d69c8700f40ac92e69b270bdc74d8de51c860104b5b4d8785ee363c6ca8d791b0e011c773493f925a1b1246ac4a3005e579a3d0c92d0d7d1b1e33d802f055611c446a88d7127e24b43d087050d8d11fe7638ec524623b2433d847f1cea3a6438082f71b3a39ac16382c10592364c7618ecb2a565ae2735cecf04da09bc004804b0082195c3458e6b1b263b2c2bb8edf052e0a047564edf8b023082763d23108fe39d474c82f707aa3b1c136826f009601043458e6b1b26412476582ab037a2c0a763cec7050648c4764867b08fe126473a8e9905ee3b7cb269647055a3b2c6c98ead0d3a574a76fce751d3248c4764867b08fe) (q (ReplayFast.packedGroup 6 0x11942ea898f14a236c431a890f122644ec8c78075137a27ac0d29573038656dc4f640758b8628242968631134a263c0e38a510c6a244c8c789110d92243c89d86690cc6141c12891070ea2107c00880231b62064c24c84670ade52142318a270e5e578c07880f901ea49e40ce92c3138246e452a8e910386258484280750bd6194a0e3c9a50baa263c233856f290a170c504852d0c62118c008802308ca29446d886350326243c489913b231e345c4f589bd138206946cd89a90dc2131403881c707b226cc88392c3138527ae4c785d50b86118c23281892372294c0d28d9b13d61b842628071038e0f6451891072586289a68bc5d508c61194214917f1ce206740e181c500e21314370866300320a044e9c3c31cd12696283863114120044011801f0032048c5288db10492064c6c685d5131e36a44d389d30312269468b90da9b5303ec7224d8d8b8614b431a890f20b6004401181930c62092400c80a91b1a06849808da903ea26d26c6c9d1134e274c03c8d8c931f154c4c74d8d8312363278bc72f250534d639787511a6926964f08a090cd2198c3a88e7713b5259635e85848a0f439c3188a0914a2141c8398f171386106c3dd903f0fc225942e089a4a07f18c45289453207d41ce283863114a2439c5049227144e07d420d93ef24fa1bf48a685c1121e44b483952278a0e07d4873918b144d141e28389cc9b63118c00880230322364630d94709aeb08fc1f2845a8a0f141cb3849a5936a170c6d8898c8a0f282411982390a0e1fcc6c8861b134a2812505c3d913ed26963188a511362489c489918f132a170c8b089a18312282a283c9a5047208cc3188a5108ce15bca428a090cd2198c3a889a11366265c5208a43147a489c2e187e10a56141a4d0c4670ade52141198a271aea29944d089c10a561cbc8ce9015121e1554472913b1496521c2f391309aeb289c318823314a21f849278f17131a26f431c85c30a0f1cbc95e890f1aea578c28388daa49f289c119863114a2546491352318b86348a4d2c0b10ab6118c11c82330c622944233856f290a28244d28a431366265c52087e1244e2444879911710021c04a7c84f70192186c1038189146126964d28a08a44f467483949a5816208cc3188a5108ce15bca429227134241cca8c89a4a44f289cb208a1ea43b03ac3939152a3db24449bb51c3870a572a8dcc1810312434c52a51ab9f463f1c17e9004a32f154c390882ea3034e3498c8dba90f7034c43d4f178a4a14ac4da8f171379457e05286e126dd412696692f293bb118c0088023003e00644e992a313b9294682489bb0c261844528512d9b62118c52292a3149541263059048a247174412291969a4b349451550db8f8237aa10dc5bd0435432606c90b1a0ee50b2852d3371379267e99b899ea10308ec8cb49038466240a839d3cd0c722664291852b131e267a824c60d0c1240fa822c46314a64a8c5325041a66e40d45244987a66e261a78bc561131d25ae4b58f1694a3118c5284e778e5e39da528ca572546294281fc4630022008c00f801901124a8c4e04f6f88c60044011819127193d9e30c8ec38fda3642756c18922c138fe0d894809bc3105c9b34d918c5e08049974d8781a637a2638c2cb2be131be3d890ee98db06247474c6b8b82470a38dc1a11d591c4638d8710921b1b9c4864c6790aa217c06c800102013196379916898c70d5c22a4c61861e36825c2c2c7239d2e06374933c954b2a9423192a28b1b2cd42c69244955f1b743c24aa98faa42043c24aa58b9636424fdc3a104ba096c089842306c927e614c8f66920706c49e548eb8c3e477a43ac52b0e5e4a0240ccc571d86111c407c23b22351cf611d96708a9710a4785444798ae3b0c81a911b046e2c3488d823d189608dc92e83d9034a152c39e8c1b07ba485c5578a8116fe3704aa78de1088e105c5c2473da54643ec23185d124ba1864a9d880e8a97446c11b8c610a96361c0ca8e848a97446c92e8237047a312c1ec81a518c223ac43a8aa913f627e463183850b8a471c63a886f10321cf42a5913b18f231b431287bb120644c243ac1a5223608f462583d9031247a443890f310ea2a8c099820690eb069492e85230ba22e045528875276e2a9a5c0d11b047a312c0d2925d070a319429185d110ea46cc9db8c6e91d72a0447583850aae2e0a475ca8116fe01e45c08e3f11d531860d2911b047a312c1b88c6115022dfc6f08413082e438c5c24c6195460dc488d823d18960f6492e85230ba246cc9db91ef18e2319c635843718c131c60d280791bc2105c63c887518e123ae742921d1b79203e95187ad21f2203c27286d125c9203e95187ad21f213943e988eb101d3b0e62b8f6f207e091487886191d8610c403992a30f5a11fc226965ca07f2f647b78c4b207e049412381ab082a41041c2915716f941062e991b318a940fe5518f6f207e0904586503f98ae3dbc0dd8fb5048d3ede2ac90dc98bb186462e4c65a06a31946334437870a105c76d843698bb174462e4fb58ab249727b7d11b18ad3db6090924e9d87191486e8ec29ec70a1c7db4f5f92c25a4c79fc67f2b013cd61ec91809e4341141034f15a8fe44b277cc1b1046645fa778c52b23da18e2772c41724fa0f6421b4ee18ba2568276cc52f1db13b7e2e893b69d973b2ca0e4edd8ba208f488a4edba276) (ReplayFast.packedGroup 6 0xe2a7b1c6850ef61b8a79bc6a71e6d3d5e5c8818919493cde2b8856f0d0a4c22797c053025a020a795d3e10d813c8e02295ec9d87202c7614f1d8bf615b42f692d49e3715b42b995089e2f346c0de8d049e13166ca5b4ef5851200b40de94472c252436095890c9ddf1a84a078e09aa4e1cda6ffcfc11c1e0c0c7c44df59bea0c1418482fb1e5537d66fa8dff05f238226fac2fd060e37d2761c68d2bb13af62c8890e9d2b14fc12643f78dd6507483c82e687eb0fdc1fa4e91805204d4041490d80b202d4486419382fe064a73bc49d1461261e1be898692b310644ac4e698b6a58aa518c03b14613996014942292e716ec4b94e458c26561a048c091292d38f62df96929bcf19ecb174ddf860a5772556c61f155911d634184749bb30bf4a0d4c7b863231ea1f7c6ef07dd360e0388d8292c316fc4b04da985a65862056c04101592e160208b849b1b0c7ca394d8b865a4ef269ac61b21f134bea3d80749a4b01d48fa400788be001a68bc52f256d2ce620594c0955b102c9ad4a7394e62ce2554c5c12a5911d601d847494d720748e5969a94d30b5c0ef82d894cb1f0c35693f294af195c33087c30da2379c3d84a538c1a4122525c1f529e108560d58214949300f49734a45965606245ca4a43807a0304a2a4a418592473a518c68326c6094a50bc67d1b4d282650493432c892826019812b01b127b618383091bbd160e30d858293d74bd47e949e7a22a159241cc67f107127864f389e11e5e0a3414a8f3693cf279c6ec829905423d924f3cf1d1e360a9c79149e1850a0a2c7b149df9b820a247a149db8c5e181c2d4822a939f1964b5649c58cfa4fb24e0ce3320260c2c7ab49b99b4e1924a0649a9a9f6185c9099464934b46fc2da91588c0b1d3c30249a1813e3c424cfc0b501fe464a4cdc199004a06cc55640d18c2203440c5820893331cbc98e498781a604f210dd01b0436403a4b9c1892491188e30e8ec2843715dc74a407580ea27344cf821b0c46439c5214663848a5722311d107144e086e31186170c46174431f8559043628244cf898301f6006403a801f0246188c99b881b141219a43318a3d0ea21cbc732421b8c461744504968b2c0e18fc7b78523043626e455c899b03ea068499b903514a63b1c522421b8c46581cb458a09043625d407d8975131a006403a801f0246206c3118a09002219a43319337206a1d444de89b501521cbc03c8d8a84370044311960700463dbc0c9968b103628243348663043625cc0c48987266e1cbc3a88e9484370044311960700463dbc0c985d10c7e148c00c8075003e5a2c0918a0901f607d440d86230cd2198c99b90350ea2268410d8998934303ec2df8189255238f43979040933f439c3118a0913624cdc513902b111a25c420a87bb26a2285a4cec6192cc525fe1bd95ca87ff106c3dd83ff220516be297850c80eb01d450985af235a25fc4ce933722ba29a24cec237133e42947b783d9034a4cdc52991e910de44ec8998f6714c925fe2d78a090cd2198c3a9915d0ea2289c39784170852402a439c5bf100f0f6443991608ca70f6421b45af8b5e188c76e865322fa265c99b8a3d1412004433480230cc626cc7b78a3103260624214929714861d4473b46539306282499b8a3d0a5e08dc4cb8f6f136606945189035132e260c2e88d248c4701d450945af80ea16bc39e968d146916be03a85af08ce15bcb38823b04662674a42964114ad16be03a90e70e7a297a283d5e32b250dfe20e83e308a90716206935e8337246c435813a81f310a407ad69d291902260698ddc80eb01d4283897e80eb282429685070c6201d404480f501f2066c07d8a51038a51ac4e141c5838a066a0f5c6dd15510716504852d083648ea0cdc089139903e6883824c81eb0224504852d01f203ec1bf89d101ea17040e289db0336277c3058635121e44ec87389e103d644cc0e389ce838b14b469785c1090e188cab3890f11ca44ec21e89e1290210ac0e2819d1e12271448083e7078e3bba21ec7bb1e2d0dfe50480f901f6022400c852d0cd2198c4c7915f13b627141408383038a27843a8872f0b163af43b68295086e3bd41f289ce838b18c488389cf14a20f5c8f240f5838a282407c80fb011214b4283863113a2159407a90e713c103d62e087bb03d6071c4e78417238203d44ef41c787463a720e2ca0901f203ec04485070a5a18b44f081c5131e27440e381eb87aa0f941f389cf138a105c1bf843c838f263c2d685af0bb200640f581ef25ae509a0e2c62d13c2282433486631a6a276a07cc0190a0e007c04481231c8903d6008856f0fda44d4b1a9477100e47e2044c507141245f471f84670ade5214a36852d0c62294431c890f11ca44ec0448a6b1482105c8988edb0bce29944c78a4b08524f5c078969c811338fc513946d0a5a1f843188a510c72243c89d9131140901d64ca80750b862824296863114a218d40088db10a0e006405489a501121d4c2b280f901ea46dc4da40f9a36e291207ac1a51226463c48890f3121e44ec0c48ebf22c228ac9009107210a2932044c5c30a5a18c452886351226463c48886c9121e188c0088023003e00640d280f5011226d44de8567090e02c448087bb138503d62e189a1034a55cc75f81c5149229144f383d512c21b74906407588ce15bc4d294850b862824296863108c6))))) (q (q (q (ReplayFast.packedGroup 6 0x33dc395872f19be12346745395a8da2fb43dc83e50c1a10741d193251aea102455c81f5241e49f462b887929e11ee6883946d17da32a420587b8a6d356bc65252f78a56578a974c7210f0923d608988f513e7038c4f951c5a1ce3032897c5211e6b16cc93c4c21a9e217acaa9443982420daa0f5cb8d164610e48ce890f2276329c0f58c832266439c65441eb83d6329435d919d1222445c487913b0b861eec37e87e126ce42149498bed2aa6104c64c872b18a22316090967883d707ac35dd107195107ae8ce8913231e244488b890f227618343dd86fd0fc22fb440e82010e560e8c9a58ab91b3630841f181ea833f0f640cf44398d762e320cfc4170b8610e40cf96368d771aec5918c83233a243c82d902b17da3cd48f78ca88d7751e465486bb0816107c3f682010802560c201862f0862187c556918729361e9c85e907b217244bc816807306823ac235dc40b118a1aec8ce890f20b6440c5f648c595f21ee620d95968d771bf45b14595a6d259a2213c427252d12a60698206838351e45a441a3923621ac4fa419f8bba4ba20c3d1c5118e21a4462918f070a01e42ca91c70382050425486bb033e068c0c396868f6b0f9c74f47a38fc2182c2e1910f166a470448789110f6a1ee489d91171042561c33c86e70f45165603c8595087d4ab61229124a5574e5495545e1a55a178446d49658b8a01f44b24475a5ee11d2853c25d04be429aaabd38d2a7b139c86e47978c5e0ef4ac187972a79553602395eeaa6b373c7a882a31ffd54ce713900506063e8a0b8c171007a05ba8b1cc29160630745b69163184554be2688110880b17cc202552da8760d92a95d4b1262620429acc0550d3a4d62a01d095280551ee3f68404a5f7119ca3d4fb989464c227a1c9f91f8d3886159829893f338847d142998d5a5432146c28d053250c44fc8fb9050a3dc24fcc28713f10a367a18f3b054a0a346d594311e49370614c8f431e760a946d54299a5f6370414c8dbca5f70a7c97d54fb8206217c45a54d78c961cdaa69cfa329ae3f1aa60c46508ce146403a54b785925142366c7410d9a1e2aa4dc40b28f9525e01d94898d0650820e6c6eb039951ee232947b00e93f163a3807528c137c60fa81a11be25a0a7cecfc51c4a0bec7d04e2185f6389a6ffcdff29123e7417d8e209f3b3e74a44c30905fa381aa40d5351dc551ee2a7851a8043003c0108198a8ef176474c90f52ade5782753c72b0e5e557464d4e9ba59e08b26fbd18d0fad37be843941c9bcb1bf461449ed9bca27b475383051bdd379674d952f1bc937d66fa8df6a8e706549a454658082513498987d49e4f3abc8b34e15a5a6202c95d4e0d85f20c147064e05a8ca3cea6fbce151bee0c2c7934df79bee0c0470249c997b6272443c546b8036003407754659f1e0bfc70b4e118616385a6fdcdfb1c2151667008f3b05f63cb2a2ac6cb21e9514e0ab80ee90ef1a2c43b52bb8f4e1eac36e92baa88f1a549874e2b856646a26fdce2b060e37eaa15c3711eb20c1c1828e368f8f3c642278fd08e971d2c3e395a297a701e45e95427802a00340535423801a42f29a6c3fd269a100a9fac7ed2797187caab50c58c0617cc18f90c490ff258c43f8206a7734ee42f9926ca2eb186c2e59166913b19e444e49f581a627d2419c4d122e9041e083883310b54ef69008800a4731834a7894f32d2a07cc91c53978b02434c3cd8181248548e60789238a417105c9054f8d87ce3e34788419b83364c827c6c1e70362093279cc7f3080d38566fa8f391f1a0bfc70a5377a27645942c648cd919a53c2504c30b14114dbe2d386f723194d7e1f192c10fa9490e3099242a543113477144a98b8a23848c792a109514d6e3aa942aa67319ec01a8470a4f71d5493d4f1d80863c72997c69106423684272932e8d6b01fc35a941ca65f0c8483a9069058a131a98bc6770546369a985c2ff1a754c2614b92e4a5eb02dc14482ff07ed1e663d38798a5cb00a4a694ecd816637bc76682ff1d4d4b3630d91dea5971a2c16286e2a587187c27c52b785125112415c07510561d42195c691065621da5efc2fd025a37645ef838aa3a31834afa82068fe34e040ca47ef8fde1fc48a791d0a5531a74851529984b609741b3527580124a62906d66b2419002e0059274a537172c94d87af0fa54a9ea85878525371a243439166a507118ca4081cb28e14a060ab8458a4e71834499526d846e4fd2927c3431f4549261258f06a4771f042e882630d0e1f6a91ac7af21850f261e48fd4a44f0d847be51b18c261f7c2f890f3222e082c8d887fea41b420c34a95de89931a4426451f584d61c9419951e984824b2a8e5c42925a146e611281530499422609980de9ae7202c9314d6fa1120e2a68fcd1f1ae615dc6b751b78cf61c228c9c5fb0ada17b483a84b309f945fe12e85710ade1bd43488670a2bf0a44a01513580b2095484388310ca25032896c29129ce500a88acd5f0ec6357287cc39121b722cc852c92b0d8141e617d80b720f102460488024a0f314041705073878234fa497c577016e24bc4678501285941262d387d8a083235c49b892d27c21b0a81fd54b0d85406e4259234a027052ca5d500f8ada15cc2d4859b033207b2805c2c92bdd3f062d2859b098a139c2634f898ada15cca994f6f858a1f627b3c67705161a743614f658ebe) (ReplayFast.packedGroup 6 0x2d3254cd54d1532328c5a58afd0a3e2d4a54cca9920035904907923b2acd2a664ab8a99160248ec0c490008a9710c4128854a9a472d546808d0315b6348c80f454b882e152aaadc3d91655452e1eb8bd6a2430f5c89050ad8d121b8a82cc7d7215a1f6a47ec25b04b20b522bec8fd0af9305e3428f12982b1eec3129103035641624f7d55b27b2305226bc7bb263a1cac93e88c1082e1cbc626824121be43b40c083d523d2079c8a589ef187a025c0d7854d09ad3056873955b182e5634aad95a116a240c439e8c14ab435684aad4ead8b7e3ab2ad0c7bb0e7a564c98e90310e561cbc5a181172991564e20b94a715fd5636ac693d916a95636818873d1831305eaad8c1727b2483c39e8eb9ac822bd260bd55b27b21cf48738c1721ce33a68188b2a982f305c5808ce90e0a2f942ac80eb1d71556e873955a9ebf1f947af5573a27643cc9009130aab7556cab7c1f519a210648a6918b195933466688cae92ff25fc58b495783ea334420a8957169d556eaad8bf517de543c5f9556795f62c046f08afeaab73be4aa6c43129420674a91d4ed16562ca4592950f882e4ffaa76c3d9294e27dca67c417195d43de87b8b54a94f06242df8c8ea9430804214919aa93f1e6c88e546186e2548ca4f53278a6a4c9aa02c3d721d91c963929404a4130dcc9045455aa1e52aa9fac41503ea27ea9eacfe708663f725ded0f3222e2ef29dec18910e53c2e77184331e154ee681683bca6d310bc117936500ea3a6a117c42f0c0a04842da822ea68b456421685b524f14c562168201080d4bce0ef8f06a5e30cccaa68336a4d300540d792f0a4a70ccca6783369cdb15d40ca843104962bd40c483d91cd948ee2dd85bf15f5293e81a8c92948f1cac8a7874f149e4d1481a8a46a29f1d3c03a914ea2f345e49635229a0562a4a8b0c3d7184544de31b890f20b640ac5f8510d87ae3092884c1890b7e4002651d031194540061c288069f1b0454aad4d23831216fc6914ed3822a48a275cc1890b7e18448b08ce910e21c0436484fb08d238f2674c1890b7e18448b0887121e6445c9de49658a4e2592668c415229933362e88cc38ab2469a651cc0f193306945054c8f87b25a7a606c1a507b2105c8864c09882e378a601c42d01e92ffe2ee94f097830f648764bbf8aaa08048cd80c70b4616ccb379246977b184c61041878a6a061a5ddc409294d2ec61f2841d27a92e9e21193b891130284929413b911221a409d4b638302257a5a4c6010c0610025a3c42308a92cf63ea87bf0f6107065fc91ad17f24cdc0e04b1196922d1a286c6010c0631da0e0cbf9047a2fb46528b8d08622fe41218b632c6a01cc81a8245157207d45d381c1166e3b7c58885350a1a2cf25d3c0d306fa51e464781a100f214d40a0886320b644dc9794b6397f2091455c82430c2e07ac5dd8ae916c62ef45df91070ba240d476f925717822e9c5d885230fc21cbc07d871b1d7240045354bbb97f208f45dd8c0919ee441c64c4bbb97f208f4121861703d6328c5dd8c0b220e40d476f9257181a2ffc6018523194f1f842f0c5c5090e1cbc3dd85e099472fe46519107241e32a2651c245157208f430b91071dbe495c67d910919d2148c7694b49a41e2d2264cd20f19f1314635387da97f307ac651466581a637ca084c4230211005e2e893150f8248ec00b866504b6003c12c87db0dc602a416a4bbb968a08f457c4b63977608f45b14b0f826e18e2517c60d17b927ee0698379161d27860528f8c82e317c430084f882130e8c2ad95b500ea27ec11c8109022605c20f5c1eb1719254e29687bb082e3b6c9a8872f121e25b4ae19566913b1074ab74719870a52845ee46bb8e662272085c28d13c1031e07184d5040a042c06341eb83d61aec4a98a2f0c622fb48be8ef908525a7407881210e323be455c8bf9085206c4100862f0c1a176431c9695121e314447282eb194e1f0479c95a32b061cac2db84850a1e3262653cbf90c1a18e448d886b1196244487981b1193232941c293d10302480410585e9257a32a25fcc5370a5a339a38cc60d01e204846618ef91572333429b8719085206c4100862f0bb21f04ad1872b06b618e479c890f2b06239493485b68e33333466895fd0c711c3e3878718945f18c45178c8317da45f477c84292d3a048477c8ab921ce183464c852d0c7232a4487913b2266329a517c6310c3e1fb438e8d2f2cc647c43d587a7145e2fb4100917d1df210a4b4e8ab9271e03c4a308b41231a515496b878307ba148cb4a4a2f8fda1c748f887a70f56187cb318d2f0c1a18c45178bf918965184100917d1df210a4ae294ed2d3a2ae465c8cc301e249cc299890f12222394879926525bf17a4a78521d881a4fd24f4c553014a49da4a9c6bb2ae6254c87381f51952462c6534953a1ca07d4306841512a627a420a81f50c1a254c96f8ab9243a3144a988ca4a5bf18349b48ca893d31fb430f871d1a5e47e4b3187ab0f4e10ec1b88c5129e60dcc55c92df0ab61b743c489e928c155ce0fa958d21ce55caac6d58d21ca3342ac6c60d0f764e4c98e85c10e5632e4ae2848d199a1cbc66155818db61e1aab9ccd12316333aa6dc24d1e0d1aee35d81eaa95f1caca5553958a4201d266fc0c9295d1ee62a994da8d771aeca368bed272a1ee466f556f874235d266fc60d0f764e4c907931d0b82)) (q (ReplayFast.packedGroup 6 0x2984266950f157e0f4cb3d8ca301e2408c48d88cb121e44ec47283d30362176430887bb082e44c4b508823143a327c50c85e70fca1f8c613873327ae0f9c6918c95030255aa266cabb195a133420b89fa899b59ec65180f107ce1b742ec87530c22447489990e9141a326c508879b0f3a25a44b683790fb2445c47485b11c8a13344f48c90899b14a4932969b099a1aea530ccaf158232d42dd8b351236232c5308a0b185129862ec86dd07ce16ec59a891b10d6232c488911721e6243c47281b10c2259ec651839f01e23284296923918b21c845318c9724ca29842f491d727a1298e05295390f712986296861124ca17a42f3947504161ffc09985772549282e1eb91e293f746249ff916092ff3be41e945798fc244821e9c1f9266e07e41e990e712fe27ec5929023121e44ec48890f31236232c36485bb082e44c42f5871d0fda18448fc96350f362c34106857929e6032423494f914e127ee1e981f90fda47e43cd8c5a92ff2cac2188c5b0f3652842d185b52afa43ba492c7310e6624921e9d0e712fe27ec50e8a1907a62ca24fdc97f082e1eecb209523164a163c8e0497faa460694595487592e621d44fb49578b6a168c88e918910eb1e6cacf444787b20f5c58543c58f764c720fcc3c510ea07e48738447122e59fc65987f90c222af45f8963513f5111e1e2887503f2439c2238b2720622fc2223c447082e529c5934447901e15d40ca925d148a2b6430c86290ff21fb4100963d12fe034c223487583f20f148738875141632ccb1e8cab2046246c465841729e6315243ac1f910ea255c505c611195616ec89b49579df22af243ac1f921ce15d40ca843110ea092c9a48b2690eb10c4a50819d29da2c9a23cc7f9024a111c48b861127ea2fd20fcc479078a439c43a81f912ae1fe4b1a8385024a184486b49fb824a07d420c89fa92af0e1448b886e83f321d423c83c521ce07e44ab8fb3070a572c5f749578c2259ec0908f3f12ad2666297899892af0e1420b843b19363b6c46041f992ae58f4b3d80f1195e14dcb4a8c58820f17a42f581f903ee4af4083487588f204941e290e7086221d488d925d048e15d40ca86190c520e1409287f90c221fb4100963d088e034c4bf90d7148926664c3872f2bc6218a4bfcddd1a42551a43ac47921ce21d44bf8b250b760e14308894f0a32106457a497f90ea11e4873838529be146243ad0e7078a11e4092843104a25234b1e842901e221d4811853712265a548c78ead161921d62ba8195164a0624a678e7088f30f14873847910ea245cb3f925d15822a4c3dd931d0e5e14fc55b4875a1ce11e443a897f1576408c487905b245125fe873895712fe07d420c914d0f763a9c98e497f97de408c487913b0f76105c9a88823261a2faa4abcbf503ea334247cc7bb133121d677c967b01e2048455d8ac110ea2ada439c61f22d911e61e290e7086211e42e8911b10e62326661824690e711e43fc873d2c7a111c1bd8957148a21cc53d447988f223e44648957a9be29c2464c4311192092c4ab93bd0c22282c20c897f12b210ea505d23b15f627be20b894e92af10341cb8ed4919310c4a5085b3277a105c3dd843b1182232489d916526a2408c7698b3e91f323e480f8af512ab452459248f986f658f480f8b0c88f311e49de8b2a88f30dec23c851992ae304c64c8b0088f310c4b1e94a118fa2c6c0ce8a0a886f1c941e7c4fb09fa11e494243c591f232c447c83cf078a27bc8738a61196a45ec21b85670f762fcc76c931d193e1caca728955192910de1c287bb086e3b64893931d07ae1cac61e85670a7e13442468519187212142de8c14886f1eec20b8bd72296313421b88c1118e301489d886910461caca64848d01e24c9c60049fb93f6111a530cadb22f62a5c20c85670f7649f498e88c10e561cbc6268ad11542539456789558b7a3054242853f247d23e61e783c521ce23e4659917b271523e61e783c513de23e43ca917b241e2a4a47cc3cf078a27bc8738ac1070a45ec437d5cb17e91e4630888f8879f439c2b389551aa6340c5a88a6314c218941e743d38c4a159c1e7c1a50b7e1eec756886f1202105c1ec88b907a61a9462d83cf0f2221c4364913b0c223d7c8984d5392aa354c59450d7882e111c21d89fb118217ac8cf4d5393de25548738d532212435aa6fc4171d5a0f64a6f50d794f2407e20b94a69aa72d548848ada92ab439c4aa8cb32c822c9a4aac9ef12aa1e5454c4bbd81a621fcaa94a99ac8229c24aac9ef21ce2a6456048f992aa23e44b04a99a1ce442459543c59532439c4f783c5177a32c2691d02312221b242dd8d52977b27bc8738a99078a2ef46918cad1f67184479fc4170e31354e4a58f3f0af531a6100842918d1348e56a85bb20464fbc20b87bb121e2a5c89d935115a2328e090967a977b439c4f78a99196a0f161e28bbd226625bc8b2902319552ef63ca950f15751e561c290e8878f0d047d143c5996617643088caf15821c6420983c52ade435c5fa43c5995e408c48785670c4216ec3088ac123ca1c641e383c5120212141df8d5307ae30a4209891b10d6232c29b83850862093431781b1177a104407a80f107264f447d987950b6d2ef63088caf20462b04488838523ca2ef47e383d72b6231625a6d2cf2cf52a664f790e72a9a2a646918b4b882e564c0fa9031229a) (q (ReplayFast.packedGroup 6 0x143c2858c4918ae1cac26586dd073e0f9c955919708f252aa28bcceb19ba075c83244cd88620944058948d294218342e585b3099a18e435d85230db65a22266c9110a2e04640da81b71b62172c92389a3099a1cea28bd11721e618342e58583090206048ba873b240243da21fc0b1158104763068639121e145c48840f997f202c46808ad701f204742e5856d0c5e06c410080b114be296c69a861b10e216dc24280f10e7e33b48be843f25ae31144128a0a90e31f0c8c6904d24bd209646088c30a2f2394412850a887f148c2948ce10db6434c23b81d70985047607c8d350162340456b8a5b14be172c2188251169e0f640d284292942046408e9365248e133424091750f361ea49218fc5118621c4505843f293a471c622837118fa338439087b881f310c407c4335804204345fc83350a2e2b04657967b01e2328c30d860d0b960804317807510d2340c6779599121e244448d88e5104a232c9eb8a0b19c6311c23b80a50dc20f9c9484869836208041c28bdd0a6e246c465886b14464f440c6818f239520962b685e9099646c430346afa6de413c35785b68927477c3fb904d231a124a28bcac10a2e32cc306955b23c9145e52c8a5d19fe34045a783852ab610fc0c388c3272e338219ac7c122b210b410087f3271e10c460185cb0ada18bc19a81b11c7e16dc3578517100f186c82b43358862094421682010fe64e3c3e091590c0a4da403a83d6821b1cf419a8021100e04321eec8c12ae6230a086cbf90862209443490fb25460134317856d04021fb430e86070c4606c44818233021a06348418d4b004a210c270825d28b63b3420683dc90d320943d685cb0c3a044c214902d2701209641284311df252844348b29082e206c218857922c521a659484170c1a4d9c4ab85c10dc22c7a412cef91649201e19a819f00420cd45fc87eb8f76105c1ec96412a42060487d8cac845308cc11447e58a3601d219ac73d066905ee3f590fb0f5a172c2b693812a7605ec8d1918d25f21f4a3f1c62f04021fb4b48433580420cd405883690b96186c08980c708520e9497d9279205a06dc38f8025220223d238fc25b04ba0d9219acef900421c7c19a473ba462467238fc61f086247bc1b487ad21f6172c9c0817b29411aee306919d0c6e170459d460f8aaa4e7228cc5810dc511e603a862f04b6491c752433580420cd2223c6f30e5110d60f58cf2866b080431784312942044c06384290b4616a42d981b7036a3b4c03a8435066a0da430d8447169e2d545a989a31636182c382837b177e009459d91010902522c2089602888f0da43178201022610a421894a10b5206dc0da85b31da60cd403a819d0b46031c22384cd08f2170c2e28a5b177e3382266c1810b06288c012436983d633d219ac075018e0bac1cb80eb06d60d941b4943b0d6200949bc904f04d205b4274833488f3201c647837b0866257c67f444798f227f463e802507b22d8c2c14435886252842d98ed300ea06d40db8429018e044c10087f3268a4e3c0128bf907af12048a8917487a701d408741f98302437a010c1f9266e0f5c87381f907a6111c010951d08f2008420c81f52056221482d90f311821844218820b041a060406484cd18464584904843518a60dc438f81c4899b17641f392d725ba16d46f64479aade0086010847917e62fbc1418611086216ec266963507b913361b989ee876b02842b0966c804311e45f98bcf0aea10c41f392d725a61e6c1da824d25b60604010911313ae3a7a1dac3e725a61e6c96b85b50bb21b741da809f1d520b740f681812632444c38f89d7257511e6a878bee87af439c0fc83d3088e13341eb8caf2cfe267423c8ac087af0f5c1f383d5099a2fd42dd861103ea30a420a902b0356221482d90f31182083421a920901924eac62c8ac10e3e454a1ebd337099a32bc5fa85bb0a32288c5138c29082a40ac0d5947707ae416c529870d0e762304291843506e21e2228cc6dd073e3aa45138e9e899b2fd499b956e8123043c0484447888e07e41e990e70a32133430786bb086231744aa46bb87aa10c462e87e515f5183e0c481f907a614642188c5d049615d476444cd965640c43f6897f099914660fc83d321ce1aec28c4563ac82304228cd3370a31111e0fc83d321ce10c4223856318ba15d40ca8431049639b49a489548ac733a42b186311cd9133662d8b00888f439c0fc83d3099a111c3079031241e5014584460fab264624b2083d715e1111e412856303ea105422394d48ac74cdc60944cda1ce07e41e985630fc6209430793370999183e2098431024a091c77b839f1e15158e2b190e707a62094318860e904b18c428c4563a1ce07e42b187e383f21aee1e993370c1f439c8008b4a8ac71b741cf8ea9195e2b042e892d31dc24cec2b18e990f7e01d473a44cd982634043078b4e87a707e487383d3099a1f8c1f383d50d762094811891b119658f4aa7843e904b0f9c1ea86bb13d2245c30884312c7a59ec651954f07ba03c40698c9b0f76105c21a88cd1182231c2f5913b10d2209409e872b0a52571464849e9922e32ba4bfc79b23f11f8e0fc83d30fc6133241ec1212059208e7e28467107a01d235dc6bb1df21f8c1ea891715761f9620b91408fc708043f6842919464e3c03a94770e1a1cec5a046bb9df22b02266c3d322f625fc1e981f921ce) (ReplayFast.packedGroup 6 0x1f9caed8c5f25361f4c40986ef21fe0fac3cc86712a760f9c0e784af0fb9043e87d81812c95024604880f90042043c0c7818726520854560851f157d063e0c38cad265220920c3cbef03d62fcc9948bf5082e443c9b3879b0b8216045f4410f804203e4048810f030e063c10a860d086240aca0290df20b62af454d8181121e27845548ab4831f03e40488187108203e4048802117f21da40c3cbef21ce2fc43068a930e320e1420b886e82d71ea41b4410f830e05ac0fc85170862043c94b818f0826481c4c9418f8b9618b43e095112afe37ac0c741f982d6061c0fc93290e7507e62e584310a9627544eb87c12a2255fc0c7c5790e7105ae0b58bec830f2fe40c3818f03f2085630681f520562214879820d20b6243c58795ca83f310549038a70831f145c0c3c18715262bd430683d923ca2fc20c3c4350a9505ae0f58bc11689043630990de812302440c380f902d607e4086818f07ae0b720c7c5b51342060420c82150f6610640fa8cad0c264364922410d830e07e404880f9021a05ac218818f080a0f5e28f83d6880b10c40c782dda2c223dc65641f981221b5416e80f901224ca40c3816b04f616d430681f913410b7607c810d012205ac0c393290862063c13dd4051851063e1d285cb0ada027c1f386dd05ba23f416d818f0fb209ec13e87a91f8a153c826867105ea10141348711286e1e1c9e486ff0ac213649348024880b104483d84051d5d153e03a854f29811b569948cae8af3172c3d786d50fa5063e2e587af2b59061e07c810d012205ac9948bef030e063c5f9456385d651520c3c5cb07ce2fd420b8bf30dba443c3cd87d90f6647dc8e085c117d105ae9948562821f1d0c28b4091821a03e43ca87eb0122043c0b58cb30a3e32c20b5c16b07ae32d44668419243e15e20b5c51f144640ac933905b2a52325a087c0f9021a1e543f580910c1a172c087902b226e416c2e0890f21da437c649863907aa44340c080a10dc2148c0c3410f81f204343ca87eb012205ac08743d7a80a309a087c10f280a278c933410f8b961f04316856d0e96568c3a792690f8218b42e5856d0e9601ac3e095a30e9e01d421595cb280a51844f183d7021d05ae086816b0f2923363068ef1193d15e664a81ab0b8214c45294091a1ce2fcc048818f97ea15e45e7409187ce027c1ce88fd24ce063c08b854309a20244232851a831f01d4048c3e7013e0e7447e85cb086234d430d80c701221e6c3d48a570ce20bd4269818f08223abc7ee8fc729a610cc8878be4831f031c1f3809f073a23f439280eb29d213fc134857f13424b8ca65409187ce027c1ce88fd0b961f5c8b885b1031a063c04848c7831e160a461c3fd269e100a0e5c61b2b761c94757416b8f82568c3a780750e9610ac31685cb0ada027c1f3839d11fa4544b1d93c524d255dc04f839d11fa01d42b6818f021e05ac75282d527320d920b5c431039606cc0b58eeb293210423f5c0f90fd621a65f78841995a20969078cae8fd703e40868bef0ed332b430987c12b461d3c03a8a0f22a2437c0c095768bcf1da442089450bce25723cac0f921ce158e2b1873b0e871d0c594968f19691d0e28f8b1916551cee39d8aff033e306239dceb917e9158e28b854b95f6158c609451797822c9221ac9d50f8210d4285c7a90f5e0da221ac9d50f82172c69a861b270645dc1b4d14f2b45043607c80210219061e96284c6821b10d487381eb06d2483c60340f98042043407c81870fc647bc92e8ca915721fe4b1e881901a610a43f682010c3218bc20b8d6d2a8e38b20c3c021021a03e48bd81870a164cdc55f8b291962145c1c28c091322325228bccb10ca6327a285d337030e142c54c8795164d142eb208186887f14fc268842902423cd428d4187a2f6061c8ae8b2a830f10fc99b915d206a0f645128a211966061c64b443fa2ba2b0207cc0f9021a0084285843f03621fb45fc862321f606340c784cc87bb105c1ee843a887f10c428b862321f64a8ca9d800b009a10fa28bc43104a22ae40f58b4507b2105c21884292c7a52340908eed18e633941bc86531dae33c41cf83e88a1703e4086802117f2142c28b854b0c1a328cb3d8abf01e201d420b84311436327c08c852d0c72243c48d88e52276232c89896a10bce309c93289e11929152e20b87bb0c1a44cc2bc911d238225bc3cd85c122ca10c4651967b00ea152cacc85811919152e54d897d156a04644f04517821a152c07c450b97f2142c6568ca300ea59ec309911d0f36283c08c9576899b080421484cc8a172fe43f58b2488f31d0c96340f9821a00845fc847901f113369c792d088f31aec23c81b121f60634266860d0a164a8c026862323de172cb3d80f110d2145a35dc7ad23f5145e1008a672395142e95190fb009a188c8f782011312472a266d0fb08f206340d892a3009a188c8f7820114b6472a23cd2a321f6013431184312a76002c21fd24729410cd62b68d350c360476826963e81f3008408680f9066904660c6818f259d03e65fc80f9099a10fcb3d80b122fa328c08c85230a6614b428b4119a2fa03c430680b10c725a5448d88cb1416046412d825913fa27c41cc86dd14d104666518075023203c430d8d35016215b4100862f10e2047496b8c3e823b172c2b6862f036216dc242860d0c72243c4728ca30852186c0588201023a)))) (q (q (ReplayFast.packedGroup 6 0x219456a486391fe07d443148ff919a1e442ed946d17dd2196a3688651821220e0e08611110523362ed8b24918f150c268951323bd218e8c585968f2323342edc597000e1e4443185db081643c430c81f505ee448c81a8a71163e034c7138215038223fc3088b27041a14d443c8ff920b6239429f8d17164108562e382148bb7218c75985d1266e40d476f8cc314e6231c9078a790bb62d0a463c5d119864cdc4328a7690c73acc8d6823d15e91e462cb80070f22218c92e85d100424cdc661853f190e2acc64080fb133121960fa927d11b621e45ff486380421fbe9078c888f23231c44246159e9e388c17f8f9e8b2f165c65744d59a6a13520e7c517039d165e2cb88f68bb707d407d898710c621944a190f30bb653c22aed3191ea1001e003855d18b207d4629918b1031157600389570fde255c2ae8caf0c2a10243cb4615837610241ca90dd0c2a174420e82eb08aa1e441fe83e303024e0c92984e527191e4620482eb0f21255e003855d11ee008490785af030206246448955a1f6320a47bc021191515762ae88f718a50bb6176952d06d523de47b855d000e2ab44204917830216ba47bc55d119916be0fa88db24fa21e4900455d8b5e157246dc41b297916be3fc96351031157600385af0aba1fbc9078c568fdf106c20495968b5f001c2ae85979d662caa2aec021087f32249078c8a881f16bc39793011a2e165c474896d252505ee39582dc800f1574003843f0fde2fbc629840f0c5e284c0dd87970c3a4a8c3d68da302f6204a3f7c7f91032103cae687978376124a21fc0070aba00846258be7004206ec3f18195190606242068e8e874f01e403b8c2a800f1574003843f17de314c1d3842304024d2c100840907c6308c0dd8abb00ee0bac9a6800d26c240b48098dce88a741343f743a78f2e314c211845304020e9c55d81bb18460f6c03b8dbf05d6509c9a647978812314a3c9c181031255dc0e0479187fa4e0c3c98e8e8bc31144783443f887e160e5f98bf50fc2174499b8bf1206a3b7c8d38be917d6148c2f0449383820654636443f837608f489294730381001e2ae80071199046e29385e0800f1e5c2e88021000e4204559400780424cdc6438c8b19121f8430989ff0236320c3c8879f087e126400389911901001e0c485bf0ace1cbc84288db12d2122487986c9040e082c0038578887f008464487e118fe14d42f0843f1901046e81a8021266e321c09287e1037631fc03c85350bc2320429f811b1cce374208dc4d10a7e34d42b68617140228142e8858302361744314820109251576010855d189623dc58b946d17c123de2ae802118963acc0108c4b1dba2bca2aec55d119a2fbca368b24919b008464248c984ee52ba2aec55d118e0e5420e840904861162463d17b0f2f00845f3455d85d622141ca850d083a10249bf83fd0f2e4154b45925708aa3f1c53783e315e20e0c57e855d15ee485c8ed4797847a4d843cb488580422c72437cc711b9d20e620a90ea83fb06d40fe919a83f341a4a7c411189a2150c08881f8905f0e6497448278402472a16ac6ff017a2c5416a48258c364e8a411c7e12aa5203639792f68e1f1c3c27b400783ee001a3f7d0d108051cde35087368fd700e441c47e78fee2d023ccc67326b51e5622592a08f0f0c0485f4769828a4b9a3a4c0b514111d0e3ad94288e7716a47344739852e57a2087c465021d1c6e3f993148e3300b498b47118f7e1e6237fc14314911b5619096aa8af3184471e454f805e379a2a5c6771bbd147e0e08b9a8a2f173446344d98a5e3b1a26bc6612c8513563d69652895f545c93f44358ab226a2202c2971b250fae33b880c87bb1a6c93d43d78a521c6a1b4c61314950b761cc94aa84f7141477742638ec63ffa120d233230108569bd955728d606420fcc9f302d9076638e81cf8aa620bc0c7c4d521a611dc2a9818d2169043e32e866d104504362328467272903e6272900481231fbc3a4402181224cdc048810f01f200840c78215039e04348228cb1142a5a02086c1cf205622344b891331966073c086818121861ea49c68463246a06ac20a81f50c2a1f043f988272c16291c4c2915083af42a419a41cf84c607e4120911b0f5a43ec95181d921aa1f540eb84630f863a8cb4081cf11f9090612091c3157d0906815888d12e210541208cb51d9e327a0fcc2630c2a1f040c387f320aa4a0c0fc882714364542131d02b111a25c40d58415021a455c89990ed03020e141ea90e704f647a4560421597e208544ee8bf313965a02120c24129b1085687382150f3645145fa4215a18606049ec8a93070a0f745fa41f983b2098a0e7c3712b95063e087809101f2174421888c92249043e048810f01f200840c7967f15722fb40e7925d0a4617449db8ce729fa58d463a41cfacfe470c55c418f81f2024408785d10862232488d410f812203e4010810f17da439c20a81f52b96063c67b8a5519f60e14a5e8ab90bba135a0c7d0ed07aa572ca028613241e437c67c8c4103020e148f48ab8821f008408790e717822c42087c0f90042302c57c964123890246048810f0d7600845fc410f81f202440108bf9031e043c0e78bf121f606043d683dd06f648745ec41cf830e2fd20c7cbef030e32bc20a90fb030207d486f85dd2979061e951846321f61eb430e85cb0ada18b43e090e32592) (ReplayFast.packedGroup 6 0xd6c1aa8e5d281a3df2284c1331ec912867e38f51053600b427684f31ff23fc409c8683093e28c423894d311b2213479780831cba015452440bb9b9e3f1c7a8829b005a40141838a17112a215405d90891c4d02ee7e390051ea20c1c6e7802d0536285c44888b114963f1c8028f510cfa0c1c6e7802d0536285c44b883f2c42401c44888b1112a235c44788590a02421c6b28d690a46139c7f884710942126c5798e5d025a014c6ec8fa306aa3df41ac940d070e3f9c35183cd082a1664080810511d202ec2844af39ea23f1c1838dcf053600b450b888f0a020d6c48e8fa295e31d0c4f44adb90a6224c4c44ad983be09424d1c75d13452b5e0a88f0694e702bc05580611efa0a545394ad58eee275a568c1531e0d2b3e33c870895330d8472e4a9793423df2534c6771ff23974803875b0a0a1bac817893d125629a414182a12c4629ce9798fdc94d31a6c77786c31efa126415b962694cf1d9ca014a638cee1a747b389271252421c44882790002369a530d4170006369a52ed28b111e421c280960f218e3df472e82bf136d296e13d8e5c94b3373c7f89603005e19d47979357282900e623880391d1d295e01e815b2871295634e86c312165842529d51b2a4e1cda525cff90eca5042524c3531ef9291e144833d1ef928563aa941293ab27543844a0d8692401a505c02901aa53847974031816e1ba47478709006241c2504d3db1f4527c624c867b26720c244f888d7141a282c09489371ff202dc72e8a091f45284634883211b41283e80389171f45283601a8137260a037a505c035228e11c2504c4bb06b63ffc4fec799200d27ee02a92271cb927c601a8309267241b406f49ef86b6401a4f4c3471cb9053e0a780aa93c3127423849dd9f4602dca0b49899ea2094c2a5898893af1a9c16591fe841f389c0148fc702663d44758829b0d06083c06f49d58dd23e8a4d4c4191fcd268e154813327ce3e8c01484a30cea50549ac892d1efa212caf589a186a639724cec34f1cb9266606f906f2c3d0f1e05b80b5078d26464b68ff893130a147ff94311ef926160b18f0692ff41e4427497182ae3c1a4b6c1691e0d0f1e1e38e5c92d312d47f8495f864254d24aec3471ef9255e3e78fdc92871f2c035491786b6397247fca8d175601e457540d5816a049c06a42e3a10e140488282e105c63974002864d0dd609e49139006919b247c6e7488385860b143f146a5a4663fc202dc6a500b609e243fc1571d6121f61a08e5c90ef50bc6e74869a7c63df2431c28918352106aa08ba2901f0bdc1dc47e3ac063ffa3d2c7a515ee01ec57847a580ee2f4a3cbc291050a0a3c7ff886f1ea11e461298f508ccf0bfc71345e786923df22d7ca8501f62e622c1c2b91ef915761a496508aaf0d5c7f344d5a0ee505a146c7630ce65aca005c65b0cce1ca2003c021000e0bdc26a81bb011203e43fc8d6b1ace002c146819524ea54ec2ba861d1f6e32145098583008a27cca95817d02fe3d447ea949b09e642e47f8880500761e94804428d81f2022426a8e8f031243ec01087971905002e07c808909aa06ec00382f7051a065400592871c4e034c2ae8abb21ba1394951428d85ee3a3c0c485af0f2e0a3455d80d31c4e434c2ab45af804232141468c828b2f0574783458385ee389c2ae94c307423ac22aec2f7200a2044185855c8afb10745a442459daa37a41828ea0842b386479e82ff1f2103e610a84d501121e5c00380f9255a0e844348239048a116207cc1bb05ee03e455d80d31c4e155c2cb90d28aaf2aec0dd8c9100f2373c1edc03d24e203ba07cc2f721ba09047a8828d00164a1c713830b05fe03e48028fa31b76155c37a9262851b0bdc1208f5121ba4e3407c95571c4d03e618580f8842b022426a81bb000e008464282151f6e06546368c82842b06ec17b802115660a340698e8f1c4e0624641861704290a3617b819504823d4486e85230b8e002c01092871c4e034c1858acd159640d48d993b7200a184c7338ac315922b1427296030e5e121c2f342458042108c642408989aa001c01082450816322c64287ed0c3218a40dd8021051a065464181891a4249742d78be70402203c3038ab309ba0222146c0210fc643ec48b8be6848b001c17b8411051a070430884d50312091465785bf195a15f43cd87e1037606541ed968d10d10f6e55d8bbd1cf232ac22692d31d0e0f6c611424585ee10440e081890c2216fc0dd81950f22069473c8245089e160c74281f5041621e443e905b231e49440e1812d10ee2b023c8c23d1cf10a3600382f70822135443f8caf1426283c4208bef083e0a349b091a526e2168cb3892cf1576034c6f9861b26f50a3617b8201082218bc65687e10376113422782391576034c30d828d0302002c43192871c021e4470b428d8b96283c509856d05ee51c48b792330d261ea4438811d0fb6295c1468c2290ff0bdc2089125255a08f422181a50b0621fc43b80d3083616bc71681812aad21fe0fa92ad196a2b041b4887920b64c0476f8ca090ef483c55f4865aa16111a431c87726321f523c8c613060e0c1443f88008bb70a3c792459780164a1a26ac5970bb61e445928bb109a9165e2ed8791164a51b420585db10d113563c885db0b2e001c466886311fe07d41f2840b1426283c55d80d309aa220a431c8cd0f22176c2cb800710c6)) (q (ReplayFast.packedGroup 6 0x3f1c4f88968807340147ff84e700722a5c3398fc70ec62a9c7be82910d3a268c7d1831715560b1c60d4aab862e0d642cc4aa780c20ac4a1d40399fe240147ff8fc7200e00e47be8a9705221a6c33987630f32429449a403982b601048028fc700c20ac405580a7093200e454bc2f7148646aa01cc67307ba1e6415389351fba41ac0ed803894a711d4525cc71017519e6b1086792011053e02e814e941f41ac8494a0b89762b522a5c1370066460c2a549dd9cba0d6c7d189a38dd22ac4b084475a00a3f1c23a8ff90eca3d44183867d13463df414289dd200e27ec72e835b1f461ba43848931126a1404449942d0006285a4fdc765026241f41c5908d27c1277614283070cfa587c4988935210e224ca048001142d268e8028fc708ea3fe43b28f51060e19f44d1836106aa39747d189a98dd2418c6ec49a3a00a3f1c23a8ff90eca3d44183878911be0d4c1998b8291bf401c7fc84a19cba55642828bb488eb40147e38f5108ea389c2508f7d10323ffc3b1829d27d61b9c374900706aa3e8a250c0331f8e0c1c33e8285142e223c44a88970a02215441f8b8109412066a1880ba894342bcb108a0e88eb40147e38f51060e19f405d84e71fe200ec1e68fff0ec60a7450b8897107e242c79543cd9ea200ec8028fc7060e19f435c81fb1efa0a1450b8a3108ea223c44b85bd210e20fcb109007079a12847d143cd8a4601c46b28d6906b63974a06805b0d4612ac46f8901079a08961ac8fe683f7018415f8a5681773f1c6e780bb044a07ec17b88191ff204e44ab8e2713f2268c7ff82a9094a26a472e835325ca3df24d4c029016a57aca7080d69347373c7e380bb044a07ec17b88191ff2255c713802913f204e47158f7d00aa0a3c4d190070ee20fbc1ad8e5d02da02d406b8853109e212442c8e910206149c292925d15a5268e147805512ae389c01481390ebe546c44d889f210e214442588af01ae3a441c780b5093e39747f8835720d20b249ea4957827213cc6c58ff10506127c4ab8fff0ece4fea4abc02f050652dc1598fdd1efa0154041884711a211c433f9009078241ec7ea481985ee1a4412c84e509da3fc471389f9005e04cc37a8819200e1dcc1ad8e5d00a602d406b8853109e41ac42c8ebb1ffe1a9c081850306b220aa40cc6f509da389c09984e51fe200bc27489a31ffe1dec8b48e2b1efa0154147951b113e212c03f87ed10264c6474781bd12ad07ee11280bb1b9e3f1c0fd8ff9027226a4713802901be214c4278837109214044ee88191ffe0aa42528e91141627ea40cc0bb044a3f1c6e781fb1352389c0148ff90272037c4298837109e14044ee88191f464f6c3268a4b1efa0154147827894971dc435386ef0d2209641b082b30fba292681e8a0986be20aa40cc22501763f1c6e781fb1352389c0148ff90272037c4298837109e14044ee877110b20c641ad8c7b1cba05b41aa87f900a602d47be8819051e2aac5058525020527767138dcf1f8e401ca8d8f7d13ba401c7e38dcf1ff204e418c83531cba05b4aac8505154d26a66e781fb1ff204e4279832d1b163fc424f89a909862dfa4d4c02f05060acc7be80551073020c4228847210e2344238864904f107ee27284ed1fe2389c017813301be214c4278855106e41ac4248501116a3aec7ff88391efa0154147951b200e07ec7d193db0c9a09e241cc4ed1c4e13947f886ad05663d8c24c84710c964f6c9d38fa2844b02ec6e78fc7200a08947138309005204cc06f8857107e213c42988371092215445a8501170220e47d148f1a81a245a41cc3090dee401c0fdc859026600a41ad8e5d00a602d41aa8f7d051e44d403f8387020206940fd83d910711bdeb10951b0f3219ec33c8f7d1ffe3fc480482b3009e473a112d0050176373c7e3822505ee46ac5048ff90dee0d541ac8f7d11e23ffc48f93f90e7123c67f389a91ef91bde6e78a091ff204e43b290070dce1bdc834828314923ffc33984a5142a249c496908711e2546c29d8a9694930a0c09c94b705663df4a8d8a53210e14144578e5d071e0d5c9ea4a099b9e139c7f886f7200e0d541ac8f7d1fce23547ff89a9a96e23a61e18fdc8def3fc433d8dcf2d763ffc1548509ac063aecaa58a14844b40147e382251ff21d942848b830f1a5aec05d45099f8e373c1128ff9027240143b280bb01d60c5c5468fa30f121e342848e5d00a6376405c8bdf11521404147885f115e1d147be8101071a2a441af89a88a1302ec6e78fc706c23df41478a7f05920d8c2844225a00a02ec6e78fc709ce3fc433d82252d763ffc3b182a92c06410475d45999f8e4f5422a8c4a844b139c7f8867b0176373c7e383171f461ba41128fff0ec6425c75d4225817603ac7e38dcf041e401c2738ff109d6089454145099f8e4f5422a8a84844b1a9c3bb80bb0d16373c017867b04b23f1c6b38d6b025a3c1c72e83610a2a3df402a828f0a12126481a847111b2213404281bb0492089410f86f7105514267e380bb1b9e04b472e83611efa1a9c3bb868b0dc60b247ee812d1cba0f0c1b18fe6894358b4447420f89ce3fc433d9621126224d4843850120d6546c75d8f7d1ffe0acca2883171f4637647108e5c8177373c7e38f51005a0a6c05d84a11c4e3ac410781331fe2037c2728853109e21547fc8893106e140445a93ed0c92192c28490071412) (q (ReplayFast.packedGroup 6 0x389c05b802901b905d680387991262140484380bb1ea205d47d190c71cba0d1c7be828b2c1d076e01990b282eb1e6449a88931ea21c646e78931210e02ec0d78f7d05165914a078e271cba0c4437f405da00a017443780bb1b1a389c01481db058a0c3c8d4405da00a401c05d8f51057e373c02e8e27006605d40edd6551f4505de85880dc82eb3d4405d9007200a0afc6e7805d1c4e00cc168833d1efa0d0472e80b5121a03747fc885302ce12ec44980af2c8a59440ed89191d1d01761688f510cfa1b9c6b38d6b02b205dc7d181dd1efa1a8402e8e5d218e428c4559651107e36a4b0f8ff90976295c0ba80ae80bb19f402e89b714ae126425c8ff91fe2587c01d88d308e107761a381fb1cba3fe486390612c3d05de1688f510cfa1b9c1888c1b06820cf472e8f7d2ca21a840ee8ff90eae587c2828177126107760ac82d1097607741f280ae857f3d4433e900701760d5c7d182bf071700b433e83471cba431c453889304cd0d5e33e81af057f3df41448eca835f0cf405dcfc7017606bc2508ff906ae0afc020869108ea3ffc3b3838b05ee09c414182b1058e3df40008ff109e6389c4fc813706b639748af9087115e0e3c1ac93d480031a743b38675093a00021c5cfc709423fe423a8fff0ece0afc1ab81af0176152c71381370b323e8c05b80db10aa22d41c5828305223df4030943a8b331a44020831906b609c472e82b110d1152e7e3876709e6362c7f88283056219d424e8f7d0d3a000636189271252421c4688279000211c223aca4b057f0d5c2508ff9035e3f1c7a882bf1ffe1d9c23a8eb129a60d541ad84f31efa39747f8849d07d511d67a88fc7057e3ffc14e84a11ff2152c0d742bf9ea206bc1ab86ef0942359c6b586850d4e1dc415f82f71d62534c1f7835b09c613d412e83f50fda20ac409851b08ca43d215fcfc7017606bc1ab82bf1efa0a142508ff908ea3e8c2cc8e27006604dc06f8853109e224c2808da70c964cf22cccfc7057e3df414287711ff213cc01e8ff104a628c444788910932599c45887dd1cba0b4c0a1929d0bb2469c1b1845527aa57441c342bf8ee21a9c34286ef04b60afc3ee8361149111d61ab84a11ff206bc05d8fc708ea389c019813701be214c449883706b639741aa8f7d050a26e223ac25d0ee21a9c34286ef1ace35ac27184f506360fd41ad882b0b3240f416987dc86af12847fc81af01760d5c17b8475008252c223ac2f7200e3f1c6b38d6b1ea23ac4a6984f31fe200ec34184751ffe0a7424e84712a96505223ac4f509c60fd4a1886ff06d90d5e2508ff91f8e401c3af81af01760d5c40c8fff13123e8c375847509e6362c7f882830562127433a8a551ef92626250900706ae20643c581af1ff23f1c3af8319170520662508ff9035e02ec7e39625289a3e8c19684758dd6389c9ed8137016e11d4454435789423fe40d78fc71ea20d5c7ff829d0a97152c71384f30aaf39dc7f843579ea212847fc8fc7200e1d7c1ab8e5d02622064b148f7c86af12847fc8fc7200e1d7c0d780bb10323df414285571c4e13cc1ab8ff11f4628c424c8a5c8aaf00cc09b8d6f01bd0d5e18d8c1b06ae0b4c2cc44a1835e02ec7e384e509da3fc4713803509420104348855705ee27e4a2682711ffe0ac47be8989200e0d6c72e80b5025226648af4989817612840d786910082155c17b827105623df414184ed1c4e13947f880351f8e262472e80b5025226a6a078999a9ce035a4c4c0bb094206bc34880410aae0bdc13882c71fba0ac47be84ed1f8e27e41ab88df87863f9a2abc1af09da389c2728ff1006a3f1c2ab8fa3016e25fc06e4557817612842ab900714163ffc0d78691008213b471384e51fe200d47e3831906b609c472e82b1215e44b47be4557835e128434880bb008213b471384e51fe200d427484db1ace35ac26a8fa3063209c416383f50b31135605b84d501b912860d784ed1c4e13947f880bb1f8e3ac456d84a1200e06bc2768eb11c4e13947f880351f8e42bc06e8e5d016e22da250c1af09da3ac47a88e2709ca3fc401a80bb1f8e26244478895210e215485780dd1cba001405b8fa306a63df41429408835f3f1c8028a531ffe1d8c33985571ff206bc7138309026e237c80384a11efa0a4434e93e313b9052e0a58f0691bf19cc3cc8999126e000c23ac85501b506be2ab8ff9200a294c7ff86731f8e1d8c23a80bb035e12847be82910d3a237c17b91ab06b639741ac813122be2284843890b115e1b0c1c7849d27aa3fc4163906891bf27ec4ee48b786b63e8a250d0051f8e0d8472e83551f4646ac4d441af94a6155c3c68ff91f8e40147ff87630176401c37381af05ee46ac2508f7d052209ec39bc6ff1cb912868038ff906a612820d7d005200e1b9c2ab94c114a61e347fc8fc71ffe1d8c05d84750082096446f8799017a050c02e8931107e009448488b7035e3df4148873707ba14a41c541af80ba01046b38d6b056202aca5d85d7035e53322abd00514a63ffc3398fc70ec611d405d80391c4e0c242ab9007154e3df4148869d13463e8c1ad8e5d0e6b04a49f14557a00a02ec23a8a530072389c4f88fc706123ffc3b186e70d361e644988937107e421c280890910aa22dc54b8f7d0522457cb078735071239747d184170aad2a5e02080610562053c0558e5d024a02d406d49f18176) (ReplayFast.packedGroup 6 0x213c7ff88492cce1a143538e911cba12640d796651fb90b9602a802d09e63fc4341849f08e223644268083025e26720bbcf51006213942768ff11c4e1a0c4698fa305fe076c9a193ec8063017405d900502ee3ffc339826d1c4e0b9449b8283125a373c4348ff909f61d8434b906918c2531417b80311f4521a602e80bb125a373c1728041126e0a0c80281771ffe09b47138167069e0d0c72e8fa3016a0c0ca1688a910aa21a401a896914e524de05d805d200a05dc7ff826d1c4e0d247be869d06923df41a78e5d06863e8c3748303214524b60bb8fff01aa3df405d805d200a09b47138029125a397405a812701ae214c41b891e925b02ec1a7805c85cb05dc7ff805d01763d44172828b0bcd0b9605d805d200a05dc7ff826d05ca389a136c92d1ea2011c18f826d125a3d441a18fa30dd224dc6e783491efa1a7418f83491efa0d0c7d18e431cba02e4363905e926f24b47a8831f06923df449b87391ff124de273893191aa3fc239cc7391252234475d86a4925b0d247be828b06923df434e83431f460c0437490a3133924663398719112a225c46b883f1d761c247f8876110df139c7fc4177a00a017405d87790d4e03547be82671c4e2464965886f017601741a18fa3060602dc0148176923302ec02e80d51efa099c71390051ea20c2c46996571f45234e05d834300b921be6e78a0b097213ea434c0b7060603722ccc49920d6212499c8e911fe212cc7fc42e58616591444a885503b6493a133c6a70ef240146c68f5106863e8c374830110d20a0c1448dcf069e397417288a704ce16647f842678076099a434cd8d1ea20d0c7d183010d4e1de41a78e5d2cce223c4e282531b9e3fc41688599897242b20d7c34b11bd035602e83490175017605d900700ba03545088dcf035e3ffc2cc8f7d052e1aa471383c700522354a0e8ff1113613944288ff9026a035a354c69b1b9e13b42798ff91fe2580c3ad8675207e3aea2ccc1af1ffe02ec02e80d51422373c19082ad1b1641a47138ff12c060f1c33a93f1024e27a20d7c0bb00ba0354095c3212c99035602e900701763d4406a812b1ffe06bc7be85991cba0d047d182ff1c4e13b427984051ff23fc446b875b093a24b47b345999ea204ac7ff81af1efa0a2c33b805d200e503c44d88d1080a389c0199420880b19dc27684f31ff23fc401d89e0835f401c0958fff1ea219dc06a805d017606bc7d182ff1c4e13b42798ff91fe200ec24e8471119e2424578412b81aa3d44202805d200e02ec3be86850b323df40958fa305fe389c27684f31ff23fc41e48dcf09620b4491f85832ca2390c72e850516e50f26341803b0512015424f95d7281104ae05d805d1ea2101406a85991efa1df480386f5068245a472e80590792389c1e380330256035c429884f106e2164a0781032ca20a2428185051b9e3fe40b384bb277e1f4422889e68257359c6b581270256373c7fc8f0705a212ec7b193bf242e07840e886a908a240821e4c61f00ba3df46b38d6b09c60fd43f68fe721720fe41e445998d0a1df480383471e26397424c833d1f460bfc05c8e2709da13cc7fc8ff10a0a00ec3418471119e21640ee8557a862373a0eec053025e040a06acf5100ba03547ff86770b323e8c0ee8f7d0516155c71381db26864fa22abc4ed09e6155c7fc41dd80ba20646e790070dd6101405d81dd09da0d1c01e815914d203ba40cc719112a215446b81db1d76152a2cccf5101aa3ffc33b805d200e02ec1a08e5d035e3df4145940f1136224412993e90a973fc4250c4f31c4d03567a8840500ba401c05d877d01aa3e8c37584a10506152c7be96510512373c2c181dd9c4e0f1c0ee458382b20ee4721844506dd152e02e868501761df480383471e26397424c90c7114e22a4835885503b6389c2798ff100761a0c23844a19f46401c60d82d10572373c7be92f5283a389c44d84f31122094c7f840d5817601747a890070682397406a833d1efa0164b0d8e27078e00cc06e8853109e21641338ff109ca3fe4282812b0205099e449868304cd03567a8840501760d0472e90071b9e00b42508e2701aa214c41b8a471836503c2c144a1817601741a08e5d00a613b427981af1ff23fc47be812f093e4ada202c05d200e02ec17b83270626389c7d183c70dd60776ad381da80bb02ec802805d05ee07742028fa306024e947a84475a00a401c7ff942f1efa11d402c8e431cb9101617b93a5080911d63aa96b2880b40147a8830b2c36389a1abc67d0dce0d5c7f884a109ce1d5c7fc4357807650820eec05d05ee401c80280bb1b9e07741ab8fa30606389c0238d8d1ffe19cc3aa840502ea09b6141826c880b36347ff906909ce0ab47fc8f7d094a10121abcdcf200a1b9c05d833d1efa11d47ff86730eaa0a5c0ba84a11c4e00a41ab8e5d024e02d44d44475ac9a02ea0eecdcf1ea2077423a8f7c8a1305d4250c4e70682296c7fc4475a00e0a24802805d06023e8c016867d06ae508472e4357868202ea0eed00500ba3d4418081af1f4505d66e785091fe101768039005017601747ff8799126224d4280906b02ea07746e782bf1f46431ca0b8e5d016e389c18f86fe857f0b0c630830f0d2a1a5c8048ff12126549474741dd82ea401c3cc893710aa24d48358931210e3aec7f881dd123e3df20eec0bb055a0cf48348fa3063e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcdc4fd891682a33fe47e39005029b26dc4fd8e5c80c71e5c0538753097a401c3bb8ff902720e44459889320d627142a78f5121063fc202fc05f00c504fe7e38291200a00c40108f51060e306c199835b1cba032e83f915e815740147e380a718361d4c01880210f12401c25d96331cba053c4db80410675029e17b8309060e389ca288f50806f41fc48f4033806e3df471380a702a202ac1d0900500663d44018802118660e5c6258d8f0e0a30d2019c03100420c2c0199645183622541d6884b186630c40658dcf029a059c72e87491ff1032e0928055010614c44c840ab82a2029c01b8e271efa4014018837104e60a5417b830f01963e8c37483951b9e00c40108c3318622a74517853712363fe443580ab027e4aa47ff41518062008401b8e27200a05441d883b718960c2c0fc8f5082a31d4c0538031004200dc7138f7d200a0d5c7a88151092a3ffc34e86730d8224a446e88d1057e165c54e42bf8ce600c406982bf13a90d5e3a9803100420c2c4dc8c1b1ffe0ebc3c086db18622a747fc85331855032e1ca80ca852b306c83480d3153e1c140ba91e71541032e018802107722a7417b830f0196049c7d18e5d07ee0d3c803428b80aa234a139cf7d014e00dc71390051ea20c2c60d83392c8a223c843834104e6016472e42738686502480341518ea6389c7be90050062373c01481511ffe19cc13983af183641a4069960326b109ce0188021153a034c1cc8c1a82a3389c3c08151009e13ea0a8c03100421e043458ff904e204d41d78a9c814f00dc7138f7d200a09cc0a88dcf06ae26148028e2702a2373c0208295170a40244f8828b07ca029c7474295a00a389c0a88dcf1fba0a546388ffe86af40147be80371c4e09cc0a88dcf2ca226141ab415185120a5c14980291ea23ffc7ee868b0f9e53148048e8f1e0e0a2c092816902a23fe472e80b5121a401c1a18fa306064322145cf0708a20ee417b830f21063e8c4978ff084e700dc7138f7d200a0a2c1398dcf130a0a2c7be84951ffe0a547ee89f10b2f0ebcaea4273852e3ffc3c0827309f5160e2f08fdc814f49d4053449587325132145cf7d1ea25944144828b1b9e3ffc3c087791ff2401c4868e5d029a0d5e783845115b102ae0208a0b09761594055814f09290c466d0944d0d2a1f520bac5f1253d00de0ba80370b060e848028343200e3df40608311096e2c5401e83411ea2373c72e828906ad160e18884458b2e0ee201bc175006e051c0b08159200a3df47d18e5d1ff2373c22283ad0b063d446c690691ffe19cc14b87612c0635e22c1c30110c511167d18031004240142c18f51063e11122c1c3012a0d11d6619802116ed099e6698021178500de0ba90051f4600dc1ca8fa31efa40142228f5104ce0c047218c1b0512373a222cf7d200a363402390691ffe09c47f8867311aa09b432b8dcf08ea160c14a8fdc84cf3e8c7be90051ea20c0460d9651051611147ff826706dd00de7be803101920dc41dc82f7063e3d4401b96510512373c4f8cad91e0d00de0108c3318622a74306853727764744b338037111e285a3c1d2c9069a438a0bac7831efa0e941a19007200a03041888b1501de3d44024803d0cfa3fc46e7828902ea3ffc3c083c91ff11e0e4f88f7d074a0c7c8348ff11b1a3ffc8028b1504da23543c18dcf0aa6589a4f8c9f1075e40147d18f510602306c2f0965093e30e6401890051f463d44010830118952546345895093d33c5c6aa42738d2e013c13983ab04e9279e947927693c327847f584a51b89278624e849f1b9126764ce8ffa93bb36946e583011b6d26264c48ff4927b212449e49b98d3a19dc360937527d126a672c8dd70616391a4cecf4b06023e6a4ccce470602392a4c4cf9906023d224b4c3e508b924b615882af1259250e0978e4c83c307840e885b690531d3c03a825d06b220a249bc7a921a9220e164845483b7076c4414231a48e08c2496d45d08a9076e09c81331c39037e0ed8dc70262362206dc04128ad000e06d800301bd019609180652121234e01480829107360409b8dd090d304b40998dd680cb0194091481982723bf22aecd631aae15dc68d44bda0fe546a258c6ad0fa2250a202c3071ff50b9633e90671389076e09c812d1ca905161a8845481ab051422e40bb8d423824a0e405d84ba4132018c0bb00ba00c406a8a110642373cb268fff03b60a5c2f341db8176017401880d5064259347ff8a111b9e076c71383c700520d247be805505ca13947fc8135094a035ca70808285cb02ec02e803101aa0c845088dcf2c9a3ffc1a489311ef9076e5088dcf09e636346c58ff11ffe0ab444186751d7659247be40d580ba02ec01887751ace35ac7a880d5050615740bb8dcf06923df41458fff0d0a12c43ee8499097a12e43e58ff10b6e234c01d868308e23e8c46c885705ca389c17f81da85cb00f40ac90cc82ef3d4414485e681ab3d44018805d017603546e7817711a63e8c1728e2700660bfc0ed88531126369c12986771fe23ffc16884b90fb90b961a48f7d1ea2138c1938159069e39741728fff0d3a1014af2905e85cb1bbc3ba86850d4e0b44a2083ef096251e428d875082ef00c402e80bb09ca13b47f88e2706863e8c17f81db2686094a06acf5100ba02ec018877501aa3df402a81771ff2234c7d182e51c4e0bfc0ed881910a6) (ReplayFast.packedGroup 6 0xe2202cc30904aa00c40108d651ad20a0c02c8129016a428445988af112620dc42488592c8a503402d81011ea2194435181f503560b2c1648dcf1fba00a473283c1106206fc0de817910d900de7e3803100423df48028283006e3ffc3b180ab1cba035409b827302860d6c09f8dce826f3ffc7be82831ea20b6416b8143007a0f845318499253903561418f7d1f8e3ffc3b180ab1cba0bdc18386ff1ea2373c46a86a4815700c40109403019604b409882f71b9e290c7fc40379f8e401414180370eb21d948038ff906b6397405580d505922aaa06acfc709ce3fc401880211ea2094c44888b1057d02ae7e38307083a220c7a840379f8e0a0c1128e5d006e3d4414a8dcf05a6318a01bc27305920352002c0d91f8e00c4010900500020a0c7d191ab0dd2001471380b7267a1e1c9f285011ea204cc4578dcf07120b2c131400581b246ac7d18fc71efa40140008283000a3ffc34e86730ec6268a002c0d9000a0ccc7be8fc72356018c0188021200a000414182cb0592373c22a83ad015639741b19006800b03648d58fc7006200847be900500020a0c0028fff0ec600dc06587371b9d001606c91ab1f463f1c0318f7d200a000400287651ff2139c7f881371cba05241f182d4826f46ac7d18283075a599c6e7888f05961e42002c6e9006200841418389116622bc45888370a022374173800527c209e206cc06307360002031c03100423df480280010506018c7ff869d0ce603647e3876304da389c18487351896397419d833704f60b1c7ee90f9026e3fe478391b911bd09ee39a8e5d006200846e784bd13dd09b60318fff200a03647e38763006200847be8001050609b413d82e3062e09cc37f812528063972171d0051f8e1d8c339869d1f4646ac4d1427b84da018c7ff900501b23f1c3b1803100423df400082831ea20b5c18380cb1cba050c4f8426d80c63ffc80280d91f8e1d8c3398f7d00020a0c7868dce806f40147e38763006200848d5803681b340140318fff1efa1a74018802100020a0c1368e2701b20b0c7a8830b2c8a312c4478339210e09ec3aa88f1200d09ee18589b881b309b47138f7d00c63ffc0188021200a00046e780d905c60d5c13d8fa286af3ffc80287550686401a171cdcf006200841718fa3061e312c06987391ff20e7c4b6803285c700c4010827b8606537206cc26d1c4e018c7ff80310042401400082831ea20c2cb228c4b112e0ce441f80d91cba0d6c4fe426d80c600c40109005000209b40ac82c3007a12dc7a88fa306025372136cfff0ce63df4141827b063e011c7738e5d05c609b434e8d790d863e8c4938343210e503c80342e39b9e580c252886e84f73ffc7be8f5104f609b63aa826d200d09ee17183571f460d0c80386e710fa0a0c13d8eef07d63fe42818499073a15921abcdcf06021ba448c42e38ce600c401082830756312c180826d1f46401c373850880c700c4010900500020a0c0318fc706ae1d6480382e31c4e0c24625833b066e0b2c1ad8dcf1cba21a401483af870e22c44288f4085c740140318fc706ae1d947fc8759200e000437086d70da21b7414182e30596373c1d783ad1cba052439643af84e61bec2a188290ea10eb67e38031004240147d191ab0dd207e21abc00100621b740a842e389ce3fc47e380310042401400082831ea20c1c1298c4b11220ccc458835b1cba0afe1c3812d079a373a14ac3070062008405589ee844b00c40108283052a3d4416582c91b9e3f745ef812d1f460e3c45988372a36401c1e18224852b00c40108307071222cc458883711ba4f84a0641af8a622b1a06cd645112a2154185802d01b1018e0008f7d00c60b3c0d78fdc80c70b147a882d11b9e00b4802867d050639740318fa30686508480340638602018a148c2c718c50a3684a951a8517599c84d427381820c5c58a41518042321a0a7c9431f7905367cc93c11c39036605a812701b1052e18f8b14810f21644224063acce223c4e24033951a00845644001806640147be8fc700c6021c7ff87630522054413980410002306c0a68e27066e052c39a8e5d06b6053c803849907b9052e7e382911c4e40143b18ff9026e4f8c54f814b1cb905367e38fff0522306c802876302a209cc3398039062e3fe47d1814d0dd2126452a400180663df40438fff02a23f1c148900504e60bdc18490691c4e3fc401c80011ff109ce7e38291200a1d8c01880211ea20c1c60d833b14c60e2424c88b3136e20dc8af8e5c82a33f1c6e7829100aa0a34802408780663df40438dcf18e2021c6e790051f8e029c3cb8c1b1ea20cec0a88ff909ce0f347f84151814e053424c84b914623fc2043c06300623f1c3cb9005014e00840a880871ff202ac8038951093212cc7f882731c4e04cc14593dd267109ce0438ff90042029c3cb80ab200e25442598ff1005e19ec24c8c1b062e3e8c23882e3119d07e609693f6810f01543cb80a700421d9409c8c43097a0e4480388b312a221242cc84990106021c0158f21233905468028fc7014e00c43cb8c1b00423d4419989c5111e224484388b12a36401c1ad94191cb904fe80380ab8eb212f2031cfc7200a1d4c0318fff0f1a1e1434e86730522405c3608e5d124e421c28088cd027e0d6c01c8fa31702389a031cfc7200a00c401086db014e1e5c60d80631b9e02ac3bb8ff902a2)) (q (ReplayFast.packedGroup 6 0x3fc442584f31d22389a15bc13905190ac67e3800105ee0d6ca69895713f10aae37785150d4e0a9e8838750853b0e6c1bf429589ca24c2146c75f05190a4624c84b31e5e00bc7f8428b806200847d189f9051509ee1ae845883c727840f1420f8b424a9a053d43500321ab434286e30baa096c3778f372816029a02cc6ef0d0a083c31586b104b61f7402c873b04f501662a4926f0baa05142f7805884f71f7479b87cb0fa24852136ce4b05fe391a0eac1d51b01098e358825b0e9e2822112c74f06c620aa107c0eb07dd07ee9ef8eba83f31bbc12c8691105507b62ea929c83cb43d46fb41e39fe6371c2518fe883b74e1430341d59b6e0bfc6d241d39f360bfc7a541bf8cee00b449c414f836a58220a2c46508ce1f920a1c6dd274d04fe69d8d47060a342a09bcddb1c3615dc712412983b636e470781351f7904062d481ec81b7350c9858d0a81ab1e9c73540cb8d1a4c1a031cf4b1c3e0bfc7cd4059a1ea58e201cd0f524d50006000805906aa018c000803900b20cf4157814500c6000401c82b31ffe401c80286e700b20cf43c286731f8e1d8c4d08031004228dc51d8a3d05663ffc803869b0562373c141833d1f8e096c0968a59071e1a5c13e88b312421e3c8944039800201641aa800100b22684802800100b2018c19e8fc7200e1d6401880210072035417b83171c4e04a41c688b111ba032c7f8804f239e19e206ac33d1f8e00c4010835320d239747f880cb1c4e09cca2881371ffe296420e9280819719ec3ac830902525884846838c80730d5401c83171c4e0bdc0188021200a0cf47e390070eb2032c1a982ef1cba04a41c688b111ba03543cc8ffe81ab00c40108a3d1ad6359c12d86ad0d161b8c2ea80a7a31a01aa01cc0310042401419e8fc7200e1d640658c3306a6312c49d8e5d014e0c247ff8e270552373caae8039198e14147fc40cba00a0cf47e390070eb200c4010878506a6029c72e8c4b062e389c094838d116622c441b88dd28621bdc6e740639ea2401403180590002032c0188fc7060e19f41aa90070eb200840a140cb9ea2032c7e3406380b20cf4000405b8616389a02cc031004240140008fa30dd201643a9805b00c63f1c8d587650ec61d647fc8fff200e282c159895106c2373c24c84b31cba014c7f880b91bb207e4096867b005e229c45482a520d6212442f933908e602046f8810080c7016c02c8fa3200a00040318a0c81570aac2c140638ea61ba43aa87571ffe3fe435683471b1a4b2c72e8e27093212cc05c83031fe20b9c451933880b701647d18031004240140008f510602016c7e383330ec61d646258fff200e037c60d829b0aad016e000805b200a0ae47ff80590eaa283202dcfa3200a3d44180805b01560004506805b1f4640147a880630001016e01880211f4640147a8830118960ce40008a0d1f4640147a8830100b200043aa87571ffe3fe40fd838b1b9d0166000805b00b20a0c06a82ad05620abc6e78455075a0d7472e40d580b20a0c02d90051f461ba4018802100023d44180867d01aa3f1c09f80db200d037e15e80de827f0e2445988af1126140453040db81b60aec06fc35f08a9036e1418dcf075a2a6206cc8b3112615aa06ac283056e0b946e740599f4600c401090050002035406c8fc72356037c19b80db06c239746ec813f0a023ffc4578389071a0a9c15481251fba373c02c8f0681b7036400090051f4603547e391ab01be0cdc0188021200e04fc7ff867301b6050e1c488b111ba588206dcfc71ad6359c00082a705523f746e780db00c207540f240db800225c406d413f800240147d180d501b23f1c8d592f101bf41a460d8ff101be04dea28944f1ffe195c154887681b340147d1805b01aa036405585e1072a3f748348ff1026e3ffc15583111b9d04de6c680df9282389a06cd0051f460bdc18193ad1c4d03568028fa300023d4418080d51f8e0ccc60d80cb85360a7406540d59f463d4402d8001141a401418080010156018e2f0806281570e5460d40639fba0c0414f8345068e0e846e784571cba01842e490c71d1e50cc453405b8002018c141805b055a0acc15891ab1b9e0eb472e8361200a3ffc3398fc7050600c401090070d36436c1c440639f4600c401090050002016c0318fc72356312c19b80ab06c239746ec8501115e0e3409681311b9e3fe450580388157018c01880212356312c19b80eb00620084000805b00c646ac625833701563f7406a8fc71ad6359c5648f0704a22b640e981e31b9e1acc096950d1cb903566b58d6709621e12055c03100423f1c00080ab18660a9c15280cb8aae3ffa055d0071f8e401400087850f1207ec1078dce80c7016c8028fa30dd200041a38e5d00c602ac71383031282506c7f888ab009e20fc8e78acf201102ae18f844480c73e8c0188021200a0e641d28c4b0606389ca2780050cae0a0202dd0051f4600c401080011ea20c046258333069200c40108fa3200a3d441808c4b0666401c80283010cfa40143748001068e397483190c680b3077c90c4037805e00a470d401381be053c6dc40058012004c077400180020a0c01890051efa008403180d91f8e001401b8e27061201647ff87630196397402d829104f501668028fc71c4e0a0c02c8e5d00b60b24631405ba00a3f1c7138309006200847a8964506b6224480388b10eb2) (q (ReplayFast.packedGroup 6 0x373c01880210072401c05382b301b23fe43af85052ab2331a06cc00109da3d440168fc7025a00c40108e271d620eba053cfc71cba401c0008dcf025a014c01880211ad6359c7be828d0d423fe413c82f7014e1bd48b4861f09b60fd41b640399b9e397414180391efa0acc1aa80b99ea23f1c096803100423e8ca6993f7070e192c06c40398d4e000437786851f8e373c72e812d00a60a0c01c81450156097405c867101aa0fba055c0011f8e00c40108fa3051602ac89c94d2815709e432693f680733f1c35380010dde1a146e7812d00a60a0c0438031004202ac12e80b907de187c27684e5007201d44398982817300c4010800105ee0c6c18c8279070e389c7a886492aca22ca055cfc70506029e00084ed0515021e05383a3014e04ac1a38dcf00023974081812b014e0cf47d18087014e373c05c80ab1ffd02e60a180a70256373c6b58d6700021a1405c8f51053e0a4205cc39525fd021e6e7812b014e050c72e81fb200e021c7ff805301723fe42528743127a0b4a05cc143014e373c0958e5d03f6401c0438fff000213b4713802901bd021e02980010d0a3c4c24c833d1f4602e413d8ff90a0a0b4c04381dc84f702e424c800109da389caf588470dd61b120fdc0a7069204aa0a1c39b014d040e097812704f5037e6e78e5d00a600042728ff12c0607ea053c12b1b9e00c401080011f8e029c3a980df05560a6c1548f511ffe362c3b8877b1c4e401c7fc8129020639741a98fa313f21baca1293da8207362c3a9802100a602d4282810310b222bc1c6814313f10aae06f80a71f8e04ac6e780010556397414e8361200e1d4c14c878b06a63f1c0008fa327ce0b92155c0df014e1d4c7e38dcf0062008409682ab200e0e3c45988af1092216416b8fff2b7a296216bc05300021dec7fc850505a6040c24f80b50a950aae09680530ea600c401080010ee61dc47fc8fff094a0b4c42588b5071d037e7e38dcf0002037c14ec133027209ee71384ed1ff1037e09580df014e1d4c6e7829d07223ffa06fc283014e3f1c0958dcf0002397409680df1ffe09ec803878b054f139452c427b9cba3f1c09682d701bf0a0c000877101be401a053cfc70256373c0188001014e3ffc154838b054e03c41b0827b200e1d7462182ab05c62a7a155c239047e2f5458381a10b864932153c38b1f8e373c0538fff055204ac0008e5d025a0a9c803875d14b22a7c35484e502d90a9e7e3812d00a60aa401880210d620d541af8fa301720a9c7e38031004200046c581f91c4e0aac281835087170004095838b06c2401c7e38dcf014e3ffc15482e31f8e0d84803875d07233f1c154803100420d4c1ae838f08aa22cc15788931ea2534c38c438b9f8e373c0538fff055200c40108e5d025a0e2c803869b0eba29641c788b3115e24ac48483911ff2129428294d728290e46272800087173f1c6e78e5d025a029c16b812a86af02d41a8d4fb21410d167e38031004200047d180b902062164457838709da27e216bcfc71ffe0aa4018802106aa24b4153d4d31ea2432c38c40a79f8e04ac6e78d6b1ace029c14182a5854a0a462588fdc814f04ac3568fc71b9e029c1488ff902720a9ca86829d853a04aa153cfc7200e3fe43af80010d0a1ab472e850501be30ec81c86e285231ab41488e5d2a1a0a7615e835d08a90a46053900700021a143568fc70062008409680df0dc60a4442588b505ae0e1a06fc2b3057a11541a88fc7006200847d194d3280d029e00080df014d04ae09583a302561d4c7be8dcf006200840008fc7051e0a747ff82a7200e546c84388af071e0b8e099838a854f3df46e7812b1f8e0a747ff869d051e1d4c02a8031004200043b98ff90272500c72e82e304f10a761478031004200043b8877b200e0adc7fc412b9efa373c000829d054e04ac7ff8297068a401c1ab8e5d06823e8c1c4838b8d52389a1c4c297078e4bd41fb8f5105ee41a44984357852e0154a078301113e3fe4425812f094a0b4a1a2c34f1b9e0a5c02a8e5d062e3fe409784a52d4e0b4a18bc00109da389c6e78127052e000497282ef89ca580a095c2a71efa0bbc09543118002362c1938ee71ea201241e48ff085df0d2c7f38f0708a223a2095c2a7053a3df46e78e5d05de401c1888ff90256141409780550002507444f884b10be0b4c081849f078e152a188c12b060300042768e27024e0f1c02a941d113e212c42f95eb020612642818f0702d21592177c001054e0a743ee903d0d4e1bbc3a8839528f20fba095c001051204ac7a842a7853a3df46e7803100423f1c14782a7200e1a8415b8ff91f8e0a3c02a803100420004177800105af13b4155c2d700010a9e7be829d054e373c7e3828f00aa00c4010800105563ffc34e82e306023fe409c8767094a0e449fe82d286030a3c02a803100420004177c27902660b962768e2684f3427413c42e386b6534c89c89f885573f1c14780550062008400082ab0fba3fe424c81390562406c169c0011d22020c713802d1b163d42153cdcf1f8e0a3c01880210002397409682d31ffe0a9c803951b056e421c7fc88af070e13b416bcf43274e3ac2169cfc71b9e04b41478031004200048af8a67113e421c7fc884b115e0e1c15fc4ed05ee373c7138eb12bd641a4b0142a780021bbc3ee86a7207a0a9a15dc4a500aa000448f88d5113e) (ReplayFast.packedGroup 6 0x23fc1bc85c5181900e601c8b9e84d72e5c3298ba484cb21045cf426386163cca12ad43d06d508962ee88da83f716fc0c48e73040d07e69b18264839b0e1420a843a837f00845c58ed9172906be38f82ed0049060e27b832f09f105de54a802114f905265fb802116bd050e5618021150d04ae05b90b0820b106c5fe41038ada219206fd3651d3503663a5842b2532568c2b187c50e4a1f9c392867104d653a205cc02121d20e1454140aba2f60084b208ae0814f00841bd8385150101660108381070a29fa01cd641179500de0899502806314bcafd4001810e373c01b803900620d047d180a71ffe0164803800107720d1c0a38f7d0712389a000c059200e00dc000803106823e8c6e783270642389c7a892f512b9029e01b800100620d047d18039010e373c1a38f7d00b2401c0538ff90622389c97a8f5106422b5ca2040a780b2401c01b8031068e3df400083411f4600e40438dcf09da055471383b925ea0c847a84059806e0d3c018c037010e373c01880211cba029c7fc80591ffe129405c90070a0a1d6c05540b986923df414b82ba80b3029c7fc8dcf1cba01640438031004202e4803850501b22b1c56290392ac103660538ff91cba02e480385051b9e00dc02c80532aba03647be833d039a3e8a06cc0310042021c01c8c2d006e373c000828905263d4436a8fdc8173373c01b8e5d00b200e404380310042000405c8321072e05dc54e40b98d4e1f7437783ef2a8a1e0c3a840a79b9e00dc72e80590072021c01880210002029c05c83b912be2a72053cdcf006e00042768e270052397402c8039010e029c80380b907720bdc1898fa3218e41dc7a040b992da00da053c039006e021c6e780310042000405383b9153a0c840bb40a78aaa1f7201cc0871b9e00c40108001007202e40538ff92ba204d425084c2814f00dc00080a7007102e66e780370072016472e8125010e00c40108001059e02e47fc95d1026a3c1c7138251049a088c19380bd250e412a05cc001014f021c018802109da389c06994dc80b3040c0004039806e00e41a38039006e021c01880211efa01647fc80b9200e029c7a882c51ffe1d6c56b8ac8814f373c141803700720d047be80b9200e507444f884b00b23fe402a8fa3010e00c4010802d014e020c0d78ac8817300e41a78036814f00c401083a9028e199c62540599b9e015401b800100720d047d180870062008427681551c4e2b2402c8fff05de4c2202cc0310042021c563860d000213b4713828306e2373c38086b9058a522c7a88ac305fe12cca228ff0807300dc0438dcf0062008472e80391efa0ae47ff8059200e029c7fc875b094a1414055ccbd2072331a053c03700723df415c8fff055a3d446e7802d0506037a02cc0370bce00e614180391ffe373c02c82bb1ff1016618b8e5c8073373c72e8053050600dc04382c51ea200b402c8ff90072401c282940f113e212c42f807f020a06ec7838211049500e672e8037249e01647fc8dcf006e0b147a8802d0002014c1418087006200e471384f31fe2127c41c4059806e0b147a880010506021c6e7803109da0c047139007249e00e601082ff29b900de6e780011f8e0a7401b8fc7010e373c0188021007201647be8361200e029c7ff82a90eba30ca053c039006e016414c8f7c80b3021c0188021006e373c7e3828f153a30c4619803900b23fe4295811718590166018802115a22a7201cc0371f8e021c6e780310042000472e8053007201647ff82a918661d7480386ef06aa1ac405c86911b16098c71389f90ea2140c1ab4059807200dc7e38dcf1ad6359c15280a71ff200e401b8fc7010e00c40108001186630c454e875f0a5605b480380591859029e01b80010d0a00e435686e31ace35ac7e38dcf054a00dc04380310042155454e40399b9e397402980371f8e021c018802100023df41478c3300723ffc8af87670d3a227c7fc827910960afa01ccdcf1f8e3df414780870062008401b8e5d13ca014c0008685014e1bbc35387dd01560d6481e882a806f3f1c6e78001053a00e406c835301b200dc7fc8fc702563ffc3b382831b9e00c40108143055e3d44a6981be828704ac01b8ff91f8e3ffc3b38087006200846e784a513ce32f2095c0390506036415983531ea23f1c04380310042534cb2f90cb0002094c2798ff081b300dc7fc803905063f1c0438dcf006200847be82b7200e0ac462588b700aa00c40108001070e09e445988af0c92193444985010ad64cf47a8832d1c4d00de01c8fc7010e00c4010803706c2401c06c8fff0eba2b4456440d9807200dc1a98037056600040438031004213b4b2f40379b9e00047be8037052a3ffa01bcdcf1efa015412a8001099200e41418fc7010e00c401080d9200e1a84a8d8279113e0bdc425812b0dea45a427684e509d21fb47138eb11fe200dc40980cf08be20ec03f931903063a3a095c2f729a627e4164814905a9036637786a70a2a0d6c3a88363044a07e44c081492cbd00e67e380871b9e00c401080011cba04b401c8fff01b23fe43b384a5159232f40b684f30985036601c8fff1f8e3974141800101b20a9c80340d981b2373c72e83550d6200043778fc7025a014c14180b90d220d1428182630ea1036601c8fff1f8e373c72e812d050600c401080011efa299c14a8ff8807339741418fc7010e)))) (q (q (ReplayFast.packedGroup 6 0x244436485c30c4206244b9857913ee0b4c0e1879b08d20f54a498071075e49048428c1e879f08042118107233a244488b890f2276033c5608abd0fc2208c551840905d64d34842902d02422ada1e6c7ff18b217ac17243c785e24d321dcc3e323d64b4a1d7c1c31d7e01c403b8c9324823092083c41f252e041a0a8c56d2599041e0a8841f081608043f684012b9a07040678a711656408c487891b10d62ab40839335164d041e29b810701aa4ee219ac5cb22e208246c887cf2b7900ae62b853701a60df44c3802b02810c6e08785cb0ada0804317861b1a6a3db48b8938124ea54ec0da83451a4908262e583571d320cd20a8c41f0402033c3068a7116562ca43f087bb02a20c6c59383af121e244448d913b222e21ac40e872b04110ebe4ca89932b8214b439f8b2086371f840678a71083e080451780ab121e2c3489d840905d642149a6883d164105463dd87e1019e29c420f860d0382408c4878911123644ec88b886b103a1cac0a88b2704130e8cb3e87890f0a148c36586db0dba2c7c581856313ea2c320a8c7bb0fc2033c811890f227620743958a71083e02ac8428b0d118a2c82084c79b0399033e8ae8109041223dc0a880cf0f760694010919d1226463c48886c9121e170c31086bb078e320c8f9857905a63074234934118fd0826084888482a30424067860d0c6200845028b1d1916280464485c3233a1f843dd9367121e24442098113074a52840fe913b222e06dc40e872b06d60bcc92388010e02156c946831a82231b6ca7541098212033e1d7968d11ee0544089919d1222445c487913b0c6200843dd94a1085206d41dc8c892c7a312c01081a513fe28045028a03233a244c8c785c3078e47cc0e18c1d00e20e7406781111901033e2e1919d1226463c0d281c312f247cc3dd891121e6243c89d88e50c1a1884295872f101a10f4842913d0bd6178c4808489041257ac1df8029019e5a6442243c7804206040c48954877300843f095532526312c395839729590ec630f8ed30b4a477a1d7d68d11090eb6397852b0a0d0eae2f9919487231144758407380420704039818909510e3e2f08fc68577034c15d42bd857a12c21c6c2fb09a9063e233818e8717005c7ff41d99a5e07621c4c14526f90e1e1f3946881230e8c04840a78042029a1b6c67314290d8e2ea860e86bf54bc00243578f7e24da087c66f021d0d563f487108397197c0e54351933606421a2c5a710e10c9e07d899e8637043c47a4317ab120f3a0c7c517031d076628b81d883e31fdc0f8415f82be3a52189c7c320410c4605a8c6686031f0c26b42ef86424312176c0551de90b9630994f085c7048403a92ce85af0484268912e840f1fdc981410781e2048416b402b80a61834103820d0056041a16bc98700622c4a16ac5bb0b862ba2169c567031215e4480849b03850a7620c829c857f26ec0108a3485771e4c10342b7821650bc6e042b19eb250ac70887c684c70c2413142af9c0a3834a2c42ab8a4a31aca8a922a854f256c9bb8962854b2fec0108b64853b23044ac905b2276177c2ee881e8537336c0108bcc8533067c576429795ca4684573429586e62dda135c5bb283d085e0f58cca841f182438290432045073630590fc837f0de44a740ab8c2602aa05cc0b31e3102463a2842525321d148fe8425265a02442f8820e815728bc48890f3222e3082053c3d915c100ce01081891639005e87380ab21ce0a5430b80170ba618fc29193b723663accb05903500662e5c5cc85af17460994243850f11da223420d821680670a5430b80170ba64edc8d98eb32c1602e4b1a81bf00662a2454880a711cd06fe0df8b908173005c2e991b30c2e3accb0581cd00662a4405c8a8e839b0a5430b80170ba618fc29193b7236609ac1c281cd176e43a45dc41cd84d64cfc0e6426b97962ed41358bc8852b185c00b926d1d66174cb05817723664edc5ae90e716ce0e145b08b6b082e3b6c8aa4017999a005a148cbb700423322145ccd900422f2213ccbfd00422da201cc0b72b4d005e30b90350ba24cdc31f93b70c8601d401c9387047a113c2058443002e09e41458a6d14ea29bc53c8a7b14ee1cbc3f083fe851717442918075002e0a2c146c63101f10a2e56e8aef15ce2b945758aed0e5e1f8407d954914d6103c4ad87b30bbe56143eb42798c2e1744321803908864e1c99b9035276e01d4227801704f20a2c31880068517174420593b7266e40d45488a8715122a341458a8e84f3185c2e886430072110c9c39337206a4edc03a844f002e102c31880f904f10a2e3f0811a84f707d407d930120ba261a13cc6170ba2190c01c8443270e4cdc81a93b700ea113c00b840b047a18fc291827917222e2c20481a504f61ae43ed87b3172a121c2e2872f16b603ec20d86272d3509ee03c85c507ae16145b58b6916b223843978947100509e65d68ba5175e2d7c135c7e101f644aa01cc6170ba2190c123915d00722c740108ae0807300e4055c631011100e65c380390ba24edc81a80ab2c6a029c5ca826b150502ae99b903504f258d45c140398c2e174432182470c6200e40448ae315da02ac57740398c62022430b85d10c86091c9db863f0a4640d401c827b17462e845cc8ca7172d09ee2e893b7172a02ac5478653176d00e699b8039179109ae604826a84f300cc5cf8bab1796) (ReplayFast.packedGroup 6 0x337c106408380562a4c017c1c1005e2274811891121e6441c5ed80578b764fbc522402f8382441c0179335113a16ec015860d010618dc57a89110312445c0158bf323e60ee45e7402f805e102c5d8802f081607040158af5034a27dc1ea8056805f441c0e0802b005e2fd41f2802b17e608fc015860d0fc22fc41d0894d17b2208c4ad896322764594842863317d622245f4402f8056020c57a8bf312e618342dd863712221b240c4857b0cfe1f84017408380562fd2017c79d005d015e1d09322805f16ec306863712221b242bc8913231e06240d281c3005e47cc22f890f2276159c01586210f760b4c40e89010d3e015c0418845109a118439789d9124904660ca82491cf100ce8a481c0805704640198021005602c4645402b8066008464382d70f82181416b842d0402008401986310636049460180f10a6e28bc48d886b130e312c1758f39121e239401587c122b21cac0d885d90c5e04f428784852b0616da09ec02119010466117813d0232066c16d802b040204943f681d925121034a2d4119805608bc09e81190c3a11f431187ed036213340c690d28233066c40d802b0066008408c8a390a6e328c0bd419b827a00ac117881b006600840d681190c3a11f4311819b031a43ea0cdc1ad169904f60158ca303d60c6c81182db123621ac092822f005600cc01082e52c7a59ec62580f101a604f40cd807106e2312c0d882dd29fe1b841c383e71e2248cc98c922e85cb00cc01580210a5a14dc663967b05bb571436d834f138d0b6e40d80330042280408c422f8056328c18d802100660494117817b2c7a312c3068639123621ac069802b2cf603c409e8375121e239421482db122243cc03a820105ba0b948e493d685cb1fb49c780210f6a30aa16ec31b004200cc092822f02f658f4625860d0c72246c43580d3005659ec078813d06ea08043f68429271e0b6c03a87b518590b6e18d8033024a0084117817b0c1a18e448d886b122243cc48788e5005658f4b3d8c4b01e2261c6638cbd25be4f5a0bdc60d0c72243c40d80330056008408c825b145a59ec21480f12a2e2034af1841102f628e20d6cef913010466019802119160c6c16b802b00661834010810f2cf6328c07881ad02320b6c664852d0a0e18e4395890f1222239487990d3006600ac6518021199215b4b3d80f10852080408785d9036218bc3068cbf27ae17a4a7882dc85b700ac087967b035a046465185d90066434c092860d004208bc31c8911222e0b6caaf42dd8c3634d462583451d4a0b720d6c033004232240f587e1005659ec0788ca30ea600cc0109023121e280c4ff8c810a5a578c39987310f7606b463f86db004231fc8118911222e27fc50185bb0fc21d4c30681cd2b0e1e7c3ce89210caa24d449386bf0ea61c242a982f708223fca0d6d0231222445c36490f3121e23942dd85670c1a4f5c8e985e9099e06b40d480d105ca20d441d8935120e1fec8db94d0863700cc01580211df22aca16dc79b22e10b5e019802105ae322c0158ca32cf603c40198021190e00845178537121e57ec64042d780660084015860d040259ec651822901e22b1456683ad1591063e2a9861b08ee16040c787a90e1d08beab18cb6845714b466342098c6614c435e8dac83db008c23192a30331068e3ca838e81bf183429981a31265033e77b8ee907823b0204ec37108960e3a039c009002a0d42019d46d005500c63e19222805700ac9948030805700ac31880cf04a20084018842d180626941b0803301e246fc2d9872b15662c748ce8913231e366c60e890f11ca2804502822f26d2454464096592d36027463f403380422c740d28195190600cc4fb89d31ce100c6214802b004218c4067825115662c748ce890f191600c46438913231e366c60e86dd04021eec0d28911222e44ec45c8a01140a183411585a30b6a21d464186bb19121f8406f839f103a1cac03985f126f64404083cd9f1dc604cc6f94073840208ac2da85a30c5e00840398c69189620946c340738f76104487082eb05ba1e6c20382770fb20eec1ea83d080635234078812100623202015c4270056102c08395cd092500ae0398201020e4674489918f019e18bc55f8d9b184e00ac1f18a1b143e4b4c3cd897304120702015d19d196a287450c891b10d62444879890f22760844658802b0402108c2048c6905d61f7c9a690852d2e40b2039c1ed0846041c8ce8913231e244488b90f30c1a0b5c0398d9b18520f8c969827d0f360f32039c423020e4674488911700e61834870879b063501ce8ce891121e607040ca81891cf201cc4bd827c85af033c5608107233a243c89d87e10f76207439580cf12fa043c1d182011222445c31783b9153647cc0c08189066a070213ec409294507b6083919d1226463c1e78d9b0402108c067862f05ae289c5118cb3185202ac1f1839b18b2102463482eb0a1a081c2f885fd0fea4d34960800d036a40b48fa8121237609f41b382db03da1aba16bc423020e4674487913b0fc21eec40e872b05ae4674487913b0fc21eec40e8913231e366c0d28911222e170c1eb81c107ba30941f191eb0f263afc1d7847729250f762e580750fc21eec40e872b0402108c0559085189e307c503840918d20bac1ca937f0fea4abc1b3916f04fa1ebc22943d7a33a243c89d87bb103a244c8c78d9b034a)) (q (ReplayFast.packedGroup 6 0x76c0e3839b03cd076e0c183b9002a19a4336865d0e52107420587ed1185060e1dc80150022007c077838f02be01d431584670cd215bc32e841d068a09f40f6872908161fb430f84590306076a13ec0150022197413a41ed8022007c077832f002e09244f641e784e20cbc2278ecc838f00541c780110cba09d46fa415f8646057c1f2827d002219b401183bd03da4b6c0f395cf2862033a0afc15f06460f9413e81c682bf0c8c00a838f04fa057c00886690cba1ca413a8ecd068a27b219bc7f308f10c8e5028021136109f603a8ca30646090c5288463220e0cdc95181c104fa0eec5094337864600541c7815f002219a432e827507721ca419b43bb805e16ec9c989a6866f0cbc22782b086470c8c126432f871e0ce41a293c68647057c0c142539bfe068619b838e830701d423184672d09057e008801f077203bc00a82f70bb201d4336802319460bac1de815f0c8229440c18329065e0c8c15f84631da23c3c7558f191dc600ec341891d075e229c4558021112641ac41f8983147a094c23896210341060e008801f01de19b403a8023077a328c783815f802a01d4231846708ca41440af818325664d521dcc0750a821d1ca6043af936625d41c289bc875b13b48d3433986724ebc1c743ab89a61bcc27b439f8ac255d21cac29d24050e3e1ca838f000e2df21cacb7d0042312c01795cd18ae441c0158bd9241e31621c7cb7d0042441c6254387940200844d643839a2234f21b3ceab2c1a0be4768420f8fc2083c5c84361a78e433c2454351a4663c9a1a2c3430682043219ac7052b39016e802805b1ea10c6e7558f19061637ca180c5c30b822b92172cd350a310b860038b8e85bb2d6c37e8ae0810703ac30d808285b7186c32742d78b864e42169c1f525624d1a15bc11707a50a163e18c5084fb270c0178a5e84ef00bc541422f97ea2cac4408b9484132e540158cae840b3dc46d9829f1e4907ae65a86fd17e507663b08fbe83871b44aca41ad967a1f6a0bdcd771ae215dc690414188362d6a09ecb9527262d6a00ac015038500c62ea803082471f0c2ea959082330a1c6d540f7a6d6116206fc02f000d019601580068067170c6cd91911669005620e801500661fb407b4033883a005420483ab2075006e08c80df2c0a176a00ac0150066107420482eb26fe5a2a00ac409083a0bac1fe937f072a00cc31483e320aa174411e801b00d63b7cac18123002a0192035d58306d60d94358943b00d6005600a96ae8233037c6d582851b65037e6de96051e75006e102801b078d00ce06f8033220e001a06fcb8f006700cc20f820128da441c1f1840907aa00ac175839518d24d2c1fe934d0fbe0eec006902d2b3603c409080c901be04645bc8aed151e2edc03b8d9b0a5a219a08cc1410c1629b4573852d0a0e1cac397856315d61b2c41740df95de2f345bd8a9122862ee2019d10708120bac019800716ca10741fe83bb178e2f141ea81188067102420e82eb07fa4dfc1ca83e3027a00cc1f285cb27061ea422c80df049104f688383e5027a2f345b486fd15d904f61f28409083a0bac1fe83bb072a441c1ea8b950fc204f456e81418b8606943dd8b35121e22e489d83d11192207209ec409083a0bac1fe83bb023306ac20d88bb236904262958537151103de20482eb18ee59d41fe40f3a706427c9c040df85d64dfc90680eb17c503462e18108810711dc2c083630aaa1ea421b405783022722017c02f266a00ca017c03328f200bc0e085bb0106015c1f2841d04fa07d4306863710f603ca02bc083005e04940158631023200cca3c80570381020e019840b0382107406a8083030237f44a591d9263d020e019840b01060f9420e845507360dc413e80d508ae429c015802f0fda07042dd860d139a2fc45ec88c3179e18dc29b80d305ea037c488891b17d21b24435814100e2412c930931121dd00ce01981c10b7600ac306932b01ee03445f940f780664cac0e085bb0c1a00bc31b891121e605ec09e81f506d203da09ec0330746107499581c10b76183401786371222445c0bd802b17ea17641f28bbb07724c9474c8bd9179e034c15b83752116385a07bc5bb07ca03ccae38bba81e74e4c62c4033a20e00cc0158bf3038216ec30680d1a72632d2019d107038216ec306813d00664e4c6594033838200bc0fa85370b76183431b891121e603441b4841d1226238448788b902f606ec01083e503b218ac0198a2118b22894204850d05d60e544a681ab07fa49341dd958301e203dc079903d06d60d9464b8277035a05e4418883b117a22a41ef82e107a23e4c7c387b30a2604b40f08db482f306140bc41d983ea07042dd860d005e18dc487905b27264bb4650413d80562fc409e910717e904f6015860d005e07042dd8637121e02ac5ec8409083a0bac9bf943f072a14344e589cd227605ec2ec83e50f764a4c39594ab06d60c04a86813d03e6081c8fa91ba827b16ec30686371222445c879813c835b14dc1c181ac8387107413e41ad80f61af410493cf095506861c182088337104c94b417b838216ec0178083204605ec306910727262caa0bdc913231e2444879890f20b607d40c481a124a2596cb4140838c6200ac0178125049207042dd860d0c6e24448798af5031212a45ec897907aa2532017c1c10106441c01785bb0c1a4e4c560413dab0e) (q (ReplayFast.packedGroup 6 0x37ec13181448757593c0124397802a4ecc8d741379f3a524409b82fb1cfe15dc7cb4393872607020f6d06927424eb40f64393a92204dc1848e8d1fda15dc80143879fea3d241838fbc86d33c0475083071da90d9e5708b29165600ac9c440838df6089a008c0110105039600880e4868b0044403418f8022063a048c0110121036600880d8835f00440d74337802245ca0f2c01103c90176008805c866700444634231802208c20e7c011039d0476008811c865f0044387432b802227ca192c01123190c8e008935e85f3004470a42eb8022209a171c01126f10b76008924685a7004425742bf8022562a15bc01123750ac6008873e855f004496042a180224f4a149c011215108b6008822c850f004436c427d8022468a12fc01123a9095600890f4849f004437c423f80221c4a113c0110ce1009600880248437371c3ad8dc8840b104c1b341ef8b3616a40f741f19af60a1c6be41ed82ea52520f3cf4b080a3efa0a0c1411729075e2d985a32421072e175838e83230ce41a193c68307500465d8cc50a4e334a0bfd02d217905f6ab095d1158d04862ec87d882074d941de871a80e735244b38d1880170044039801500160e3c00e81031d861a346b9958f0b961bbc37886f50c36072c15784f326f6577c6a284f309da1bc400a83ed07564ea46ba817c820701cc00a817f030613b4054810307de45a437a8f8f1f521d7c7d74103830613cc276817f024201cc00a902501523f3c08186f503221ca2081cf951e5a3e9c7d481031f55064627984e309ea0fc41f98f092a1607040f3817b0436181c8ef862d0ea1060e0908073002a0e3c0eb82ae82ff048400a838f00e60b7c15784f309c613b427a8183008a3c8c0f382db22ce05f40c8859d0b3e16840bf83ed03e2108422d87690a3609520f3c015273e0654a35823f1d39060e00a838f05be0abc2c481c113d60be47ad8f550aee39f2090c073002a0e3c9198c7b22720cac6c881c113d6048417d8e3b1c6215dc6ee41219f623a042bb8fa680e70054039839b274101ce039812082071a0c01d82a1093a4d8cb0a407389c613d403980150016563c220844f002e040c065818321de0c940f38b8f172a081410182dd273e51ba0f3c1e7019607b4223412180e60054005958f0242075e37a91690fa9040e017929701f101ce00a861b00e6040ca5a8d910e5248cc37a8120820701cc30d8015071e0cac0eb85cb2a16040c39486f50705075e195807307e20486227801502420e3a039c4f30c3615b42278015204a002c0659471064a34e400880450c3600740eb93a9018601ca102d37113b6089c81441ed9e12169c3eb41e78b3a16b43eb41db863e41a20e3c31f055a513a08cc20513be0a4c08c418380224094394866b0dde45e20afcd85061236f20a2cf531bf60c147e4413b802e456a090ced11d560bfc6f9410f87260e3a085c25d04b252fc98d838e819f0ccc245838e803b0e1c007d0a7019e429c12c825b001e278c00e844d2901007600789e304b2096c085400f87c6005447e810f001e116c2098259071e09741b3400f801e0074a29410f84b200541c7825d055d033e225844f04b6097c06740a9828a043c5f880a9195608f489280a91956043c5f8823d02422c9c0548cab002e06547ab8e6e8243043c5f880a919562e440108ba7190d043e0a280a91956293c08780a919562e4486e85230b8e00541c781f502422c9c0af8abd01a601e409d93b7193904ee07d813b2971043e5c88015071e0484593815f157a034c0878cb3194a3d5c308841b05a5057e0549123195504860548eb31955043e5c892970042109464340a9821e02a45f8410f80562e42086c01107c65552054cb9101522c9c90386fd08264a5c65940a9821a321c0908abd0152043c6584121828a00541c7815f1962182c5c8836921e647b4090415fa8f232cc37e8121964e0484658810d190e51e4a368cb317e257349998ca482432c9c0908145821a321a090d46d17e2043e8838cb3241e2e42086c021172103be2f89372815308fc20583a112d101d66428021171d008e0088811019618642e89638803300541c78019089e0c6a00fc397071d006600a82b1071d004600c80750a8619bc0088023056e051200cc0190152007c15f40a9a66e03ba00cc0ef0242007c0c18019130604340878976803303bc08780ef131e007c0e38a2b0a66048403c863102be004400c80a900ea093c2a08d98838f060c00f863102be004400c80ef131e02a4090810d021e093ca6389d08307007c0e3898b01de263c52681210c62057c00880190152060ca6341c781de0cdc03a4183821e093a086c5c3083247348cc896f10421caca60810d0a4603c475e863a8243007c0af812081df007c0af80ef0243265c010898c81df007c0af8011003204840c180ef0ba2175412881da81df03bc00f815f00ea0044011866f08ca190482982e3048d03be00f8121030626f400c8011075e057c03a8463057e09440778537123624544358949038e1cac3b686b90a7a076e05494c71369071e03a810d091a03c42c989b483070084502412192ea00844c140ef857e29442e185370c69007e1dc80150022007c077807508ce15bc0c1812108464dc493c827d038e521400a86690cda1974394832f089a31ba0e3c15f1b61060e00a8011003e03bc1c7865d0306) (ReplayFast.packedGroup 6 0x441c5fa87e116b62cd43dd890f122244ec88b92932b0e554c39587012a3e02a2044c69107a100e60538b86806f119439e80a9006e00ac04480390146150c08a84d11fbe09640008ff90082275c1c48fff069a1d9c7e340a388ca00e4089803700561cf4010968d198a05d466b87e1011202a412c82010852031c77c9279040e08c459885a30ea2013c020811b0d4e580465d4039ad1a1cf423280a9006e00840158cd70072022480340398e561cbc7c68cc4806f05d423280a90e7a5a3401b872b1f1a0994234860b0072155423e8633121e246c89d88cb01461cbc08996710852520c0b4836b15de54140e540a3a2662ee201cc17508ca02a439e80370e563e34234860b02265a341328039014611cc23e8e5f0532170431980eb003e244c0b68fcd1f9e23841c082cb03ae2dca051c17508ca02a439e80370e563e34234860b02265a3413280390932028c056852b0e5e0a6457780eb003e06941ec901d02d902b60568bb88147044c12c82330452499c0f4814f08f6066201bc46501521cf4b468037173a028c298852b172e46845cc40a382ea5a3439e8037173a182c5d18465015209643dd929312de459431982d726422e5c57192670a3d00de01b873d171d00de232968d007202a40ba80a3003e03ac0f68113006e148c298852b02de08cc056c2972a3255b2051c3cf0e0a401c8028691071d00de23280a90e7a5a3401c8037079e0dec14c8fc702ce000201bd68d00721194054817503da028c30587e1022603ac00f80ad059200dc119830124150b260b29670815b049410890151cbe38cc7e6816d02de0c444eb8233113e02b480840a38c161f840898555053203ac00f8fcd02da0e0405180a115be170c9054299879e3fe20f6c73d0411075e00f8113024a08447e68e3302da05bc18880710466227c2c280ad815a457c7c041a18c1618ccab68ae5166a54c400882d482eb1cf401c968d08c22f140898ba129060a6201cc73d08ca02a40eb861f0ff204943178315004206841e080eb084605d418e8039210613fc1c683a90702000c7c78fd11f96215c41f81ec807306840eb8175063a108c07583c1062a008423280a90c3e1fe4092828304d20e3416480391c2e3f44095c12b000500e61418021024a00e471b8003016e213c28082e7282e1b9480c83030ea100e609287590dd21d8c1d88e390072000a1d8c12502260ec471a8e61000641dc6ec43b1822618bc8c982b318e21a9c1b280370442413a164cf8f1f5a1d943b18fa91f5615541649631120611fa1c6c0eb0c5e13fc2fd860307520e347c78fad0ec61d647d592051f5d0e3601081250006213c28080b7071a50b480643a98c0617ec70b8e370ec61d6471a92051c710e3630185fb024a18bc0018035109e215c41f81ed1fa20e3480c904f06071ac40898f852cce398a0f6c67b0e15068618a802108ca02a40eb861f024a0dec72081ed03421fb41d8839d1f1e385c6a68fcb060600d405b94851fa2035c26983f5082a214c7428a0f1fa5068630f81ed03ae110c023839d1e8505d61e080eb088a06840ba83a921050c56b46831500ca2e72200c201101642f4a3d43b1886e44e48f84315ad1a00ac5c341fd90e6362c41941d7ad1a187c0898315080207b41ce80171df20804214919b0b52521426580c704b208c40fe84630a46390417181d708ca02a43f683b100ca119c5c744018c3e044c2004485840210a49a944018fda0804214881302fe100218ac61f078203ac18a8811088a18040ba8d9d0afe43ec83a446780ca119c5c58b89121e2394a43872f041111f65d7872f174911e62398bb30a4e2ea2239c5310a562e92234cbc70e5e2eca233c3010c7511961d2855b0226118c12c82010852031c118429985322f32231c047008205b2113c6b7044d1186010802b19a907ae0f58b2885ef411ca6841ed85ee07b21c7c2f721550046008838e86a30bdc1a8436185ee0d8222fd5a9071d116e9aa838e81cb03941c74015802a0e3a1edc2f707b5114e17b902483930bdc0e44037806e0e3a06cc0d9071d06be0d7838e800b0bdc002444f85ee512a226c2f72759112e17b928684830bdc120444798d20e3a222d35d071d110e17b952a86bf0bdc1af444185ee52da21ec2f7230110de17b9446884f0bdc58a42ef85de0e3a212c2f728c9108ea7a838e88430bdca35441b85ee45a220ac2f71ae5104617b9500838b07141c7440f85ee3192206c2f72a49102617b8e42880f0bdcb26440585ee4eca1ffc2f7261d0ff617b931287ef0bdca5843f585ee530a1f9c2f728990fc617b945087df0bdc97343ed85ee4e821f5c2f726310f8617b906887bf0bdc83d43dd8e2a0e3a196c32d071d0c86190838e84d309a41c7427585ee09d218ec31d071d0ca6194838e87af10341c7431f863e0e3a076c0ed071d0c6618c838e862b0c541c7430f861e0e3a137c2f704dd09c617b827087330e641c743d38e420e3a19dc33b071d0cc6198838e87a30bdc39443cf85ee10421d4c3a9071d0386070838e81cf039c1c742f185e20e3a1e6d635071d0f1e9e5838e87831c9c1c743bb8c4a1eec0d291851d7d099e86e80170f5a597495140eb81d60e3a131cbc304c6303c133806484c70ee41318267a20e099a1dcc267178651e400343afac7a0e3a1c9c015071e161c1c94263978633fc9078cfc828b))))) (q (q (q (ReplayFast.packedGroup 6 0xc2148447075e072c3ef8b9300ea44c45c5896f22ca56640dfd337171d066e01c9329015100e62188021037e2b840cd8b8f0b86073431d891b119600e4a77802103362e3c0df8ae103ae067e0cf8b9483af000c3f98446839f0dc41bd80eb02d9073629b85310a560734541419b8336174429191a6833700840e78b8b28862a0c0df838500422b840eb8545171230246f1819b1729075e218802100722b847e68fe107d20b3c16691191ba201e45c441cf8e7a00840df8ae11506194c8ae8b94839b2e248de8b8a837f0084001967b1df210a4651917b01e22a0c5c58b8f12a62e54b3481b186b640da0d1c01d057d05d60d58174831f00740c74199a73605f20bcc1f702f1061e226801481f303e4212406784b6019a041c25d010505f698d833082eb05d42f285e311b505d631287bb117e221a0b7d3c7067505ae9078aca82a3350c6a382fd1abd05061298427019d04c60c483ba80df01bc01240c38186109a095cd3b1abe0c1c6a341219b9636e41838da4822b001c5b6411180562dba033c0bd00ce0092081cdf31e320c2477141018b360402041c6a7010503e616396b481bf1d3c81b40dd8eb24052068c7c10a1502ae1f38120806b00d400a90930aee236442b80dd014f008410b40a389d2488203ac7470871015e0be8057091a00c41158ac880af098c2468031806233142978ac6806314dc2958ac48033060c010847880231af43b7400b874a175436d856102221b3438b870d066d000e001801700ea000c00b840b171e441c07c40038006002c0188c8b002200ac05180192292320a018c0110056028c0fa860d0016000c3e080570062320a02bc0110056028c0fa95c70b7600ac05181ab0f8207d43068003001627fc50190e3079e408c926891121e62f6c10695b3031606141938c80803300643e080110056028c0fa860d0016000c018c18719124ca40548031041643cc48895c12b6614ac640403183021f0400e8d3502d655da00cc0110056028c005800319160064018805721f500c6001800b1906322c00885bb00564fbc05140198006002c645801100561fbc051401180062e1c005d107002a102c005889d06ce00440518031005e18340fa80a7196a467448890f3222e2f6c10681810192186cabb85cb06a21e6c3fe8018814f0044051840b0016227437e83668063102c005889d06ce004405186fd1729002e00880a3081600740188b93172a050454193332316002c94a8b8d03e60ac45c540318022028c20581f500622b048c58abe8063004405181f50c1a06ac00a840b01a6083443c90f320b624448818213260249cc65a80f11942325c05585470151004600a840b002e00ac100946d135e26ac5c98ae10c16170c0d2910704121f843dd8b35121e2444489934b2276445c8c78a83103a561c6ca800b0e561c0438287070e062db41d187b91eda2e245c5807923a61ccc15585691209002e00a840b01520df438281a300161f1a001c021002e000c10880df1726182c05380d117120044104949f0b01004601080d11712000c10880df014e15b42188201079e18bc00e8017085a1f04416858100220d143d48c03039600c4111810281a3034405480210006084406f8b93014e182c100862f0c66243c4728115172a1fcc21687c1105a1cac2b6861b02a2181ca7b8b8a822b0344054802101be2e4c30585310b821f8490540d18042037c5c98017000610c405882090fc208440538201079e00741e982b1022a073c2c080d115c104560108b8b01be2e4c3f0860b17121704292920a81bf000c108801d014e187487d87ad2546013406f81b1031a0baa06fc0030422029c2e58431002e1fc40da94a08007037c054802100062e54051829d083210ec1b8839507aa007408a8b9307ae0be41b98b6c822b037c054802100062e54051829d083210ec1b8860b0fc20a9c4008701022a1cac9988b352b8217042919581171104560108003172a028c88f879b0fc2037c054839507aa0a7420c843b135626bca3f8f151042243c3d1896f166a5704570888b0b1e170410c8b890262489436d8a830b620ed206fc02100062e54051829d083210ec1bd83d71726182c3f082a7100245ac3ac947e800710c405180210f82037c8728b93079e4ca40e5842b2b4656cc054872b171614ac28895c10b162a0c487801f20b6239408a8b89004203ac2aa812b08663e94714897f000504ae3b58e1302563e2a08ad027290d037e01080df1726438c209818722822e3206fc0210f82028c99495b301522e2c295913f2b81031e8118b8c815b16ec2e18b22814f028c0158017015a16ec053801507ae2e1c5c9915d1bc20822053c02b015a031c05386090b76005c5c38b93220e51b41048ae10f765a345419023041e243c48889132276445c8c783a32526561c6ca872b0e022abc5b640c78c1216ec015801708620f3c8f78209033e105c57081bf1df22a0a056c02b1719029e2058b868147029c00b8bef015a102c063910717ea2fcc3f0860b15ea170c0518a930c6e0734488879b16b643cc15d40c7814e02b400b8bef081622745f98a93220e2fd43f080c70b9a2d6c05580d30152037c3cd858122e22fa40c0853323a1037e00b8bef003a07342e08be907ca048c0c740c781be2d6a056c015014f2f9c0108b5a8147005c5f7889d15ea170c30580150742) (ReplayFast.packedGroup 6 0x962b6804f03820094039803505860564b13814a806b01cc0238035009605740418017201e0942041c073008e00d480780731b1a3c6c02780350ada009483a8d571a0a27a46ae84a3166d012e025856d004a41d42fd85ed09ee00d40f780730ada15cc0b09509006a01cc18f80470096013c0f7856d03d212dc0594073804a15b483a804b0bf617b427f404b8ada009483a85fb0bda012c3bf84f900961df42d385a50bf61dfc3ba86910ada009483a82590ae217b40e386b7065d012e025803500e63552025c04b009e15b401290750106024c05281bd1a3a128c1ec8cb8814b00d45088101009e15b40f4409380e628446824083942201cc682804b00e6357401a8a1102020c84027856d004a41d42fd85ed058a363440781e909f206f40b48d1480970c8401a85a70b36012c1f58f6e809f359c02780738642169c2cd8035080e3b0c3ec404fab0617ec2f6856d004a41d427f831f1b1a00d42d3859b009e0fac3ec404f800600d42b6802520ea35542ae8d510d2a071c8394035806a0c7c160844c806b0b042b6802520ea17ec2f684ff07da0c82012c035004a0b040394025804a013c01a85fb0b4a17b42cd8e412106402c1638fc1098e117c27280830006445405440838006351a01ac03521060092039c02507c2013c2b6869704b217fc2b985a50b364cbc0ed8093061e464c25a807306920d1ca24956904fd01ce2ff8073069e55a403740738b4a169c0394035806a1fe4012856d0d2e15c42d387b1218100d6001856d004a1a5c2b88035014a020c05b87b08107009434b8571010502de2fe8444814b00d405285a70b361f6a052c025009e1a5c2fe85a50b362e1452084c72bb213948f34035804a029401a804f201500d60128e41004a02942fe83c7006a0b1c84140938ada17ec2d285ed0b364cbc18f84fc806b00942fd85ed1f82117c8418025009e1a5c0d0828b0b4a166c26385510aaa139416083e70069020e1f086df0da60b14049917f010602da049cd4302a213cc04940a58b3602940cb9049004a09642b883dd050e420a052c0250b4e166c0528197004a139c2fe83c7002a03942d38d5f1ab21d94912828a832f390401240e5804a03946a3856d0b4a166c9978d5e81cb00942d380e521820f82072c7011a8e00942d3859b063e02968c987d8812b0acc1f840738d6e512201ac2511a66349c3b18d30804b09642b685730b4a166c0f685550aa200d40728047227210dc22683ff0d16131404a92ef014a00940cb80c11a8601cc0e0825103ad01ce68f82fd00e5039601a85fb0b4a17b42cd84ff07ee0fb402095aa816f357c6a38d610eb202a2049cd0b05f6351a01acf890bf617b404984ff078215b42b8958f01ca0c646a181ed0aa215b46848d2d1a6e345405b803481cb07b42aa80150aa2093400185fd088d024e12c85730b4a16a42cd804701ca07dc04984c51e46402c82541f7865200540f685510aaa094469441ed8bf616942f6859b09ee13e426084bf07e60cb20f4c1c1165e008457441d7800634a20e6ce7f05fe39ea0dfc3910195068613a801482130684084852f176502ce0598ef283430424545406f8b5216942b9806e833f266472c418f84da375a025c691009609c20a2c01507c61012063c039170d002e99b800a816302c4a69400b8016031c1f280c701f3000c992403381820722005c0c701f20f8c019800b024a000c12494b281f3002c063801500664ca407c83750746049400182491da903e66118bcf1bca2c0a019c033018e000ca5240338066031c1f183b300062d1a019c0c7046a002c0018595266a0b84015836716da00cc5c940f78fda59849a940c780722e1c99b8c850056002c0928091849a01d60018f068017024403a8039000600745c380c701ee32140158be726522a940058c8b04d64fba07bc0c71d8a01d2063c03901222e1c06386312652001a063d329007202445c38c85005610fc5f3409180ea024433183b7002a000c063887f010d031e00a800301f2021a058d1ab22723d0a048c07500060edc07b845c80eb4cdc03a8a93157600ac541407580ea4cdc55d407580ea2afc01c8ab300060074552827680eb00e4559932b1506001c5418039156600bc9078091158100e6873802100722d6c5ca8075015202c40638b8926622aa2063c039016201d40548021172a2d6c0638a832662106484c40c7816200840a2890f018e008403a80a9016200e40a2890f16b62e5414e8419003a56e493381a11725051601c8075015200845ca8b5b0b2255e4a3f80f10b722e2a058c021171e01d40548b9500722d6c0588b8b1db2333454140b180423b7c5c74075804206fc0108b950072008403a8ae116b6106400e80030162243c8118b8d031e0514078819f154a2e4a0cfcb350b1a163c92c418fa0462e343a3874117161aec5c9860b279a063c5c44145804200e4058890f20462e345ad86bb17262cd4ae085c10a462e248f086db17161e2cadf83a5150502c6010803924fa2d6a03ac02100722d6c99b86fd171d00e601081cd171e00e4054807515c202c40cf40759df200845418039015201d41bc8145172643a49948b94828b008454181cd00ea00e40548003086254fc38e861f172a105c214848520661fb407a9677217a0f7c1a084210289073601c819ba66e02a203ac02103362e5401c80a90732)) (q (ReplayFast.packedGroup 6 0x395a116c0031c8d08ae0018e508453000c6eb422780063e62112c0031eb9088e0018f9a8433000c703421780063e82109c0031f21083e0018db6841b000c6c4420b8006393a104c0031b7d0816001845683ef000c72e413780061162084c00308a902260018205038207dc00a8109000600541f6808907c64c92044c0031c820fd463d8089139e04da102c003002a042400a8e4107ea36420fbc00306fe0e5a0f9c30701f5021e001808683e3000c7f941ef997600ac5cb418f8006063a0f1c4d10e99000600181e3079a55c49da94d30e3a057492d800083c7000c0f787ed0c3e204c8f381e3079a4ed4210840129b507be00b83cc83db000c77e40db8006036a0f1c3cd03da46bc402800329a6078cb3b41ed800655c41e641e9800635aa0f1c44904090006001800102b24ed20eec0032769019e9b2825b00ce08b20dfcb6f078a30da0dcc0c7007200ac64241ad8006373a0cec0031f8d06562168230808f000c023835b019d02ee0de807e810b4bf4138407fa83a227c42586eb00aa021403f85290a6a02ea0c3c04907dd05ee28281dc828b127caf995ea827f0a3c02a86b48277000c9d8412b80063ac208cc00303c504560018d3b1aae344c6b094971a7d04460018d5881cb000c7fc40d58006534a064c0032aa103160018ffe8173000c77f40b799aa2b2c2998cbe8163000cab8407380060da202dc00300b501be001953280af000c000405180060422027d6230391012e0b480b8804718c48738006802f01442e8804b1986008c37a925d22364cdc00e800d002e015c3d5825509b6013c0a2826f101e3ac2027c00d048e005c02783df0909013e0068017009e080409f958301c9015e3f6813a809f5214123404b89da4972011c00d2236497401181690296005c06a801d0c321fb440a88c30852091c0a2823e8047005c058400da35a4cdc01182670019008e00a800d0482013c00b80230096003400a824103da008e0068243224600542108072801b008c0064051802e1864a3e4023809e005413783e3002e0e6c991400d802a439c8918243002e013c0068451001618c40118051206a0f6c02b839b067a046408a4057802a005c027800b0046014430b80572ae1014602d804b816e0f42011c0170096007400684510045012e025861700a2015e276925680a3003402886172935014681a933700a1012e81a804a80a31744228804f0f6206b41cd81e8809700341cd9337001a013c00b84510c2e174402b844903d21ec4a3e88052cee090c0ca90e7224602bc30b9257002e00540279337001a11442e8805703d21ec4a3e84e500a2201426d86e30cbe1f2478985231dbe02a43cd81c1047a00743148341018a01bc97c8607033a07cc064811114e2012c5414111845e044409587a51afe07c45e7412b910209ec59040c9815e0464064411196b62e2c26c8b8881932a6c0698b6c818b013c3d88805002e18a40628d670145015e00e81ad0fb603543e18110801b005400b8eb1001a17441d6400d8192090c11e804f2246005400b862902560d840b78009001a185c02b903529361ec433087bf0ba25692064c04f003a032430b9257002e033c31e82f5002a448c00b9035266e0d8400680090256090c11e8629083a11541f18325037259cc3e940c9809e4cdc30b8015002e534c00a86f5230e0f42052c6f507a1013e05286950d221a2c32d8659003a0c8c3ea8187009e46b2052d1ad014a005400b921b09da06fa052d1ad002a439c891801700b640d40028657014a1a248ee84972ae2030421081c90d0e36ec0e0939f02f63acc30b865b0c5218c411e83bd037215f427b863d0b6e1b5c3e58115299a0462052c6590cae439c8918015235a08f412181f70d2607bc0648421216e185c99b90352aae015c05483db03821d44a4d92570a460e2caff80a51d26374c8069019148a128ca4940a58e0a1d5405241f7802a005c34c805b2246005400b804906c212dcab841ef802a07b600b805a821304247e341e98cb61984371411d862604720edcb3317fa335437e8cda83b3076c3b281d883b73fcc3b18fbc83af16ac26241c7a42641d20e1c04107ed030e2d28571044d009601280c28343519c2ef8224832f2b8c0158b3082ef002c0544109821205d60018e2682130c2407dc0032009037e66a828b0a6e2e84015827901be0a4407d95f881bf33545d0860d021232fc499890f20b600ac13c81f5220648b414d841301bd042666a828b0a6e2e8401582790c1a54dca33829a80630424010803082d700841bd829482a330c40108b748297002c40741458bb20f9c0e14073a16e555a02bd03523ba14fc86e92d8806b439c0a28a95006a2b1c542860d02962ae45668003130201cca3383c515961cac5528056829700d456385bb0c122b349c98145152900d65668a85028a2a540b58035150a051454a8acd1dbe2b140a58ac3221623e4564414b9dbe2b140a28a95159a16f42438174828b051440d8065150905168738acc822309f411f8814821b23547604105820a336a080cfff1fe23df446a8dce81cb4d4c19f947a816f1bd49da40b3822230c2052cc9f157e538c5f940939f7636e47df88d51ec1020e4df8021147d01ce015920f02ed013e2e88017002a0f8c228816f028a0f842068392809700744b088fb11c62ad40868ab712ca2a6a01ac2671571) (q (ReplayFast.packedGroup 6 0x1401a4083800a020a063c005018d07ce002829a83df001415241eb800a0a420f2c00504f1078600294a081eb001407a41d9800a280a0e7c00513fd0726002824c83830014519414b800a052a0dfc005049506ce00283e8836300146404183800a33120bfc005199505ae0028cd482a300146674149800a2e7a0a1c005190904f60028be6826f0014645413392460b6402c41318baa3d3208fc0a10165046608c84c30165046e2f78601065903de0d88392816700e400280b321ce18c40038b9681670014514800b0236001408f8cc1165a03dc0a480b30b86550a08fd0e5000a32fc5cb80f70292439c9078cc08237001408d905b01ee2e5c0a4910321ce330208dc005121e21e465e80b301ee2e5c0a4860d204628bc0fa86391972050c0c1856d0c36145c08d8cbf23ae43ea08dc005172e483c66087f3066502ce0028cbb00422ea2057c00504a1016601c90e7000a30dc5b7805901662f440fa815128c6483c9f7914d186a170461792a308ee30aa02cc0af0236206c1468058815f001402c802102662a7408f81bb023604f461583a7015e171409b8c2d090e099c6838131185d04de0028059004204cc09e8137023e06ec0578a9d074e14fc6e84137800a30ac54e8535026d04f62a8925c823f001402c8021023e04de99b8c32823f001402c8021160a04dc00280590042497461a923d000a046c02c8021046e047a09bc00500b20084582800502360164010853f185a1cbc30b881b24da06fc5e841339f6a001408d8059004230d430b85590c8a08ec08fd20f17a1046e00280590042439c61b4059800a4cdc23a90e716de2dec08d925d0a7e15645b98a7f00b23b640ce8b5702960eba08dd337000a439c5bd8b6f026e04cc08d811f0a9a3b943238ade826f439c5ab93370266510c08d411f800a2dbc099811b08ea05ac08b854d0c2e4f648d080eb023e134488881ce823700140998b7916f61f8423a8b7327b22b7c08d903516e104ce0028b7916f62dbc23a805921d1048e3bd80ac821309fc119849f068903e60028461174103de00281ee81ab00146a740cb9f06128c7bf4091800a0242064c19d026605d2056c351035a127c072409d800a0eda044c15d00e9021e0d9908e803300140c1801900422eac5da852504c500561a3807f0671003609583fd0082015a002c089001a00141d08015000a107c11c8136802b441c00a402f87860efc12d4015800a22741708015038200bc0568609027900561708005113a002c00a95cd03d6172c04e861b010e035204ec015019205da043d50b01490016002807508a2022400a812b010e030400681230029021e0448005002a027406a406d8cb201b2002c00d0009013e78e8842801f06740f982fa800b001420e839b021100160ec800501f2022400a841d040a4e14103804f010e003c02d408781f200540448005083a08149c280cb06822ce4124927902fe43ba027c087002a001402740cb840e0a5c3f680b1001f032c1e840058112005407b81dd01ee03e400a81d9001e441c04481c9000a102404341c98bb20a140e487512a8a416419280cb0161072637780b0800b03dc00a841d000a0dbc532828081ef005417980f70247072404340f783b203e400a83410112016c1a182f5001e176400a80cb014a0c9430f91870f5a07949f981230d564afc2b280f70bea0e2ca1192d481ef187c20e81e10bf617fc07b41e1883a08140f0808681130eec00a800d089a02221ddc41d07750ef6a9e843c87770e6c1f1810883b3107408440898112005497780868007000c0ec43b7800649221dac0030c2904060018100839b000c0e64215800608520a6c0030299024e001809280c7000c0314245800609121d9c00313b90ec600189a881ef000c07b40138006004a0eac00303a904860018120875b000c4ce43a9800626220a0c00302810e9600187e2870f000c1c34191800606420f3c00303cd086e001821a8217000c08543a38006116a079c00301e50e660019676840f000c1034129800604a20e9c00303a50e5e0018818872b000c7a1419980060662129c00304a50e4e00196688723000cb0e42d380060b4a1c6c0031e6105be001816e833f000c0cf438b800617da1c4c003278505f6001817c870b000c701438180063c7a1bfc0031a810dee0018f7886e7000c7b9436b8006386a1b4c0031ca50d9e0018fd686c3000c7f1435180063fc21a6c0031b890d1e0018f96868b000c7dd433b80063bea19cc0031ee90cde0018fe88663000c40b432f80062042196c00310290ca60018e548647000c7f7432180063fda18fc0031f850c760018dcc8633000c7fe43158006388a189c0031cb50c460018fe4861f000c7ed430980063c0a181c0031ef50c060018e7a85f7000c7a842f980063d3a175c0031e510b9e0018df885af000c7a342d580063d12165c00306710b260018da4858f000c79e40cf8006033a15fc0031bb50aee0018e7e8567000c74442b1800639ba155c0031d050a9e0018d5a853b000c7454299800634aa14bc00308050a560018dc2851f000c7df428b80063c12143c0031ec109fe0018fbc84f7000c7bb427780063872136c0031b0109ae0018f4884cb000c724425b80063da212cc0031d69091e0018f6a8487000c6d7424180063b5211ec0031b2d08d60018fd88467000c6dc422f8006) (ReplayFast.packedGroup 6 0x24007822d024e00d400982d700b60464135841b093e032406980b2801f00a40078058808f08d41b3830f0792091a007c00f008e014402e8175035a000c01a8127067a0cfc132820b078608aa023c05100ba05d40d680130006011c01a814b00fe049c16782b504ca23541174047808e00a6028805d02ea016c0d680130012360c0018283051209840a5833d0686071c19c8303016a00a4024827a80a305d417f8009035a036c1c1806f05460a7c14481d304260af4028406f82ea06b402e8009031e049c01a82ff00260d1c3418d83000605141c4806d82d25ac202ec00900060d040ee404d80020e3a013c1ad002600246c1800301f60b2c037804d1382127c036834100ba009a036c0fb059601ec09a854f20d623bc24f853b00d9013600481ad000605d402682cb006a049c03dc3410761009e1d8805305ce0b2c07d833d06860e14013828911325072037c36b06160b5a02dc00900b6012e00980030efe1df408c400982ea000c0d6800900de101c009800302320214065804b02aa0812025c013000600d403d80cd012a012c1178223069e02946ea40958026000c0a582c109460da41b3834b07860d82042c08502960a0c04a833904ca0dec33a834f1d760c0c46b869b127d02560a58283006a033404a804b045e088c1a78319014b1bac363941c812b00d4066891f11aa226c03f8369114a0d1c1a783230dd60ba2049c33b021a02e2042c12502aa0da41178fb904c901be0d680090026000c0938035010a04640b4806f04b2049c98480b880df000c01a801300de0462042c407000500462918555002202ca03fc035024e0d041b4406f82d2083a023c0470005012e01a8127068208ba004c003055a0cf40a580090096000c156801302321a2c0424049893e4db40bd400980060ab434882710012004c0248003055a002c0a5816900b202a42aa80b30d7a305c05c4049a86a046201cc20d06960f0c14a4013835a004c0248174802700e401a81270026000c1a081f68027004c024806e80bb04bc09a822880930174001803909ce012400984b7006a0ecc1d4812f07de067a02ec00b00ae40d41de90748073002c009800301520174024816102ba015c01c807f0d12138421a407f81f60e341a183a90ec20eb2036c343004d018e02b90351f6e41d202ec003003602a400980fb000606440138757138201360b4831a804f0c5418582f880370e741f04013804e013400d8013001613cc3478003071e0f4427284770902018c1ce805c80c7000c0ea831d04e20b1410d80a880bb02cc1f0806d07121294031404d8026002c23b80b309e600d4272868f0902006c054853504ea0e22013c01b1c82000200dc68f0016139402e4013801613cc347801320ea120c013804d09ca13bc26f801b00bb029492e8056808f0e7402c401b8166000c1c4800103aa12942298411071e018cb32806d076a305c10a82830036014402381bd039a0afa028c22505fe0e12023c07f04320aec09a803505da1a0410b87cd1986015a00dc30105d602ec1c0401389ca002c277800c801f0e74001400d8b9e015a001c00d000613cc00980570ba2330c0074013801e000c091839f0165003e0058057001e004c0848248802700d41be80a8801f000c276800c8007000c023800d001e006c04a814f0166004c2a9855100ad011e00984e70019000e006800f003602540098003006a139c096401b801a004c2738003006a003c12b800d025a024a009c003006a03ec0068013017a014421383ef02820484024804702720d1418f854f06a6233c00d8def050d01460288499001a000c01a8013017a03ec13f8dd1070e0dd417e844b044e0a741ad832106a609ec02a951b113e2284425890b0f420db411a844103e101460068003006a004c05e80b300a2109c1c340518006014401a800d002602f409c84270241014601a8013001a061c084400381f60034028800b021604a405480dd00061a9c07480ad0d1258c4278813104ae033c1ac805d054203ca056c051021602b4059412980a2002c32380568217002c81a805680a3156c014400d801a0142064c61900ad00361ca80c9001a042c08c816d06a63904099410b821600a4064410b801a03240f3816d06b61e2a006c1ad0d0a032400680b30aaa05b41a986e104de006c02c40d38abe015a006c0c9001a05b43bd80298ab2015a006c19d01921264006817302260d6c08b8353024a034c005802881a71bd499b925d083500a60df8019037609ec1908277005204fa006c0c90d0a1bd4085877b02a6106c30f87ed0ab2136c054800d04820ddc02c82af0da24b841fc8299056d032601a80c9025208cc136815f06f20df406980fb0292079e272877b047104b60928119025a13b407d812105fa081a096c125023208ec02b812d017a13b481a80fb01660c1c21381e6825b08ec02b812d06d208bc2518249a06a02ca11dc1190473154c1d280b2846f139c080420f92d608f20a7c233029e0a3a103c273041d081611784a306d1037606e87650eae0c7a06ec0dd04fd079e09081e709460b5a05bc2dd016d071e1068265051208b20a7c4a30689048e09183a48197032c12140b7829e0eaa01cc809038d00d601c8034800b001405b41b9800a06e206fc00501bd04160028104814f001405341db800a076a0cbc005032d00c60028030806b)))) (q (q (ReplayFast.packedGroup 6 0x13c6c8817f291a06240fd805b06020c141554045837601cc03d804500e901ee02e81ef009e01740f78021038206ec0f082012af60b72026c691089d006602e81ef003201ec00f804f00ea0114026801f0082014e0e5817c809b01740f781bb03c210a40db81b5035d00660dd807300ba07bc01081c1009e014c0268019008a012405b4019804201740f781c100fe0064040842904610206178956880ff00840e09369000d01ee0dd807380c601d202ec1bb04220272012c025014d0146305833480230174028801080df01b403a4031824a00c2036c1250391018e09280ae806b047c01a406181d600d200fc01f006901762a1803480b7058c01a405582ca00d2029c0990069014608b8034809f044c01a404d811a00d2025c39d006901260708034808f039c01a404582ae00d201dc097006900e61008194801316ec004403780020712012c02b004900ce00083c0806312642b2402f8932120a016c477016500a636d80b2804b00940bb4027a31604da012c01d0ea618c469a861b0b9615b402b809d03d201d4048808b012e077c0e8829306ae047200bc6e10165005604f8034802706a40bc401182da00d2000c0290006070c0088003002600cc00181c300010046008812a8027004c01380110256000c00a801302ca497200ac015002606fc8f78036802b005c34880150005006610e8030802f005c08d801102de187c72084fe802f009c009c013002203a400b832f07fa01ca00bc01300061c743f69139002e15cc10182992171005e071815b003a0b8c195825f06be023c03081b300b2004474b80170031004e00880130205005604f844e8027004c0e1800280270914008c00b002200040168013002a0a9c0018159005e0054016861f004a3904077402d805e0044016402f805e28440014031843e0884127402f8022004c0ee84ed01c900460178039029600a437a8341067e0cf41a1825d0022004c00b80310aca1c8c19280c32952097437a8723064a13942ea823f04aa09f41aa90c107f20b340eb80a2806303d4018402f805e00e600180130072058c0f6403982ce000a018c1c903d900be0a582d1000500b6009814d002a0b2a00dc6bd00b10046268801100360d0c1a085210b4a150c29f87ed11d60804048401b80220054000401189a2187c017800100220e741f081fc8023134401780110001004e00980b3003600d429a819b005900be1a183410a3900b600980b3003600d429a853300160ee200dc01b0053187c3f6832c80371c8c00e800b0026148c30f801b04fa00a40ae81470c8a078c00c4029803600a42918171001618040098019005a2844031402d80020d0c92a40298052496a00dc01b0006002c009852302b2058c016911b003100b6315804f10e5006e301800b0026148c00d80010686495492e8018803744e4301852300364b0a009c02d073a00bc009848f06c61b3c3e183e100020d0ca2f402fab7200b424c861f0ae21e3c3f483550f4e0cc4001809b02c602840c98a110c3e0cc400083f905620a6414587eb10860cea009c523005a007430f823f00260c5a016c5230016551492e8031015100a60b18002804f055c00140158006059c161814a80270564001401182960b0c0014005800a00d40638021002603e40f281f502d6439c0f9808303b604149f7914d0b8200440a84005818e008400990e703e605ac07c81e5024a037c08281a1252a0014a4781ea8027439c3188007018d004693380b2801f10bc07b967a801b175c05940098c12492a001c0030012004c0068d8d023205840a582ad02010036001800d0692003c001800d06861de405886850099003e0048013002100360078003067a0032007c0090026003c008c2370231003e0068013000600a40a582830572003c1a682c9063a090c01d868306825084106400f800600a40a582b9059e00340048013067e003c187830307860c42007c14b059e0ae419f800f058e0e041e182d4801f052c14182b90682003c27680fb0cfa00b400881152842052c167833f05720dfc123837302960ae426e84eb07f600ba008c02d06d2099434185f92839003e01a80c10896003c1c8833704d609ec19094890651003e097822d06260da41e48264801b0024009800305f602c4006831d0646003c0ae8308801f1a0c016814b050613b40138320801b02c417d8009002600340078013069a00ec34180030022052c14182cf05720824121942100710046004800302ba08f2006c2fb0026000c0088119001a00a4016814b05060b3c15c8047002a0cdc13d868300aa502485d9612802b00b402381bd002a00b43418027893e07e2006c0b10026004408c804b0012000c0138029008a012424f80b309ea0032024c329053a02f42254045806a04bc1538111053a112c05f84f50002103a014c0090112000a013c3370566009c0ae833a804f011401a812f07de0da2008c0b109da0022007c4ed0231002600981ad0012360c02d802702ea017400782d7045a0044014811907121a1402683b5093e02d402981270a0a05ec42e885b10c241ac424885111e611c4237808101ae14e433f89728053003c004801102ea06b402e822d024e00d403680028023016c0ba81ad00ba0024007822d024e00d40018027005202a4380837105be0c344568945073a004402c4029804e1bd40ba81ad00ba) (ReplayFast.packedGroup 4 0x12b2017c1cf03b200440d88487064e4ae200ec00f000e0bdc3cd8009030200842de90230052002c054853100c2009448988e1003215d40e5817d003a09a401d805900221af425381b0803b05f41298691003a17640cc802f07ce4b8c0d18d0f1c5e343414980a2805b0004002801900061c1406a801500aa03ec026813a8053001c015806e804b00ac0008005003201bc01440078042050a000d0e5000e01d4015806d0001006600c80210049003e00c8021001e00960cb809c801f0084012817f0016001c3f980210c5a02a42e6856d0a2e1f04019957705b60634016800f08561d2cad982d3030601a402f80870a4e000c0e5829706ca007c08782ef00da00c402c82e51d6d00ce01081c101a100a61b8804b0016007c02c80a90006014401a4001800200cc030801f006d00660dd80190056027200cc1bb003200a40318039007a016201cc1bb0052018c00c800300ba07bc0878107048208f4248839700f2139c00b809301da0d7403340298032000c00f803900b200a40d6819d05520312014c1ad00ae01f401440398032000c00f803904d2011c029403980ba07bc00c8003007e008402781c10072019201fc04f009207fc040403d80ee08f200cc0190376011401e803f00c6199201fc019008a0104021803f034a01c402e81ef0042)) (q (ReplayFast.packedGroup 3 0x5c0554007800e00ac0128029001602a42988009005a01d2004c021001e16f40008005000e00ac09e81f5039e076401480252046243c472905b0032159c030800908da11ac00a80110362004c01392eb035648b43f981850aee49348e984130396036407f80fd0f6e1ef41cc872b246e382c37694868027003c2de80210052001c8118911001602a42988061004a00640048015002206c4236802b027a07d448788e520b6159c01781a7002648b41e591d2802b005401d81cb03310026010800f0b7a001c8118029001602a42988061005604f4012891311c2243c472905b003200240c58185003a00bc03880150036) (q (ReplayFast.packedGroup 1 0x6400786110042050c09e85bb03ea06acafb8027249a104c31687c10fe603c4ad981b1256a002401a8002801300341d181cb0732002400f806a8013) (ReplayFast.packedGroup 0 0xc7004606e40038001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34067 : (runProg 6 (evenMask 217) (s34067,get4 s34067 0) p34067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h27 h30 h64 h78 h87 h90 h91 h93 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3182 u30 30) u64 64),(R Z7791 u30 30),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4430 u26 26) u90 90),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1515 93),Z5283,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2325 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z163,Z3458,Z163,Z163⟩,⟨(R Z986 u91 91),(R Z4753 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 Z1775 102),(R (R Z5610 u26 26) u90 90),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2531 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3716,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1102,Z4936,Z1102,Z1102⟩,⟨(R u102 Z1995 102),Z5868,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2734,(R (R Z7366 u16 16) u30 30),Z2734,Z2734⟩⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,⟨Z1219,(R Z5096 u78 78),Z1219,Z1219⟩,⟨Z2202,(R Z6722 u30 30),Z2202,Z2202⟩,⟨Z2885,(R (R Z7556 u64 64) u128 128),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3235 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z753,(R (R Z4465 u26 26) u90 90),Z753,Z753⟩,⟨(R u93 Z1602 93),(R (R Z5346 u26 26) u90 90),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7005 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z185,Z3506,Z185,Z185⟩,⟨Z1004,Z4797,Z1004,Z1004⟩,⟨Z1852,(R (R Z5637 u26 26) u90 90),Z1852,Z1852⟩,⟨(R u49 Z2588 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3769,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1134,(R (R Z4984 u26 26) u90 90),Z1134,Z1134⟩,⟨Z2048,(R (R Z6230 u64 64) u128 128),Z2048,Z2048⟩,⟨(R u102 Z2776 102),Z7405,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u43 Z519 43),Z4116,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1235 87),(R Z5155 u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u107 Z2229 107),Z6779,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z7603 u30 30),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z821,Z4584,Z821,Z821⟩,⟨Z1653,Z5407,Z1653,Z1653⟩,⟨Z2483,(R Z7055 u16 16),Z2483,Z2483⟩⟩,⟨⟨(R u65 Z226 65),Z3614,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1026,(R (R Z4837 u26 26) u90 90),Z1026,Z1026⟩,⟨Z1885,Z5760,Z1885,Z1885⟩,⟨(R Z2650 u60 60),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z379 u16 16),Z3825,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1177 87),Z5038,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u102 Z2078 102),(R Z6368 u30 30),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u87 Z2820 87),Z7448,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4184 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1362 27),(R Z5182 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2247 43),(R (R Z6847 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7656 u30 30),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3390,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z896,Z4713,Z896,Z896⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5474,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z276,Z3654,Z276,Z276⟩,⟨(R (R Z1063 u23 23) u29 29),(R (R (R Z4908 u26 26) u78 78) u90 90),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u102 Z1976 102),Z5810,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u124 Z2674 124),(R Z7341 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z395,Z3876,Z395,Z395⟩,⟨(R u87 Z1193 87),(R Z5066 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2094,(R Z6590 u30 30),Z2094,Z2094⟩,⟨Z2852,(R Z7503 u30 30),Z2852,Z2852⟩⟩,⟨⟨Z609,Z4252,Z609,Z609⟩,⟨Z1456,Z5217,Z1456,Z1456⟩,⟨(R u45 Z2306 45),(R Z6918 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3108 45),(R (R Z7758 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3193,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R Z693 u16 16),(R (R Z4444 u26 26) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1547 93),Z5299,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2330 45),Z6967,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z167,Z3464,Z167,Z167⟩,⟨Z992,(R Z4761 u78 78),Z992,Z992⟩,⟨(R u43 Z1802 43),(R (R Z5615 u26 26) u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2551 113),(R Z7258 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z328,Z3722,Z328,Z328⟩,⟨Z1111,Z4950,Z1111,Z1111⟩,⟨Z2017,(R Z6038 u16 16),Z2017,Z2017⟩,⟨(R Z2757 u38 38),(R Z7371 u16 16),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z472,Z4046,Z472,Z472⟩,⟨(R Z1223 u23 23),(R (R (R Z5118 u26 26) u78 78) u90 90),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2206,(R Z6739 u30 30),Z2206,Z2206⟩,⟨(R Z2890 u128 128),(R Z7569 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3260 u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z772,Z4554,Z772,Z772⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (R Z5351 u26 26) u90 90),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7010,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z189,Z3524,Z189,Z189⟩,⟨Z1008,Z4807,Z1008,Z1008⟩,⟨Z1859,(R (R Z5642 u26 26) u90 90),Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R Z7304 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z356,Z3794,Z356,Z356⟩,⟨Z1138,(R (R Z4989 u26 26) u90 90),Z1138,Z1138⟩,⟨Z2056,(R (R Z6258 u16 16) u30 30),Z2056,Z2056⟩,⟨Z2782,(R Z7414 u30 30),Z2782,Z2782⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4128 u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1239,(R Z5160 u78 78),Z1239,Z1239⟩,⟨(R u107 Z2234 107),Z6788,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z2975 124),(R (R Z7622 u64 64) u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3353,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z825 u78 78),Z4608,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1659,Z5417,Z1659,Z1659⟩,⟨(R u49 Z2490 49),(R Z7086 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3618,Z247,Z247⟩,⟨Z1030,Z4864,Z1030,Z1030⟩,⟨Z1889,Z5772,Z1889,Z1889⟩,⟨(R Z2654 u60 60),(R Z7325 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z383,Z3829,Z383,Z383⟩,⟨(R u87 Z1181 87),Z5046,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2082,Z6466,Z2082,Z2082⟩,⟨(R u87 Z2828 87),(R Z7455 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z591 u16 16),Z4196,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1371 27),(R Z5188 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2270 107),(R Z6851 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3080 124),Z7663,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3395,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z921,Z4720,Z921,Z921⟩,⟨Z1731,Z5479,Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R Z7174 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3684,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z4915 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u102 Z1983 102),Z5841,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u49 Z2688 49),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z399,Z3882,Z399,Z399⟩,⟨(R u87 Z1197 87),(R Z5071 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2861 u64 64),(R Z7513 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z613,Z4290,Z613,Z613⟩,⟨(R (R Z1460 u90 90) u91 91),(R (R Z5238 u26 26) u90 90),(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R u45 Z2310 45),(R (R Z6923 u16 16) u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3137 109),(R Z7776 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3206 u128 128),(R (R Z7836 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z724,(R (R Z4451 u26 26) u90 90),Z724,Z724⟩,⟨(R (R Z1571 u78 78) u90 90),Z5305,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u45 Z2336 45),Z6974,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z175,Z3489,Z175,Z175⟩,⟨Z996,(R Z4767 u78 78),Z996,Z996⟩,⟨(R u107 Z1819 107),(R (R Z5620 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),Z7275,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z333,Z3759,Z333,Z333⟩,⟨Z1124,Z4957,Z1124,Z1124⟩,⟨Z2022,(R (R Z6100 u64 64) u128 128),Z2022,Z2022⟩,⟨Z2764,(R Z7383 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4064,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1227,(R (R (R Z5123 u26 26) u78 78) u90 90),Z1227,Z1227⟩,⟨(R u43 Z2221 43),(R Z6765 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2902 49),(R Z7588 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3317,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z776,Z4568,Z776,Z776⟩,⟨Z1625,Z5377,Z1625,Z1625⟩,⟨Z2435,(R (R Z7021 u64 64) u128 128),Z2435,Z2435⟩⟩,⟨⟨Z193,Z3546,Z193,Z193⟩,⟨Z1018,Z4812,Z1018,Z1018⟩,⟨Z1873,(R (R Z5648 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u113 Z2614 113),(R Z7309 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z363,Z3810,Z363,Z363⟩,⟨Z1142,Z5016,Z1142,Z1142⟩,⟨Z2066,(R Z6274 u16 16),Z2066,Z2066⟩,⟨Z2801,(R Z7425 u30 30),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4140 u26 26) u78 78) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1243,(R Z5172 u78 78),Z1243,Z1243⟩,⟨(R u107 Z2238 107),Z6801,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2997 u90 90),(R (R Z7632 u64 64) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨Z87,Z3373,Z87,Z87⟩,⟨(R Z829 u78 78),Z4676,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1668,(R (R Z5437 u26 26) u90 90),Z1668,Z1668⟩,⟨(R u49 Z2497 49),(R Z7137 u30 30),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z258,Z3633,Z258,Z258⟩,⟨Z1034,Z4887,Z1034,Z1034⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5778,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u124 Z2663 124),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z387,Z3847,Z387,Z387⟩,⟨(R u87 Z1185 87),Z5052,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u102 Z2086 102),(R Z6498 u30 30),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2834,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z596,Z4220,Z596,Z596⟩,⟨(R u27 Z1384 27),Z5198,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6873 u64 64) u128 128),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3098 124),(R (R Z7684 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨Z141,Z3433,Z141,Z141⟩,⟨Z932,(R (R Z4738 u26 26) u90 90),Z932,Z932⟩,⟨(R Z1754 u38 38),Z5493,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2521 113),(R Z7180 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3694,Z300,Z300⟩,⟨(R u93 Z1076 93),Z4921,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1987 102),Z5853,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2712 113),(R Z7357 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z404,Z3886,Z404,Z404⟩,⟨Z1201,(R Z5079 u78 78),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6650 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,(R (R Z7530 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z617,Z4310,Z617,Z617⟩,⟨(R u93 Z1500 93),(R (R Z5243 u26 26) u90 90),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2316 109),(R Z6930 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3145 109),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3210 u128 128),(R (R Z7850 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z749 u16 16),(R (R Z4461 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1582,Z5312,Z1582,Z1582⟩,⟨(R u109 Z2358 109),(R Z6992 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z179,Z3498,Z179,Z179⟩,⟨Z1000,Z4783,Z1000,Z1000⟩,⟨Z1837,(R (R Z5632 u26 26) u90 90),Z1837,Z1837⟩,⟨Z2574,(R Z7294 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R u87 Z340 87),Z3763,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1128,Z4964,Z1128,Z1128⟩,⟨Z2043,Z6186,Z2043,Z2043⟩,⟨(R u102 Z2772 102),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4088,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u87 Z1231 87),(R Z5150 u78 78),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2225 43),(R Z6773 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2942,(R Z7599 u30 30),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3324,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,Z4574,Z811,Z811⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5388,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7035 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3572,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1022,(R (R Z4832 u26 26) u90 90),Z1022,Z1022⟩,⟨Z1879,Z5755,Z1879,Z1879⟩,⟨Z2628,(R Z7315 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z372,Z3817,Z372,Z372⟩,⟨Z1146,Z5025,Z1146,Z1146⟩,⟨(R Z2071 u38 38),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z2071 u38 38),(R Z2071 u38 38)⟩,⟨Z2815,Z7430,Z2815,Z2815⟩⟩,⟨⟨(R Z559 u91 91),(R Z4168 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1253,(R Z5177 u78 78),Z1253,Z1253⟩,⟨Z2242,(R Z6820 u30 30),Z2242,Z2242⟩,⟨(R u43 Z3016 43),(R (R Z7651 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3382,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4705,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1675 u128 128),(R (R Z5442 u26 26) u90 90),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2507 113),(R Z7141 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3641,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1038,Z4900,Z1038,Z1038⟩,⟨(R u109 Z1936 109),Z5784,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2670,(R Z7336 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z391,Z3868,Z391,Z391⟩,⟨(R u87 Z1189 87),(R Z5058 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u102 Z2090 102),(R Z6578 u30 30),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2844,(R (R Z7485 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z603,Z4237,Z603,Z603⟩,⟨(R u27 Z1419 27),(R (R Z5209 u26 26) u90 90),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6901 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3102 124),(R Z7735 u30 30),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨Z159,Z3451,Z159,Z159⟩,⟨(R Z959 u23 23),Z4749,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u102 Z1769 102),Z5498,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2527 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z307,Z3710,Z307,Z307⟩,⟨Z1096,Z4931,Z1096,Z1096⟩,⟨(R u102 Z1991 102),Z5859,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u113 Z2719 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z429,Z3990,Z429,Z429⟩,⟨Z1215,(R Z5086 u78 78),Z1215,Z1215⟩,⟨Z2176,(R Z6715 u16 16),Z2176,Z2176⟩,⟨Z2873,(R Z7534 u30 30),Z2873,Z2873⟩⟩,⟨⟨(R u45 Z627 45),Z4346,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1509 93),Z5271,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2321 109),(R Z6937 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3184 u30 30) u64 64),(R Z7792 u30 30),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4431 u26 26) u90 90),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1516 93),Z5292,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2326 109),(R Z6950 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z164,Z3460,Z164,Z164⟩,⟨Z989,(R (R (R Z4755 u26 26) u78 78) u90 90),Z989,Z989⟩,⟨Z1781,(R (R Z5611 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u49 Z2532 49),(R Z7229 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3718,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1105,(R (R Z4939 u26 26) u90 90),Z1105,Z1105⟩,⟨Z1996,Z5871,Z1996,Z1996⟩,⟨Z2743,(R (R Z7367 u16 16) u30 30),Z2743,Z2743⟩⟩,⟨⟨Z460,Z4012,Z460,Z460⟩,⟨Z1220,(R Z5098 u78 78),Z1220,Z1220⟩,⟨Z2203,Z6724,Z2203,Z2203⟩,⟨(R Z2887 u128 128),(R (R Z7560 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3236 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z755,(R (R Z4466 u26 26) u90 90),Z755,Z755⟩,⟨(R u87 Z1606 87),(R (R Z5347 u26 26) u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7006 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z186,Z3517,Z186,Z186⟩,⟨Z1005,(R (R Z4800 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1853,(R (R Z5638 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u49 Z2590 49),(R Z7300 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z348,Z3773,Z348,Z348⟩,⟨Z1135,(R (R Z4985 u26 26) u90 90),Z1135,Z1135⟩,⟨Z2049,(R Z6234 u16 16),Z2049,Z2049⟩,⟨(R u102 Z2777 102),Z7406,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u43 Z521 43),Z4118,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u87 Z1236 87),(R Z5156 u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2230 107),Z6781,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2970 u26 26) u60 60),(R (R (R Z7604 u30 30) u64 64) u128 128),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z822,Z4588,Z822,Z822⟩,⟨Z1654,Z5408,Z1654,Z1654⟩,⟨(R Z2484 u128 128),(R Z7056 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3615,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1027,Z4859,Z1027,Z1027⟩,⟨Z1886,Z5768,Z1886,Z1886⟩,⟨Z2651,(R Z7320 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z380,Z3826,Z380,Z380⟩,⟨(R u87 Z1178 87),Z5040,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u102 Z2079 102),(R (R Z6446 u64 64) u128 128),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2821,(R (R Z7452 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R Z587 u16 16),(R Z4188 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u27 Z1365 27),(R Z5183 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2249 43),(R Z6848 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7657 u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3392,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z906,Z4715,Z906,Z906⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5475,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3656,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z4911 u78 78),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u102 Z1979 102),Z5813,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2677,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z396,Z3878,Z396,Z396⟩,⟨(R u87 Z1194 87),(R Z5067 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2095,(R Z6594 u30 30),Z2095,Z2095⟩,⟨Z2853,Z7506,Z2853,Z2853⟩⟩,⟨⟨Z610,(R (R Z4262 u26 26) u90 90),Z610,Z610⟩,⟨(R u124 Z1457 124),Z5220,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2307 45),(R Z6919 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3117 45),(R Z7769 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3202,(R (R Z7816 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4448 u26 26) u90 90),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u93 Z1549 93),Z5301,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 Z2332 45),Z6969,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z172,Z3465,Z172,Z172⟩,⟨Z993,(R Z4763 u78 78),Z993,Z993⟩,⟨Z1807,(R (R Z5616 u26 26) u90 90),Z1807,Z1807⟩,⟨(R u113 Z2552 113),(R Z7259 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3724,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1114,Z4951,Z1114,Z1114⟩,⟨Z2018,(R Z6066 u30 30),Z2018,Z2018⟩,⟨(R Z2759 u38 38),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z477,Z4048,Z477,Z477⟩,⟨(R Z1224 u23 23),(R (R (R Z5120 u26 26) u78 78) u90 90),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u43 Z2212 43),Z6745,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2891 u128 128),Z7572,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3261 u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z773,Z4556,Z773,Z773⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5373,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7012,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z190,Z3525,Z190,Z190⟩,⟨Z1009,Z4808,Z1009,Z1009⟩,⟨Z1862,(R (R Z5643 u26 26) u90 90),Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,Z3795,Z357,Z357⟩,⟨Z1139,(R (R Z4990 u26 26) u90 90),Z1139,Z1139⟩,⟨Z2057,(R (R Z6260 u16 16) u30 30),Z2057,Z2057⟩,⟨Z2787,Z7419,Z2787,Z2787⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R (R Z4137 u26 26) u78 78) u90 90),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1240,(R Z5161 u78 78),Z1240,Z1240⟩,⟨(R u107 Z2235 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2983 124),(R (R Z7626 u64 64) u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z826 u78 78),Z4616,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1662,(R (R Z5433 u26 26) u90 90),Z1662,Z1662⟩,⟨(R u49 Z2491 49),(R Z7098 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z249,Z3619,Z249,Z249⟩,⟨Z1031,Z4866,Z1031,Z1031⟩,⟨Z1890,Z5774,Z1890,Z1890⟩,⟨(R u124 Z2659 124),(R Z7327 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z384,Z3830,Z384,Z384⟩,⟨(R u87 Z1182 87),Z5047,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2083,Z6486,Z2083,Z2083⟩,⟨(R u87 Z2831 87),(R Z7456 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z592,(R (R Z4202 u26 26) u90 90),Z592,Z592⟩,⟨(R u27 Z1373 27),(R Z5189 u78 78),(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6852 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3087 124),(R (R Z7672 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3399,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z922,Z4732,Z922,Z922⟩,⟨Z1745,Z5480,Z1745,Z1745⟩,⟨(R u113 Z2517 113),(R Z7175 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3686,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z4917 u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u102 Z1984 102),Z5842,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u49 Z2694 49),(R (R Z7353 u16 16) u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z400,Z3883,Z400,Z400⟩,⟨(R u87 Z1198 87),(R Z5072 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2864 u64 64),(R Z7522 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z614,Z4292,Z614,Z614⟩,⟨(R u93 Z1493 93),(R (R Z5240 u26 26) u90 90),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2311 45),(R Z6925 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3139 109),(R Z7777 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3207 u128 128),(R (R Z7839 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),(R (R Z4452 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1572,Z5306,Z1572,Z1572⟩,⟨(R u45 Z2339 45),Z6976,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z176,Z3491,Z176,Z176⟩,⟨Z997,(R (R Z4771 u26 26) u90 90),Z997,Z997⟩,⟨(R u107 Z1827 107),(R (R Z5621 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3760,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1125,Z4959,Z1125,Z1125⟩,⟨Z2028,(R Z6134 u30 30),Z2028,Z2028⟩,⟨(R u102 Z2768 102),(R Z7388 u16 16),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4070 u26 26) u90 90),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u87 Z1228 87),(R (R (R Z5125 u26 26) u78 78) u90 90),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2222 43),(R Z6766 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),Z7591,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3319,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z808,Z4570,Z808,Z808⟩,⟨Z1630,Z5378,Z1630,Z1630⟩,⟨(R Z2456 u64 64),(R (R Z7026 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z194,Z3547,Z194,Z194⟩,⟨Z1019,(R (R Z4828 u26 26) u90 90),Z1019,Z1019⟩,⟨Z1875,(R (R Z5649 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u113 Z2616 113),(R Z7310 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z365,Z3811,Z365,Z365⟩,⟨Z1143,Z5019,Z1143,Z1143⟩,⟨Z2067,(R Z6278 u16 16),Z2067,Z2067⟩,⟨Z2804,Z7426,Z2804,Z2804⟩⟩,⟨⟨(R u107 Z547 107),(R Z4152 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1245,(R Z5173 u78 78),Z1245,Z1245⟩,⟨(R u107 Z2239 107),(R (R Z6805 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2999,(R (R Z7642 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3375,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4680,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1672,(R (R Z5438 u26 26) u90 90),Z1672,Z1672⟩,⟨(R u49 Z2503 49),(R Z7138 u30 30),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z261,Z3635,Z261,Z261⟩,⟨Z1035,Z4894,Z1035,Z1035⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5779,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2664,(R Z7333 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z388,Z3854,Z388,Z388⟩,⟨(R u87 Z1186 87),Z5053,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u102 Z2087 102),(R (R Z6530 u64 64) u128 128),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2840,Z7464,Z2840,Z2840⟩⟩,⟨⟨Z597,Z4232,Z597,Z597⟩,⟨(R u27 Z1385 27),Z5199,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2275 107),(R (R Z6880 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7687 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨Z146,Z3434,Z146,Z146⟩,⟨(R Z933 u90 90),Z4742,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1755,Z5494,Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R Z7183 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z302,Z3696,Z302,Z302⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4922,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u102 Z1988 102),Z5855,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u113 Z2713 113),(R Z7358 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z405,Z3976,Z405,Z405⟩,⟨Z1212,(R Z5081 u78 78),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6694,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2869,(R Z7531 u30 30),Z2869,Z2869⟩⟩,⟨⟨Z618,(R (R Z4318 u26 26) u90 90),Z618,Z618⟩,⟨(R u93 Z1501 93),(R (R Z5245 u26 26) u90 90),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7782 u30 30),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3211,(R (R Z7852 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z750,(R (R Z4462 u26 26) u90 90),Z750,Z750⟩,⟨(R u27 Z1591 27),(R (R Z5314 u26 26) u90 90),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7002 u30 30),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨Z180,Z3500,Z180,Z180⟩,⟨Z1001,(R (R Z4786 u26 26) u90 90),Z1001,Z1001⟩,⟨Z1841,(R (R Z5633 u26 26) u90 90),Z1841,Z1841⟩,⟨(R u49 Z2576 49),(R Z7295 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z341,Z3764,Z341,Z341⟩,⟨Z1131,Z4965,Z1131,Z1131⟩,⟨Z2044,(R Z6198 u30 30),Z2044,Z2044⟩,⟨Z2773,Z7399,Z2773,Z2773⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4100,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u87 Z1232 87),(R Z5151 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2226 107),(R Z6774 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2946,(R Z7600 u30 30),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3325,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z812,Z4575,Z812,Z812⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5399,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7036 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z207 1),Z3575,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1023,(R (R Z4833 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1882,Z5756,Z1882,Z1882⟩,⟨Z2640,(R Z7316 u16 16),Z2640,Z2640⟩⟩,⟨⟨(R Z375 u16 16),Z3818,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1147,Z5028,Z1147,Z1147⟩,⟨(R Z2072 u38 38),(R Z6314 u30 30),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R u87 Z2817 87),(R (R Z7433 u64 64) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z565,(R Z4172 u78 78),Z565,Z565⟩,⟨Z1254,(R Z5178 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2243 43),Z6824,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7653 u30 30),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3384,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4706,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1676 u128 128),Z5467,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2508 113),(R Z7142 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3642,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1040,Z4903,Z1040,Z1040⟩,⟨(R u102 Z1972 102),Z5788,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u124 Z2671 124),(R Z7337 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z392,Z3873,Z392,Z392⟩,⟨(R u87 Z1190 87),(R (R (R Z5060 u26 26) u78 78) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u102 Z2091 102),(R Z6580 u30 30),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2846,(R (R Z7488 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z605,Z4240,Z605,Z605⟩,⟨(R u27 Z1421 27),Z5213,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 Z2299 45),(R Z6908 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7738 u30 30),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3452,Z160,Z160⟩,⟨(R u87 Z968 87),Z4750,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u102 Z1770 102),Z5501,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2528 49),(R Z7193 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z309,Z3712,Z309,Z309⟩,⟨Z1098,Z4932,Z1098,Z1098⟩,⟨(R u102 Z1992 102),Z5862,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u113 Z2720 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3992,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1216,(R Z5087 u78 78),Z1216,Z1216⟩,⟨Z2177,Z6716,Z2177,Z2177⟩,⟨Z2878,(R Z7536 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u45 Z631 45),Z4348,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1510 93),Z5272,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2322 109),Z6938,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3179 u64 64),(R Z7787 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3189,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4432 u26 26) u90 90),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1517 93),Z5296,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2327 109),Z6959,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z165,Z3462,Z165,Z165⟩,⟨Z990,(R Z4758 u78 78),Z990,Z990⟩,⟨Z1784,(R (R Z5612 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2549 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3719,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1107,Z4942,Z1107,Z1107⟩,⟨Z2006,(R Z5994 u30 30),Z2006,Z2006⟩,⟨Z2749,(R (R Z7368 u16 16) u30 30),Z2749,Z2749⟩⟩,⟨⟨Z466,Z4034,Z466,Z466⟩,⟨Z1221,(R Z5101 u78 78),Z1221,Z1221⟩,⟨Z2204,(R (R Z6730 u64 64) u128 128),Z2204,Z2204⟩,⟨(R Z2888 u128 128),(R (R Z7563 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3237,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z758,(R (R Z4467 u26 26) u90 90),Z758,Z758⟩,⟨(R u87 Z1607 87),(R (R Z5348 u26 26) u90 90),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7007 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z187,Z3519,Z187,Z187⟩,⟨Z1006,Z4804,Z1006,Z1006⟩,⟨Z1856,(R (R Z5639 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u49 Z2591 49),(R Z7301 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z353,Z3774,Z353,Z353⟩,⟨Z1136,(R (R Z4986 u26 26) u90 90),Z1136,Z1136⟩,⟨Z2054,(R Z6236 u16 16),Z2054,Z2054⟩,⟨(R u102 Z2779 102),(R (R Z7410 u64 64) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4120,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u87 Z1237 87),(R Z5158 u78 78),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2232 107),(R Z6784 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2971 u26 26),Z7606,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z823,Z4600,Z823,Z823⟩,⟨Z1656,Z5411,Z1656,Z1656⟩,⟨(R Z2485 u128 128),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u65 Z237 65),Z3616,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1028,Z4861,Z1028,Z1028⟩,⟨Z1887,Z5769,Z1887,Z1887⟩,⟨(R Z2652 u60 60),(R Z7322 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z381,Z3827,Z381,Z381⟩,⟨(R u87 Z1179 87),Z5042,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2080,(R (R Z6448 u64 64) u128 128),Z2080,Z2080⟩,⟨(R u87 Z2822 87),(R Z7453 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z588 u16 16),Z4192,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1366 27),(R Z5185 u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u43 Z2251 43),(R Z6849 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3037 107),(R Z7658 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3393,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z907 u26 26),Z4716,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5476,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3680,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1065 u23 23),(R Z4912 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u102 Z1981 102),Z5838,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2681,(R Z7348 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z397,Z3880,Z397,Z397⟩,⟨(R u87 Z1195 87),(R Z5068 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2100,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2100,Z2100⟩,⟨Z2856,Z7507,Z2856,Z2856⟩⟩,⟨⟨Z611,Z4274,Z611,Z611⟩,⟨(R u124 Z1458 124),Z5221,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2308 45),(R Z6920 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3119 45),(R Z7773 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3203,(R (R Z7829 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4449 u26 26) u90 90),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u93 Z1554 93),Z5302,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2333 45),(R (R Z6970 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z173,Z3467,Z173,Z173⟩,⟨Z994,(R Z4764 u78 78),Z994,Z994⟩,⟨(R u107 Z1815 107),(R (R Z5618 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),(R Z7261 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z331,Z3756,Z331,Z331⟩,⟨(R Z1117 u30 30),(R (R Z4953 u26 26) u90 90),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2020,Z6074,Z2020,Z2020⟩,⟨Z2762,(R Z7379 u16 16),Z2762,Z2762⟩⟩,⟨⟨Z489,(R Z4052 u78 78),Z489,Z489⟩,⟨(R Z1225 u23 23),(R (R (R Z5121 u26 26) u78 78) u90 90),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u43 Z2213 43),(R Z6748 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2892 u128 128),Z7574,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3262 u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z774,Z4562,Z774,Z774⟩,⟨(R u93 Z1614 93),Z5375,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7015 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z191,Z3528,Z191,Z191⟩,⟨Z1016,Z4809,Z1016,Z1016⟩,⟨Z1863,(R (R Z5645 u26 26) u90 90),Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R Z7307 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z359,Z3799,Z359,Z359⟩,⟨Z1140,Z5012,Z1140,Z1140⟩,⟨Z2058,(R Z6266 u16 16),Z2058,Z2058⟩,⟨Z2792,(R (R Z7422 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R (R Z4138 u26 26) u78 78) u90 90),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1241,(R Z5163 u78 78),Z1241,Z1241⟩,⟨(R u107 Z2236 107),Z6794,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2984 124),(R (R Z7629 u64 64) u128 128),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z827 u78 78),Z4620,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1663,(R (R Z5434 u26 26) u90 90),Z1663,Z1663⟩,⟨(R u49 Z2495 49),(R Z7109 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z250,Z3620,Z250,Z250⟩,⟨Z1032,Z4867,Z1032,Z1032⟩,⟨(R u45 Z1904 45),Z5775,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2660,(R Z7328 u16 16),Z2660,Z2660⟩⟩,⟨⟨Z385,Z3831,Z385,Z385⟩,⟨(R u87 Z1183 87),Z5049,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2084,(R (R Z6490 u64 64) u128 128),Z2084,Z2084⟩,⟨(R u87 Z2832 87),(R Z7457 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z593,(R (R Z4204 u26 26) u90 90),Z593,Z593⟩,⟨(R u27 Z1377 27),(R Z5192 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u107 Z2272 107),(R Z6853 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3092 124),(R (R Z7677 u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3403,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z930 u90 90),(R Z4733 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1746,Z5488,Z1746,Z1746⟩,⟨(R u113 Z2518 113),(R Z7178 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3688,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u87 Z1071 87),(R Z4919 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u102 Z1985 102),Z5846,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u49 Z2700 49),(R Z7354 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z402,Z3884,Z402,Z402⟩,⟨(R u87 Z1199 87),(R (R (R Z5075 u26 26) u78 78) u90 90),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6626 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2865 u64 64),Z7525,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z615,Z4300,Z615,Z615⟩,⟨(R u93 Z1495 93),(R (R Z5241 u26 26) u90 90),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),(R Z6927 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7778 u30 30),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3208 u128 128),(R (R Z7841 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),(R (R Z4454 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1578 27),Z5308,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2356 109),Z6978,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z177,Z3495,Z177,Z177⟩,⟨Z998,Z4774,Z998,Z998⟩,⟨(R u107 Z1828 107),(R (R Z5623 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z335,Z3761,Z335,Z335⟩,⟨Z1126,Z4960,Z1126,Z1126⟩,⟨Z2032,(R Z6170 u16 16),Z2032,Z2032⟩,⟨(R u102 Z2770 102),(R Z7390 u16 16),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4072 u26 26) u90 90),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u87 Z1229 87),(R (R (R Z5126 u26 26) u78 78) u90 90),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2223 43),(R Z6767 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2934 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3321,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z809,Z4572,Z809,Z809⟩,⟨(R (R Z1646 u16 16) u30 30),Z5380,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R Z2457 u16 16),(R (R Z7030 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3550,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1020,(R (R Z4829 u26 26) u90 90),Z1020,Z1020⟩,⟨Z1876,(R (R Z5652 u26 26) u90 90),Z1876,Z1876⟩,⟨(R u113 Z2617 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,Z3813,Z366,Z366⟩,⟨Z1144,Z5022,Z1144,Z1144⟩,⟨Z2068,(R Z6284 u16 16),Z2068,Z2068⟩,⟨(R Z2809 u23 23),Z7428,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4156 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1246,(R Z5174 u78 78),Z1246,Z1246⟩,⟨(R u107 Z2240 107),Z6808,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3011 43),Z7646,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3378,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4688,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1673 u128 128),(R (R Z5439 u26 26) u90 90),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2505 49),(R Z7139 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z268,Z3637,Z268,Z268⟩,⟨Z1036,Z4896,Z1036,Z1036⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5781,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u124 Z2665 124),(R (R Z7334 u16 16) u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z389,Z3861,Z389,Z389⟩,⟨(R u87 Z1187 87),Z5056,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u102 Z2088 102),(R Z6534 u30 30),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2841,(R (R Z7473 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z599,Z4234,Z599,Z599⟩,⟨Z1413,Z5204,Z1413,Z1413⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6882 u64 64) u128 128),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R (R Z7704 u30 30) u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨Z152,Z3436,Z152,Z152⟩,⟨(R Z934 u90 90),Z4744,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1756 u38 38),Z5495,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2525 49),(R Z7184 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z304,Z3707,Z304,Z304⟩,⟨(R u93 (R u87 Z1083 87) 93),(R (R Z4924 u26 26) u90 90),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u102 Z1989 102),Z5856,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u113 Z2714 113),(R Z7359 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,(R Z3980 u78 78),Z406,Z406⟩,⟨Z1213,(R Z5083 u78 78),Z1213,Z1213⟩,⟨Z2155,(R (R Z6705 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2870,(R Z7532 u30 30),Z2870,Z2870⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4320 u26 26) u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1506 93),(R (R Z5246 u26 26) u90 90),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2319 109),Z6933,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7783 u30 30),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3232 u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z751,(R (R Z4463 u26 26) u90 90),Z751,Z751⟩,⟨(R u93 (R u87 Z1600 87) 93),(R (R Z5342 u26 26) u90 90),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u109 Z2361 109),(R Z7003 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z183,Z3501,Z183,Z183⟩,⟨Z1002,Z4789,Z1002,Z1002⟩,⟨Z1849,(R (R Z5634 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R Z7296 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3765,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1132,(R (R Z4981 u26 26) u90 90),Z1132,Z1132⟩,⟨Z2046,Z6206,Z2046,Z2046⟩,⟨(R u102 Z2774 102),Z7401,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,⟨(R u87 Z1233 87),(R Z5152 u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2227 107),(R Z6775 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2952,(R Z7601 u30 30),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3327,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z813,Z4576,Z813,Z813⟩,⟨(R (R Z1650 u16 16) u64 64),Z5401,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2479,Z7050,Z2479,Z2479⟩⟩,⟨⟨(R u65 Z221 65),Z3581,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1024,(R (R Z4834 u26 26) u90 90),Z1024,Z1024⟩,⟨Z1883,Z5757,Z1883,Z1883⟩,⟨Z2647,(R Z7317 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R Z377 u16 16),Z3821,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1175 87),Z5036,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u102 Z2076 102),(R (R Z6348 u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2818,(R Z7444 u30 30),Z2818,Z2818⟩⟩,⟨⟨Z579,(R Z4176 u78 78),Z579,Z579⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5179 u78 78),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u43 Z2244 43),(R (R Z6828 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R Z7654 u30 30),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3385,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4707,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1677 u128 128),Z5468,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2509 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3651,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1041,(R Z4904 u78 78),Z1041,Z1041⟩,⟨(R u102 Z1973 102),Z5801,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u124 Z2672 124),(R Z7338 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z393,Z3874,Z393,Z393⟩,⟨(R u87 Z1191 87),(R Z5063 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2092,(R Z6582 u30 30),Z2092,Z2092⟩,⟨Z2847,(R Z7492 u30 30),Z2847,Z2847⟩⟩,⟨⟨Z606,Z4246,Z606,Z606⟩,⟨Z1430,Z5215,Z1430,Z1430⟩,⟨(R u45 Z2300 45),(R (R Z6916 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R (R Z7740 u30 30) u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨Z161,Z3454,Z161,Z161⟩,⟨(R u87 Z969 87),(R Z4751 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1772,Z5502,Z1772,Z1772⟩,⟨(R u49 Z2529 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z315,Z3713,Z315,Z315⟩,⟨Z1099,Z4933,Z1099,Z1099⟩,⟨(R u102 Z1993 102),Z5864,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u113 Z2726 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3998 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1217,(R (R (R Z5089 u26 26) u78 78) u90 90),Z1217,Z1217⟩,⟨Z2178,Z6717,Z2178,Z2178⟩,⟨Z2879,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u109 Z657 109),Z4366,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1513 93),Z5275,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2323 109),Z6939,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7788 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3191,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4442 u26 26) u90 90),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u93 Z1518 93),Z5298,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2328 109),(R Z6962 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z166,Z3463,Z166,Z166⟩,⟨Z991,(R Z4759 u78 78),Z991,Z991⟩,⟨(R u43 Z1789 43),(R (R Z5613 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3721,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1108,Z4948,Z1108,Z1108⟩,⟨Z2009,(R (R Z6025 u64 64) u128 128),Z2009,Z2009⟩,⟨Z2752,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2752,Z2752⟩⟩,⟨⟨Z470,Z4036,Z470,Z470⟩,⟨(R Z1222 u23 23),(R (R (R Z5117 u26 26) u78 78) u90 90),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2205,(R Z6732 u16 16),Z2205,Z2205⟩,⟨Z2889,Z7568,Z2889,Z2889⟩⟩⟩,⟨⟨⟨Z35,(R Z3258 u128 128),Z35,Z35⟩,⟨Z761,(R (R Z4468 u26 26) u90 90),Z761,Z761⟩,⟨Z1608,(R (R Z5350 u26 26) u90 90),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z188,Z3521,Z188,Z188⟩,⟨Z1007,Z4806,Z1007,Z1007⟩,⟨Z1858,(R (R Z5641 u26 26) u90 90),Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R Z7303 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,Z3793,Z354,Z354⟩,⟨Z1137,(R (R Z4987 u26 26) u90 90),Z1137,Z1137⟩,⟨Z2055,(R Z6246 u16 16),Z2055,Z2055⟩,⟨(R u102 Z2780 102),Z7411,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4124 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1238,(R Z5159 u78 78),Z1238,Z1238⟩,⟨(R u107 Z2233 107),Z6786,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z2973 124),(R (R Z7617 u64 64) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3352,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z824 u78 78),Z4606,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1657,Z5414,Z1657,Z1657⟩,⟨(R Z2486 u128 128),(R Z7073 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z244,Z3617,Z244,Z244⟩,⟨Z1029,Z4863,Z1029,Z1029⟩,⟨Z1888,Z5770,Z1888,Z1888⟩,⟨(R Z2653 u60 60),(R (R Z7323 u16 16) u30 30),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z382,Z3828,Z382,Z382⟩,⟨(R u87 Z1180 87),Z5045,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2081,(R Z6458 u30 30),Z2081,Z2081⟩,⟨(R u87 Z2823 87),(R Z7454 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z590 u16 16),Z4194,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1367 27),(R Z5186 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u107 Z2269 107),(R Z6850 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3042 107),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3394,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z908 u26 26),Z4718,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5477,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7173 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z285,Z3683,Z285,Z285⟩,⟨(R Z1067 u29 29),(R Z4914 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u102 Z1982 102),Z5839,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u49 Z2682 49),(R Z7349 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z398,Z3881,Z398,Z398⟩,⟨(R u87 Z1196 87),(R Z5069 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2859,(R (R Z7511 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z612,Z4280,Z612,Z612⟩,⟨(R u124 Z1459 124),(R (R Z5237 u26 26) u90 90),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2309 45),(R Z6922 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3134 109),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3205 u128 128),(R (R Z7831 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4450 u26 26) u90 90),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1560,Z5303,Z1560,Z1560⟩,⟨(R u45 Z2335 45),(R Z6973 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z174,Z3488,Z174,Z174⟩,⟨Z995,(R Z4766 u78 78),Z995,Z995⟩,⟨(R u107 Z1818 107),(R (R Z5619 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3758,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1122,Z4956,Z1122,Z1122⟩,⟨Z2021,Z6076,Z2021,Z2021⟩,⟨(R u102 Z2763 102),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z500,Z4062,Z500,Z500⟩,⟨(R Z1226 u23 23),(R (R (R Z5122 u26 26) u78 78) u90 90),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2214 43),(R Z6764 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2893,(R (R Z7577 u64 64) u128 128),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3263,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z775,Z4566,Z775,Z775⟩,⟨(R u87 Z1618 87),Z5376,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7016,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z192,Z3545,Z192,Z192⟩,⟨Z1017,Z4811,Z1017,Z1017⟩,⟨Z1866,(R (R Z5646 u26 26) u90 90),Z1866,Z1866⟩,⟨(R u113 Z2613 113),(R Z7308 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,Z3800,Z360,Z360⟩,⟨Z1141,Z5015,Z1141,Z1141⟩,⟨Z2059,(R Z6269 u16 16),Z2059,Z2059⟩,⟨Z2795,Z7424,Z2795,Z2795⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4139 u26 26) u78 78) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1242,(R Z5164 u78 78),Z1242,Z1242⟩,⟨(R u107 Z2237 107),(R Z6797 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2986 124),(R (R Z7631 u64 64) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z828,Z4658,Z828,Z828⟩,⟨Z1665,(R (R Z5436 u26 26) u90 90),Z1665,Z1665⟩,⟨(R u49 Z2496 49),(R Z7128 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z255,Z3632,Z255,Z255⟩,⟨Z1033,Z4874,Z1033,Z1033⟩,⟨(R u45 Z1905 45),Z5777,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u124 Z2662 124),(R Z7330 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z386,Z3842,Z386,Z386⟩,⟨(R u87 Z1184 87),Z5050,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2085,(R (R Z6492 u64 64) u128 128),Z2085,Z2085⟩,⟨(R u87 Z2833 87),(R Z7458 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z594,Z4216,Z594,Z594⟩,⟨(R u27 Z1383 27),(R (R Z5195 u26 26) u90 90),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u107 Z2273 107),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3093 124),(R (R Z7681 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨Z139,Z3432,Z139,Z139⟩,⟨(R Z931 u90 90),Z4734,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1753 u38 38),Z5490,(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u113 Z2520 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3691,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1072 87),(R Z4920 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u102 Z1986 102),Z5849,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u113 Z2708 113),(R Z7356 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z403,Z3885,Z403,Z403⟩,⟨(R u87 Z1200 87),(R Z5078 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6638,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2866 u64 64),Z7526,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z616,Z4306,Z616,Z616⟩,⟨(R u93 Z1496 93),(R (R Z5242 u26 26) u90 90),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),(R Z6928 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3143 109),(R Z7779 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3209,(R (R Z7847 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z748 u16 16),(R (R Z4456 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u27 Z1579 27),Z5309,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6981 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z178,Z3496,Z178,Z178⟩,⟨Z999,Z4782,Z999,Z999⟩,⟨Z1833,(R (R Z5624 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R Z7293 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3762,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1127,Z4961,Z1127,Z1127⟩,⟨Z2041,(R Z6172 u16 16),Z2041,Z2041⟩,⟨Z2771,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R Z509 u90 90),Z4084,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u87 Z1230 87),(R Z5148 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u43 Z2224 43),(R (R Z6770 u16 16) u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2937 113),(R Z7598 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z810,Z4573,Z810,Z810⟩,⟨(R (R Z1647 u30 30) u64 64),Z5381,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7033 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3551,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1021,(R (R Z4831 u26 26) u90 90),Z1021,Z1021⟩,⟨Z1877,Z5754,Z1877,Z1877⟩,⟨Z2626,(R Z7314 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z369,Z3816,Z369,Z369⟩,⟨Z1145,Z5023,Z1145,Z1145⟩,⟨Z2069,(R Z6286 u16 16),Z2069,Z2069⟩,⟨(R Z2810 u23 23),Z7429,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4166 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1247,(R Z5176 u78 78),Z1247,Z1247⟩,⟨(R u107 Z2241 107),(R Z6809 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 (R u27 Z3015 27) 43),Z7647,(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3380,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4704,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1674 u128 128),(R (R Z5441 u26 26) u90 90),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2506 113),(R Z7140 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3639,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1037,Z4897,Z1037,Z1037⟩,⟨(R u109 Z1931 109),Z5782,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2669 124),(R Z7335 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z390,Z3866,Z390,Z390⟩,⟨(R u87 Z1188 87),(R Z5057 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u102 Z2089 102),(R Z6574 u30 30),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2843,(R (R Z7478 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z602,Z4236,Z602,Z602⟩,⟨(R u27 Z1418 27),Z5206,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2277 107),(R Z6892 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7734 u30 30),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3439,Z158,Z158⟩,⟨Z936,Z4747,Z936,Z936⟩,⟨(R u102 Z1768 102),Z5497,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2526 49),(R Z7185 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z305,Z3708,Z305,Z305⟩,⟨Z1095,Z4928,Z1095,Z1095⟩,⟨(R u102 Z1990 102),Z5858,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u113 Z2718 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3984,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1214,(R Z5084 u78 78),Z1214,Z1214⟩,⟨Z2175,(R (R Z6710 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2872,(R Z7533 u30 30),Z2872,Z2872⟩⟩,⟨⟨(R u45 Z625 45),Z4333,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1507 93),Z5268,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2320 109),Z6934,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7784 u30 30),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3234 u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z752,(R (R Z4464 u26 26) u90 90),Z752,Z752⟩,⟨(R u93 Z1601 93),(R (R Z5345 u26 26) u90 90),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7004 u30 30),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩⟩,⟨⟨Z184,Z3505,Z184,Z184⟩,⟨Z1003,Z4795,Z1003,Z1003⟩,⟨Z1850,(R (R Z5636 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u49 Z2587 49),(R Z7297 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3767,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1133,(R (R Z4982 u26 26) u90 90),Z1133,Z1133⟩,⟨Z2047,Z6218,Z2047,Z2047⟩,⟨Z2775,(R Z7402 u30 30),Z2775,Z2775⟩⟩,⟨⟨(R u43 Z516 43),Z4108,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u87 Z1234 87),(R Z5153 u78 78),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2228 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2963,(R Z7602 u30 30),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z820,Z4582,Z820,Z820⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5402,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2482 u128 128),(R Z7053 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z225 65),Z3613,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1025,(R (R Z4836 u26 26) u90 90),Z1025,Z1025⟩,⟨Z1884,Z5759,Z1884,Z1884⟩,⟨(R Z2649 u60 60),(R Z7318 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z378 u16 16),Z3823,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1176 87),Z5037,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u102 Z2077 102),(R Z6366 u30 30),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2819,Z7447,Z2819,Z2819⟩⟩,⟨⟨Z585,(R Z4182 u78 78),Z585,Z585⟩,⟨(R u27 Z1361 27),(R Z5181 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u43 Z2246 43),(R Z6839 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7655 u30 30),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3388,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4708,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5472,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3652,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1042,(R Z4905 u78 78),Z1042,Z1042⟩,⟨(R u102 Z1975 102),Z5805,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2673,(R Z7339 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z394,Z3875,Z394,Z394⟩,⟨(R u87 Z1192 87),(R Z5064 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2093,(R Z6586 u30 30),Z2093,Z2093⟩,⟨Z2850,Z7502,Z2850,Z2850⟩⟩,⟨⟨Z608,Z4248,Z608,Z608⟩,⟨(R (R Z1439 u26 26) u60 60),Z5216,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u45 Z2301 45),(R Z6917 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,(R (R Z7747 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z162,Z3456,Z162,Z162⟩,⟨(R u87 Z981 87),(R Z4752 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u102 Z1774 102),(R (R Z5608 u26 26) u90 90),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2530 49),(R Z7218 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z318,Z3715,Z318,Z318⟩,⟨Z1101,Z4935,Z1101,Z1101⟩,⟨(R u102 Z1994 102),Z5865,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2731,(R (R Z7365 u16 16) u30 30),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4000 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1218,(R Z5093 u78 78),Z1218,Z1218⟩,⟨Z2201,Z6721,Z2201,Z2201⟩,⟨Z2882,(R (R Z7551 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4429 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1514 93),Z5279,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2324 109),Z6942,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7790 u30 30) u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34067 ok34067)
