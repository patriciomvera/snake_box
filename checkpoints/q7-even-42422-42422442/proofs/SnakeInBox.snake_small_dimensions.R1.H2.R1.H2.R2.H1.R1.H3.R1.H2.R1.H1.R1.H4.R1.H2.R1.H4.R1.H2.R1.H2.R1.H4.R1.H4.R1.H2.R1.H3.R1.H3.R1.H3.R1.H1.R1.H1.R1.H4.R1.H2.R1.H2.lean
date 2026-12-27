import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s36838 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002305) (lf 1071971067906097212) (lf 57349)) (node (lf 88859811084653856798556166) (lf 878307492667850806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 783713203023888414) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 1004393985898496014) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499207) (lf 3359035) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906218155) (lf 1144046259834699888) (lf 15906218155) (lf 15906218155)) (node (lf 12249124497688531386436) (lf 9371846801737359360040) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7181262891) (lf 1004407182454145074) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600842271574581174410) (lf 3309933) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 32439284424723) (lf 79172891050000) (lf 32439284424723) (lf 32439284424723)) (node (lf 1080978823360086160) (lf 1135007169977466934) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 140203907735727) (lf 801715504489578504) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3959644179) (lf 900827138058944536) (lf 3959644179) (lf 3959644179)) (node (lf 11658900736126696767532) (lf 9371765728147973521432) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1007691) (lf 9298113881832055013440) (lf 1007691) (lf 1007691)) (node (lf 16577880247) (lf 8707745998485074772004) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597579) (lf 3178761) (lf 9003056057440805912656) (lf 1597579)) (node (lf 57727112241189) (lf 900825489529700416) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 7822284265248361283614) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 950352989795991572) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767399556) (lf 3424585) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026049810471) (lf 684626316250775568) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523139599) (lf 7084333445201925619756) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727060930605) (lf 134154579509308) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114358941237384) (lf 3473785) (lf 114358941237384) (lf 114358941237384)) (node (lf 2007189) (lf 711652312061558808) (lf 2007189) (lf 2007189)) (node (lf 8117540287063797563540) (lf 1135007169977778230) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913489) (lf 1153035862943596552) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8191210140077751713934) (lf 878297595452440606) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705583) (lf 8855301930079440338968) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056347) (lf 954873078608461896) (lf 2056347) (lf 2056347)) (node (lf 8523833459) (lf 1044926379994873894) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1351813) (lf 3440927) (lf 1351813) (lf 1351813)) (node (lf 128104447385737) (lf 107215269593152) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 1134993975838244894) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 1062965521542905892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758734469) (lf 3539285) (lf 13758734469) (lf 13758734469)) (node (lf 855780147877691534) (lf 756683908678221840) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412365) (lf 9371810775139363586092) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823917) (lf 1071972723750453328) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108257235077) (lf 3539327) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322675) (lf 9371702677753190219800) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827033) (lf 113256140750906) (lf 1827033) (lf 1827033)) (node (lf 141303419314385) (lf 738671706776043540) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 794689) (lf 864783498371137576) (lf 794689) (lf 794689)) (node (lf 864796144030826654) (lf 7822347312344609701912) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 138553297895628) (lf 1144027563506270286) (lf 138553297895628) (lf 138553297895628)) (node (lf 14020088509751603462204) (lf 140748897353770) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 11208417415) (lf 3326251) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 1144026468625399884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 819747497601056808) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 1098994318696153126) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 96216999387275) (lf 3514795) (lf 96216999387275) (lf 96216999387275)) (node (lf 3020234769) (lf 7379562399781945344016) (lf 3020234769) (lf 3020234769)) (node (lf 62128917192721) (lf 7822284274044454305838) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856700463) (lf 6272631650169745866760) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10671546503) (lf 734173610880778264) (lf 10671546503) (lf 10671546503)) (node (lf 33539064487979) (lf 7084333434206809341976) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901717) (lf 9371846814931498893376) (lf 8120901717) (lf 8120901717)) (node (lf 66528306045013) (lf 8707610890496253411364) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 88255274378863047984037892) (lf 1080958476085649452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 1134990677303558168) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1004393985495842824) (lf 1990885) (lf 1990885)) (node (lf 14093884494345342271550) (lf 1153035865762168882) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157564759124345024) (lf 140753058463804) (lf 77978150488493595035746308)) (node (lf 127004935774343) (lf 107214598307894) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172895966150788) (lf 7084369466302363254814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 116008006680590) (lf 7315693605) (lf 7315693605))) (node (node (lf 92918464454789) (lf 3522875) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154468903) (lf 6198790635077291409424) (lf 3154468903) (lf 3154468903)) (node (lf 13758980293) (lf 8855364989270316662824) (lf 13758980293) (lf 13758980293)) (node (lf 15906726091) (lf 116011227922492) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973577) (lf 3285391) (lf 1140973577) (lf 1140973577)) (node (lf 11289920815357025861650) (lf 6198817661073102192664) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 679955) (lf 7822284278442500816950) (lf 679955) (lf 679955)) (node (lf 140203773452495) (lf 936823494652952584) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 499739) (lf 954870333587488792) (lf 499739) (lf 499739)) (node (lf 35738356244511) (lf 927825091356999704) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 1135012667535917120) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365750) (lf 8707908128071660404772) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1089541) (lf 3326217) (lf 8781713156148537688168) (lf 1089541)) (node (lf 2751766537) (lf 927847087293972544) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874309) (lf 9298023791147809767454) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 1044951121959649300) (lf 7986815079) (lf 7986815079))) (node (node (lf 1269899) (lf 3375437) (lf 1269899) (lf 1269899)) (node (lf 34637770711055) (lf 6420178585559972954128) (lf 34637770711055) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 864785690750566444) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623630630956) (lf 17181696060) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 6420223625954293252120) (lf 34638307680295) (lf 34638307680295)) (node (lf 729171) (lf 918839882200645690) (lf 729171) (lf 729171)) (node (lf 7584194641) (lf 7010510423617259749390) (lf 7584194641) (lf 7584194641))) (node (node (lf 794655) (lf 864777994370547742) (lf 794655) (lf 794655)) (node (lf 69823216672799) (lf 7527172385566955733016) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 9372081006510169096264) (lf 6510321741) (lf 6510321741)) (node (lf 8255266875) (lf 8781505954281794551846) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1105927) (lf 3227941) (lf 1105927) (lf 1105927)) (node (lf 32438747504683) (lf 1144021520621748288) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906181) (lf 9372080983420424912926) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500754985) (lf 140752454975524) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112161729937546) (lf 3490135) (lf 112161729937546) (lf 112161729937546)) (node (lf 1071961176664227982) (lf 7084324422609508073488) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843434569) (lf 954857685445673004) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127590605) (lf 140753059438696) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 878297594512916496) (lf 1237015) (lf 1237015)) (node (lf 1499305) (lf 7084324427007554584600) (lf 1499305) (lf 1499305)) (node (lf 1728711) (lf 8053850170) (lf 1728711) (lf 1728711)) (node (lf 1153054011731804368) (lf 8707628896098669903892) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 6510092305) (lf 92369916264488) (lf 6510092305) (lf 6510092305)) (node (lf 9371810785588483047582) (lf 954846690329395224) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 778271) (lf 1144030862041153620) (lf 778271) (lf 778271)) (node (lf 141304224653533) (lf 1153029268155433002) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 22541666230281) (lf 3309873) (lf 22541666230281) (lf 22541666230281)) (node (lf 3020251173) (lf 1080980471888609364) (lf 3020251173) (lf 3020251173)) (node (lf 99740291179273090748661770) (lf 1080956277062320168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108474212521) (lf 116009885728810) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113809185431687) (lf 3260771) (lf 113809185431687) (lf 113809185431687)) (node (lf 7583670289) (lf 864770299735310352) (lf 7583670289) (lf 7583670289)) (node (lf 132505178595533) (lf 9371810776238875213870) (lf 132505178595533) (lf 132505178595533)) (node (lf 110621361578709332567834702) (lf 8707601867903835865096) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 13745439023113) (lf 774708756306296856) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665770) (lf 8855220865286147522584) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288921) (lf 8855355995265201438784) (lf 6510288921) (lf 6510288921)) (node (lf 16443662549) (lf 8560054952304818077732) (lf 16443662549) (lf 16443662549))) (node (node (lf 125905692598437) (lf 1144008874291871788) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042086981) (lf 7084306415907579953182) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 74772361216008) (lf 1990887) (lf 1990887)) (node (lf 141304358953199) (lf 1044939574134423612) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1335429) (lf 141304157569216) (lf 140753461166140) (lf 1335429)) (node (lf 6715398561535624495238) (lf 109964249595962) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528711) (lf 864777994169171998) (lf 4899528711) (lf 4899528711)) (node (lf 16443580645) (lf 1044957718626762766) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187435657) (lf 3178821) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228243495) (lf 684626312090026000) (lf 4228243495) (lf 4228243495)) (node (lf 14832771277) (lf 92367030583336) (lf 14832771277) (lf 14832771277)) (node (lf 16846250155) (lf 116011630624828) (lf 16846250155) (lf 16846250155))) (node (node (lf 139273) (lf 3482023) (lf 139273) (lf 139273)) (node (lf 1089971177395601554) (lf 711652307900809240) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728659) (lf 9298023804341949300790) (lf 1728659) (lf 1728659)) (node (lf 9372026984762366017710) (lf 140746615652360) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 4228112399) (lf 107212585041944) (lf 4228112399) (lf 4228112399)) (node (lf 69823350956087) (lf 83570937249816) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827019) (lf 9372026958916594040896) (lf 1827019) (lf 1827019)) (node (lf 1693419988264583256) (lf 765703200144965670) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 2483200005) (lf 3424531) (lf 2483200005) (lf 2483200005)) (node (lf 11342766245) (lf 105559559241763) (lf 11342766245) (lf 11342766245)) (node (lf 57729796874249) (lf 900806794946347038) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 1004393987374891044) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 3440975) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971431) (lf 711647912404434960) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967695) (lf 7379562415175108132908) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824881924623227781164) (lf 1062972120357503038) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5704425491) (lf 3506557) (lf 5704425491) (lf 5704425491)) (node (lf 11437512784544503480342) (lf 7379454317788934766616) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 680007) (lf 1080969471201902650) (lf 680007) (lf 680007)) (node (lf 141303419363565) (lf 882783596854083598) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 4362330129) (lf 89620801650718) (lf 4362330129) (lf 4362330129)) (node (lf 140200686117047) (lf 900803496411463704) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369941) (lf 1080976068271931468) (lf 8389369941) (lf 8389369941)) (node (lf 17114816755) (lf 8707664936990316838954) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2617434119) (lf 3211559) (lf 2617434119) (lf 2617434119)) (node (lf 58827831894059) (lf 1080973874818842696) (lf 58827831894059) (lf 58827831894059)) (node (lf 128107132035209) (lf 783718698031890472) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 116009617293350) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863553039) (lf 3490139) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583686701) (lf 7600842263873569800208) (lf 7583686701) (lf 7583686701)) (node (lf 53331750395977) (lf 1144008871808598060) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167084) (lf 140753327874156) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3691241495) (lf 864770297789153296) (lf 3691241495) (lf 3691241495)) (node (lf 12282306713) (lf 7822194189957278826520) (lf 12282306713) (lf 12282306713)) (node (lf 1826967) (lf 1144052852273938490) (lf 1826967) (lf 1826967)) (node (lf 16577880243) (lf 1071938082557100052) (lf 16577880243) (lf 16577880243))) (node (node (lf 417827) (lf 1080971124227833896) (lf 417827) (lf 417827)) (node (lf 4362592317) (lf 9371900836136794882072) (lf 4362592317) (lf 4362592317)) (node (lf 12986944728738600517712) (lf 138546787582048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1153060609606910172) (lf 8707908131370195288106) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 79790579942186610048679940) (lf 3227955) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403964965) (lf 131954482479200) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772278987) (lf 7822284270745919422504) (lf 15772278987) (lf 15772278987)) (node (lf 8855486620552901755048) (lf 950367284923760682) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96217938911371) (lf 3211625) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583834129) (lf 9371810759746200797200) (lf 7583834129) (lf 7583834129)) (node (lf 132505178595473) (lf 927837187193028654) (lf 132505178595473) (lf 132505178595473)) (node (lf 110621361578709332299202606) (lf 7674593206973476683784) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10268893321) (lf 878301993096364056) (lf 10268893321) (lf 10268893321)) (node (lf 4362575931) (lf 819738698957897752) (lf 4362575931) (lf 4362575931)) (node (lf 14564368585) (lf 7822347334334842257472) (lf 14564368585) (lf 14564368585)) (node (lf 16443547861) (lf 882795691481989156) (lf 16443547861) (lf 16443547861))) (node (node (lf 15369347237) (lf 918841538044854318) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943859833552900) (lf 756691606870229022) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 950367282642059272) (lf 1925315) (lf 1925315)) (node (lf 140204578824383) (lf 140750239547452) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1153035866970128452) (lf 1335431)) (node (lf 8486322024707295297670) (lf 131954482479162) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503794375) (lf 1144001175226892318) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 1098994317085540366) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379382255801213173892) (lf 3293509) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449600047) (lf 7600743184681767469072) (lf 7449600047) (lf 7449600047)) (node (lf 15906611405) (lf 9298239969427482083368) (lf 15906611405) (lf 15906611405)) (node (lf 62129722712141) (lf 129749620514876) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9731956873) (lf 3375481) (lf 9731956873) (lf 9731956873)) (node (lf 12013838485) (lf 7600770210677578252312) (lf 12013838485) (lf 12013838485)) (node (lf 102762089264516544363790356) (lf 927841585239539766) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372022478413690945710) (lf 8560226073697495678984) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 999886538786652302) (lf 107212585238552) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576148527) (lf 7527136356769936703512) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056403) (lf 918844281589432392) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 1153019372282200102) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 10000343173) (lf 10000343173)) (node (lf 15637749927) (lf 1080969474624847936) (lf 15637749927) (lf 15637749927)) (node (lf 99135754527527676485877768) (lf 927828391100006430) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 116009483075620) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758734475) (lf 3375445) (lf 13758734475) (lf 13758734475)) (node (lf 105015105872015) (lf 6420223621556246741008) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125265038) (lf 864785692898099244) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639757) (lf 140752455188542) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10268876947) (lf 3408255) (lf 10268876947) (lf 10268876947)) (node (lf 16577454263) (lf 756688306724732952) (lf 16577454263) (lf 16577454263)) (node (lf 581655) (lf 927851479636181050) (lf 581655) (lf 581655)) (node (lf 141303419363537) (lf 1071934784022216718) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 532505) (lf 107212987891742) (lf 532505) (lf 532505)) (node (lf 105015642808479) (lf 918817893310365720) (lf 105015642808479) (lf 105015642808479)) (node (lf 1024093) (lf 954876377143345230) (lf 1024093) (lf 1024093)) (node (lf 14020088513050675347548) (lf 1044928579018129450) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 11208302727) (lf 11208302727)) (node (lf 96218878664843) (lf 954875284275494988) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560226109437932765320) (lf 8855220874082240544808) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 1044957720237375526) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81605370723237347941498886) (lf 3408225) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4362461201) (lf 819734303461523472) (lf 4362461201) (lf 4362461201)) (node (lf 62127843418129) (lf 9371765740242601426990) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007367613317292) (lf 7674485120582419595272) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268893319) (lf 79171280199696) (lf 10268893319) (lf 10268893319)) (node (lf 12953395353) (lf 9297933715856727310360) (lf 12953395353) (lf 12953395353)) (node (lf 9076798002143725928598) (lf 900825485033406528) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867123) (lf 6272640672762163413028) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1466531) (lf 864785697394393132) (lf 1466531) (lf 1466531)) (node (lf 17181450430) (lf 1143997876692320280) (lf 17181450430) (lf 17181450430)) (node (lf 942187) (lf 116009886015530) (lf 942187) (lf 942187)) (node (lf 69826975227967) (lf 1044932977064640562) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 79791760605869320014209030) (lf 3408183) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7315365933) (lf 139648916504672) (lf 7315365933) (lf 7315365933)) (node (lf 44535388921925) (lf 9298023796645367906344) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 1071972721200316458) (lf 1925227) (lf 1925227))) (node (node (lf 113811198828687) (lf 3391851) (lf 113811198828687) (lf 113811198828687)) (node (lf 11216124835161132335120) (lf 918813495263854608) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 132505178546321) (lf 1135002771931267118) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203907735783) (lf 7231889363602151653384) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269787) (lf 864774695634100248) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 819738701508034584) (lf 8389107771) (lf 8389107771)) (node (lf 761931) (lf 9298086860234290741312) (lf 761931) (lf 761931)) (node (lf 8121147447) (lf 1071946878650122276) (lf 8121147447) (lf 8121147447))) (node (node (lf 30239321546759) (lf 1080971124630487086) (lf 30239321546759) (lf 30239321546759)) (node (lf 125908377215173) (lf 6715398556030482104350) (lf 125908377215173) (lf 125908377215173)) (node (lf 8929278100447367282850) (lf 1098994316682887176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445881521099197104318) (lf 1071964470836232252) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 90117) (lf 141304358904001) (lf 140751447654460) (lf 90117)) (node (lf 100617059377319) (lf 918841538581725238) (lf 100617059377319) (lf 100617059377319)) (node (lf 7822338331541218279556) (lf 9297942726354516951070) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 950352989393338382) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325703) (lf 3391803) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906218149) (lf 138551552344184) (lf 15906218149) (lf 15906218149)) (node (lf 12249124504285802504266) (lf 918826689403387944) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 109412288176133265261412394) (lf 1062965522482430002) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7600842271574581174406) (lf 3342701) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 63225878470707) (lf 1134986279256850448) (lf 63225878470707) (lf 63225878470707)) (node (lf 1080978823225868432) (lf 1144014369366425654) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507191861423) (lf 7674647250169005228040) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10671579283) (lf 918841536568459288) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 864774695634288664) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 9371900858127027437632) (lf 1007643) (lf 1007643)) (node (lf 17114783975) (lf 8560226089090658467876) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335443) (lf 3211529) (lf 1153049061915164752) (lf 1335443)) (node (lf 2751782921) (lf 900827140743299136) (lf 2751782921) (lf 2751782921)) (node (lf 1646665) (lf 864777996316704798) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 116008409333780) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885804043) (lf 3457353) (lf 2885804043) (lf 2885804043)) (node (lf 34637770743823) (lf 9297843639466133225488) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028331806735) (lf 783720899605282860) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722466349) (lf 17180549180) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3422724115) (lf 3506553) (lf 3422724115) (lf 3422724115)) (node (lf 16443023509) (lf 9297870665461944008728) (lf 16443023509) (lf 16443023509)) (node (lf 9003002018649834406036) (lf 1144014369366736950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584211049) (lf 8707908112678497615880) (lf 7584211049) (lf 7584211049))) (node (node (lf 253977) (lf 107212987383838) (lf 253977) (lf 253977)) (node (lf 69823216705567) (lf 864774699392434200) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 1080973869248675912) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523833451) (lf 1062940778772791334) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1613957) (lf 3490079) (lf 1613957) (lf 1613957)) (node (lf 15637749897) (lf 1135012670153392192) (lf 15637749897) (lf 15637749897)) (node (lf 128106595147913) (lf 1144001175227203614) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1062972118612672548) (lf 1908841) (lf 1908841))) (node (node (lf 94567664795780) (lf 3359063) (lf 94567664795780) (lf 94567664795780)) (node (lf 1071961176664260774) (lf 8855193839290336739344) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434573) (lf 900814489917128748) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091597) (lf 1098994321514725456) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14295441557) (lf 734170311808974864) (lf 14295441557) (lf 14295441557)) (node (lf 135802505322663) (lf 6420241640352802766872) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777863) (lf 1080977167783411770) (lf 1777863) (lf 1777863)) (node (lf 1153054011731837160) (lf 7010510426915794632724) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 4362280977) (lf 878307491728326696) (lf 4362280977) (lf 4362280977)) (node (lf 1144019871287656622) (lf 927825092565123096) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 794719) (lf 1080980466318442580) (lf 794719) (lf 794719)) (node (lf 141304224768237) (lf 8560145027595900534826) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13356032135) (lf 3178801) (lf 13356032135) (lf 13356032135)) (node (lf 1053936882281627786) (lf 113262784675918) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302231115) (lf 9371765736944066543656) (lf 5302231115) (lf 5302231115)) (node (lf 128108608430249) (lf 1099000915765919782) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113809185431691) (lf 3162467) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583670313) (lf 7527136352371890192400) (lf 7583670313) (lf 7583670313)) (node (lf 101553901350691461298454544) (lf 864786792409727022) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826438324303) (lf 738665109706276872) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12282224791) (lf 878288798956634136) (lf 12282224791) (lf 12282224791)) (node (lf 67624059232307) (lf 7527055291976643887128) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385241) (lf 7600977398250670227520) (lf 5973385241) (lf 5973385241)) (node (lf 13724936101522781798484) (lf 765702100633337892) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10773348921001831055364) (lf 94568939716652) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663171) (lf 1143997876692516888) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 950352988990685192) (lf 1876163) (lf 1876163)) (node (lf 115457101795695841518534718) (lf 8781713126461723738162) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1106053) (lf 141304291885248) (lf 1071986461069115452) (lf 1106053)) (node (lf 100617059360903) (lf 107214598504502) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 819742000042917918) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 122605076447246) (lf 7852564549) (lf 7852564549))) (node (node (lf 110510650499205) (lf 3178813) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228243499) (lf 6346364587667236257808) (lf 4228243499) (lf 4228243499)) (node (lf 15906480331) (lf 954855486422417448) (lf 15906480331) (lf 15906480331)) (node (lf 15906726059) (lf 104459980488764) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973577) (lf 3309935) (lf 1140973577) (lf 1140973577)) (node (lf 12282388627) (lf 6346391613663047041048) (lf 12282388627) (lf 12282388627)) (node (lf 1745107) (lf 864791190456238134) (lf 1745107) (lf 1745107)) (node (lf 140203773452463) (lf 1044909887320457224) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 499733) (lf 83569326448664) (lf 499733) (lf 499733)) (node (lf 69823350956091) (lf 954846689523875864) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 1144019866924875840) (lf 1810635) (lf 1810635)) (node (lf 66528440393833) (lf 8781713118765142343716) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1409359877) (lf 3162383) (lf 9003074085033454960744) (lf 1409359877)) (node (lf 7046766629) (lf 927848738507571264) (lf 7046766629) (lf 7046766629)) (node (lf 44535120437257) (lf 9371810767442782191646) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 1062965520469164052) (lf 7047274567) (lf 7047274567))) (node (node (lf 1400971) (lf 3391821) (lf 1400971) (lf 1400971)) (node (lf 61026049777679) (lf 6715326490739862650896) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 94564442914860) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016382146554406048989228) (lf 1004410481794383934) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013756563) (lf 3391869) (lf 12013756563) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 6715371531134182948888) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 729159) (lf 927847081589604410) (lf 729159) (lf 729159)) (node (lf 7584161873) (lf 1153012773601722382) (lf 7584161873) (lf 7584161873))) (node (node (lf 2080579601) (lf 878307491057238046) (lf 2080579601) (lf 2080579601)) (node (lf 69823216607263) (lf 7822320290746845429784) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389402717) (lf 927853679867445324) (lf 8389402717) (lf 8389402717)) (node (lf 17114833147) (lf 1153025969352065062) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 1006706695) (lf 1006706695)) (node (lf 32438613270539) (lf 918844288233209928) (lf 32438613270539) (lf 32438613270539)) (node (lf 128106595131529) (lf 7084324435803647606824) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642341) (lf 950352991003951142) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112161729888388) (lf 3359067) (lf 112161729888388) (lf 112161729888388)) (node (lf 3154485289) (lf 774698307187736592) (lf 3154485289) (lf 3154485289)) (node (lf 44535523123217) (lf 1080958476085887020) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127590573) (lf 1071986467847127148) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677910023) (lf 107212047859728) (lf 1677910023) (lf 1677910023)) (node (lf 1499289) (lf 7379472332187444281368) (lf 1499289) (lf 1499289)) (node (lf 1728663) (lf 138546787385402) (lf 1728663) (lf 1728663)) (node (lf 1153054011597586640) (lf 855765297222090772) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 303139) (lf 92365419733032) (lf 303139) (lf 303139)) (node (lf 1144019320927797406) (lf 8855392002071987912728) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1827023) (lf 131949449314400) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131228) (lf 8560226092389193351210) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 40133852274697) (lf 3326257) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094009387) (lf 116561319755860) (lf 4094009387) (lf 4094009387)) (node (lf 13893214411) (lf 1144006672785031208) (lf 13893214411) (lf 13893214411)) (node (lf 132506789159081) (lf 122606955495466) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96217938927759) (lf 3309923) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362412049) (lf 8855301925681393827856) (lf 4362412049) (lf 4362412049)) (node (lf 114912858316945) (lf 900815589428756526) (lf 114912858316945) (lf 114912858316945)) (node (lf 110621361578709332567834670) (lf 6272640657369000624136) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1677910025) (lf 878296495538143256) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124558541550665754) (lf 783709906099617816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 918839885153534016) (lf 8120901705) (lf 8120901705)) (node (lf 139104664461525) (lf 8707628904894762926116) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11342749829) (lf 107214061125678) (lf 11342749829) (lf 11342749829)) (node (lf 46734412128261) (lf 7379454321087469649950) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 116007604027400) (lf 1892547) (lf 1892547)) (node (lf 141304358953151) (lf 1062953972912341052) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 140753863868476) (lf 1597573)) (node (lf 8486322024707362447522) (lf 116561319460922) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6912860231) (lf 86867861520414) (lf 6912860231) (lf 6912860231)) (node (lf 15638241477) (lf 1062965520066510862) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261177481) (lf 3195205) (lf 110512261177481) (lf 110512261177481)) (node (lf 3154436111) (lf 7084234350616960499728) (lf 3154436111) (lf 3154436111)) (node (lf 15906513101) (lf 1134999473396383784) (lf 15906513101) (lf 15906513101)) (node (lf 15772246187) (lf 114354779979836) (lf 15772246187) (lf 15772246187))) (node (node (lf 5435957257) (lf 3178869) (lf 5435957257) (lf 5435957257)) (node (lf 1466533) (lf 7084261376612771282968) (lf 1466533) (lf 1466533)) (node (lf 1744981) (lf 9371810780636921724982) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 7674701293364533772296) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86441664369572064459407374) (lf 1080953530968047640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356146207) (lf 1134990677303050264) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056415) (lf 1135012667536113728) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466164312) (lf 7010528451209908797478) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 105564055797824) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 918821191845249054) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 950352990869733412) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3457359) (lf 13624500363) (lf 13624500363)) (node (lf 105015105904783) (lf 8855148803294062952464) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297862) (lf 7527136367765052981292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091627) (lf 1071979319612260414) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5704458261) (lf 3539325) (lf 5704458261) (lf 5704458261)) (node (lf 12819292339) (lf 7527028270378879615000) (lf 12819292339) (lf 12819292339)) (node (lf 974931) (lf 105561169854522) (lf 974931) (lf 974931)) (node (lf 132507192107217) (lf 936826793187835918) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6509813777) (lf 107212987695134) (lf 6509813777) (lf 6509813777)) (node (lf 106115691307167) (lf 9371846792941266337816) (lf 106115691307167) (lf 106115691307167)) (node (lf 761941) (lf 112158239883340) (lf 761941) (lf 761941)) (node (lf 17114816747) (lf 855777391849996330) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4765048839) (lf 3227943) (lf 4765048839) (lf 4765048839)) (node (lf 90067113590792198824411146) (lf 109964249989192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107668906121) (lf 7084333443002902364200) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129453998121) (lf 122606687060006) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43433863536651) (lf 3539291) (lf 43433863536651) (lf 43433863536651)) (node (lf 4362461225) (lf 783705506442493968) (lf 4362461225) (lf 4362461225)) (node (lf 62127843418185) (lf 819750793585803310) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 140753462091886) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3691175943) (lf 878307490117713936) (lf 3691175943) (lf 3691175943)) (node (lf 1581225) (lf 774702705234247704) (lf 1581225) (lf 1581225)) (node (lf 2023623) (lf 7527172407557188288576) (lf 2023623) (lf 2023623)) (node (lf 16846315699) (lf 140747420958740) (lf 16846315699) (lf 16846315699))) (node (node (lf 1351843) (lf 107213658980392) (lf 1351843) (lf 1351843)) (node (lf 532543) (lf 1080947480969609240) (lf 532543) (lf 532543)) (node (lf 843877) (lf 139646433427552) (lf 843877) (lf 843877)) (node (lf 1139548161054703836) (lf 1153049059365027882) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 79791760533807327459983364) (lf 3277107) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59927477723179) (lf 10939727968) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893197963) (lf 864783493874843688) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 950373881993625642) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113810124955787) (lf 3228009) (lf 113810124955787) (lf 113810124955787)) (node (lf 11215908652483279650832) (lf 900799096754339856) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 132505178579145) (lf 954858784957300782) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735787) (lf 8560036922513145774088) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268876937) (lf 83566776311832) (lf 10268876937) (lf 10268876937)) (node (lf 68723839311931) (lf 7084369463003828371480) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564368537) (lf 927847082797678656) (lf 14564368537) (lf 14564368537)) (node (lf 1135041812513980628) (lf 936838887815741476) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8412490009117514285188) (lf 954870335063883822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 9371702681051725103134) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 1044957718224109576) (lf 1925283) (lf 1925283)) (node (lf 140204310388927) (lf 936856480001851452) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1153049061109858372) (lf 1597575)) (node (lf 1384489) (lf 13087211578) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 7379562407478526738462) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 140752454795278) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454313395251101828) (lf 3342661) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449468943) (lf 7822104113566684741648) (lf 7449468943) (lf 7449468943)) (node (lf 8707854109071898132676) (lf 9372026945722454507560) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478797) (lf 129756532932668) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14026940559) (lf 3408249) (lf 14026940559) (lf 14026940559)) (node (lf 16443138213) (lf 7822131139562495524888) (lf 16443138213) (lf 16443138213)) (node (lf 102762974726248130400632852) (lf 954863183003811894) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 8707800026287440527368) (lf 1974385) (lf 1974385))) (node (node (lf 999903581552459926) (lf 1134996726496591896) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638576148511) (lf 7600923333064909127704) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 8855355999663247949896) (lf 1728667) (lf 1728667)) (node (lf 8523849851) (lf 855775192826740774) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11074084997) (lf 3490077) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 1080969471201927232) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485861384) (lf 954849988864278558) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 122606552842276) (lf 16040911015) (lf 16040911015))) (node (node (lf 11611021445) (lf 3391829) (lf 11611021445) (lf 11611021445)) (node (lf 131404458746023) (lf 7084306408210998558736) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092016033906830) (lf 8855301941074556616748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639725) (lf 1062965523690389572) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108257235091) (lf 3441023) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282290327) (lf 8855193843688383250456) (lf 12282290327) (lf 12282290327)) (node (lf 974871) (lf 109957605818426) (lf 974871) (lf 974871)) (node (lf 141303419347177) (lf 140747018305550) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 794649) (lf 1134996726899245086) (lf 794649) (lf 794649)) (node (lf 140200551833775) (lf 8855355973274968883224) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832804045) (lf 1080977167783559246) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675347516) (lf 1062942977796046890) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 13355786375) (lf 13355786375)) (node (lf 129204361732267) (lf 112163273048140) (lf 129204361732267) (lf 129204361732267)) (node (lf 8560262138234951729288) (lf 9371729708147047514152) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487591464) (lf 1062965521677123622) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81605370723245044590043146) (lf 3440993) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 7583834159) (lf 864770297587777552) (lf 7583834159) (lf 7583834159)) (node (lf 62128917192777) (lf 864786790262194222) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 666607515668217864) (lf 1957999) (lf 1957999))) (node (node (lf 12282175639) (lf 107212048171024) (lf 12282175639) (lf 12282175639)) (node (lf 105565331456152) (lf 9371720692151699734552) (lf 105565331456152) (lf 105565331456152)) (node (lf 1777753) (lf 8855337980866691924032) (lf 1777753) (lf 1777753)) (node (lf 66528306159701) (lf 747687702123823140) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1351717) (lf 878307491996762156) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1080947481506611224) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1004380791356112904) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902529118) (lf 1062947375842558002) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 79791760605869320014209028) (lf 3424567) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59927477723173) (lf 139651063988320) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162635) (lf 9371810772940340330536) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449976939) (lf 1071979318270083114) (lf 7449976939) (lf 7449976939))) (node (node (lf 6420178585566483398790) (lf 3178861) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11216124835161132302352) (lf 8855364976076177129488) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1080978823360118984) (lf 1144009971320225838) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192058063) (lf 7674611221371986198536) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 253979) (lf 864780748853870616) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 8855256894083166552088) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 954868680561950784) (lf 1007709) (lf 1007709)) (node (lf 7986896951) (lf 1098968476816998436) (lf 7986896951) (lf 7986896951))) (node (node (lf 56628540153895) (lf 107214061633582) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111478853765) (lf 783713200473751582) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 1099000913752653832) (lf 1876069) (lf 1876069)) (node (lf 9445881518900173848766) (lf 140750642249788) (lf 9445881518900173848766) (lf 9445881518900173848766)))))) (node (node (node (node (node (lf 90119) (lf 141304224686273) (lf 1062977062656868412) (lf 90119)) (node (lf 96218610196615) (lf 954870335600754742) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412634141899923931268) (lf 9371729702649489375262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 1004396184921784334) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370119) (lf 3440955) (lf 110511187370119) (lf 110511187370119)) (node (lf 129753983303844) (lf 139651063988344) (lf 129753983303844) (lf 129753983303844)) (node (lf 12249124504285601153092) (lf 8855355982071061905448) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040960235) (lf 1098994319501459506) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600842271574514024582) (lf 3162479) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11289668611578869858322) (lf 1143993478645809168) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1728595) (lf 7379562420672666271798) (lf 1728595) (lf 1728595)) (node (lf 140203773485263) (lf 855758700152324104) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671579275) (lf 927848735823216664) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244535) (lf 900803493190123544) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 1080969471202164800) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783927) (lf 8707800041680603316260) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597587) (lf 3227913) (lf 8781713142954398154832) (lf 1597587)) (node (lf 7046766631) (lf 918839888039215168) (lf 7046766631) (lf 7046766631)) (node (lf 57729259987013) (lf 8855301933377975222302) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 1004407180440879124) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3490121) (lf 5033517067) (lf 5033517067)) (node (lf 61027123585067) (lf 9371630615761105649680) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028197556239) (lf 7084369473998944649260) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792233005) (lf 17181597756) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134152365310100) (lf 9371657641756916432920) (lf 134152365310100) (lf 134152365310100)) (node (lf 9002984002601856041108) (lf 9372080996614564446262) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584211025) (lf 738668408241160206) (lf 7584211025) (lf 7584211025))) (node (node (lf 253969) (lf 864777994168983582) (lf 253969) (lf 253969)) (node (lf 34638307647519) (lf 9298023787849274884120) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810525) (lf 1135017065582428232) (lf 1810525) (lf 1810525)) (node (lf 8523833403) (lf 1071947978161750054) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 13221666949) (lf 13221666949)) (node (lf 1044928033423917192) (lf 1135014321366990912) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035269) (lf 1080950780041494558) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642343) (lf 1071979317867429924) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112159850840196) (lf 3408215) (lf 112159850840196) (lf 112159850840196)) (node (lf 1071952929991475342) (lf 9297915697060171284496) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523155985) (lf 918828888426643500) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091565) (lf 1062977070374420584) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295408773) (lf 878285499884830736) (lf 14295408773) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 6715389545532692463640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 116554675683386) (lf 2023641) (lf 2023641)) (node (lf 1085498367919587536) (lf 765693304540315668) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6509764625) (lf 918841537642201128) (lf 6509764625) (lf 6509764625)) (node (lf 1144019871287656606) (lf 8855364980474223640600) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778319) (lf 116556286394452) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 8707718980185845383210) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 7305658333200028598407) (lf 3211569) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053937981793255562) (lf 116559172075604) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7181279307) (lf 864783491727310888) (lf 7181279307) (lf 7181279307)) (node (lf 132506789388489) (lf 140752454991910) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 87420906365063) (lf 3195235) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362444817) (lf 7600923328666862616592) (lf 4362444817) (lf 4362444817)) (node (lf 101553901350691461164236816) (lf 8855301942174068244526) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 69826438291535) (lf 7674584199774221926408) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12282159239) (lf 756694357796782104) (lf 12282159239) (lf 12282159239)) (node (lf 34638576115755) (lf 7822203197156533583896) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 7822338327135587500096) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 7010528450110397169700) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10773348923200854310916) (lf 107213927415852) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 9372080980121890029592) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1004396184519131144) (lf 1876131) (lf 1876131)) (node (lf 141304358985967) (lf 882809985133166652) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1138821) (lf 1157564759124345024) (lf 1099008059235991612) (lf 1138821)) (node (lf 127005875364007) (lf 105564055535674) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302198343) (lf 9297978755151535980574) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 1004407180038225934) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370117) (lf 3350935) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154468879) (lf 6420151563962208682000) (lf 3154468879) (lf 3154468879)) (node (lf 130306155323589) (lf 8855392010868080934952) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846282987) (lf 122608297689148) (lf 16846282987) (lf 16846282987))) (node (node (lf 139279) (lf 3342703) (lf 139279) (lf 139279)) (node (lf 16308953267) (lf 6420178589958019465240) (lf 16308953267) (lf 16308953267)) (node (lf 1728707) (lf 8855301946572114755638) (lf 1728707) (lf 1728707)) (node (lf 140203773255855) (lf 1062924286098374664) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1279072875734843412) (lf 89620398997528) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 35738356211759) (lf 83569326637080) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056413) (lf 1080969471739166784) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164312) (lf 9003074047650059616292) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 2483101701) (lf 3244303) (lf 1153051262549065832) (lf 2483101701)) (node (lf 57727112224777) (lf 954868685058244672) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 900806793335734302) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 1098994317488193556) (lf 7047274535) (lf 7047274535))) (node (node (lf 1663115) (lf 3359055) (lf 1663115) (lf 1663115)) (node (lf 105015105904807) (lf 711647909854298128) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929432590) (lf 1080958476085575724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623630434348) (lf 1004417078864248894) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 756688304174596120) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 974937) (lf 954868679756480570) (lf 974937) (lf 974937)) (node (lf 13577312605488510992464) (lf 765690006005432334) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 4362330137) (lf 900827138461597726) (lf 4362330137) (lf 4362330137)) (node (lf 106115691372719) (lf 900803494800850968) (lf 106115691372719) (lf 106115691372719)) (node (lf 794717) (lf 8855365009061525962828) (lf 794717) (lf 794717)) (node (lf 16980599027) (lf 8560172046994641551398) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 2617319431) (lf 2617319431)) (node (lf 58827831877675) (lf 954873085252239432) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107668971721) (lf 774711501327269928) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500738601) (lf 1004396186532397094) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112161729937540) (lf 3391835) (lf 112161729937540) (lf 112161729937540)) (node (lf 4362461229) (lf 8855211853688846254096) (lf 4362461229) (lf 4362461229)) (node (lf 62128917192783) (lf 94566053838892) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127393965) (lf 1071986461069115487) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3691192343) (lf 864770297587589136) (lf 3691192343) (lf 3691192343)) (node (lf 12953510057) (lf 7527046284777389129752) (lf 12953510057) (lf 12953510057)) (node (lf 1827015) (lf 139646433230906) (lf 1827015) (lf 1827015)) (node (lf 7852679219) (lf 1044916484390223892) (lf 7852679219) (lf 7852679219))) (node (node (lf 319523) (lf 107213658783784) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 954846691940007960) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 1135039055815114848) (lf 2089183) (lf 2089183)) (node (lf 1153060609606975724) (lf 8707800044979138199594) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 40134926016521) (lf 3162419) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315234859) (lf 1144030866671910996) (lf 7315234859) (lf 7315234859)) (node (lf 15772262603) (lf 7379562412976084877352) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 950363986388828202) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 113810124972175) (lf 3342691) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583834153) (lf 864770301345923088) (lf 7583834153) (lf 7583834153)) (node (lf 132505178595529) (lf 8855337970971087274030) (lf 132505178595529) (lf 132505178595529)) (node (lf 110620845065368920025317422) (lf 747672308961034248) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1677893641) (lf 783715955561054232) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558541550600218) (lf 9297942723055982067736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 9298077853035035983936) (lf 5973286937) (lf 5973286937)) (node (lf 16980549861) (lf 1153014974101405732) (lf 16980549861) (lf 16980549861))) (node (node (lf 15369314469) (lf 864786796906020910) (lf 15369314469) (lf 15369314469)) (node (lf 97926681079912863791333380) (lf 756691605259616286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 122604673794056) (lf 1892515) (lf 1892515)) (node (lf 141304358887615) (lf 1071961172301299772) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 8560226103384309628990) (lf 1138823)) (node (lf 8486285992611741450374) (lf 10939531322) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302181895) (lf 1080950779504181278) (lf 5302181895) (lf 5302181895)) (node (lf 15638241445) (lf 1071934784022405134) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261243017) (lf 3227973) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449468967) (lf 7379382255796850196496) (lf 7449468967) (lf 7449468967)) (node (lf 14832738501) (lf 1144006672785342504) (lf 14832738501) (lf 14832738501)) (node (lf 9224444023324234301610) (lf 116012436029500) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435957257) (lf 3277173) (lf 5435957257) (lf 5435957257)) (node (lf 1466517) (lf 7379409281792660979736) (lf 1466517) (lf 1466517)) (node (lf 64327135043605) (lf 900819987475267638) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762365821102) (lf 7674728314962298044424) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 105014032031887) (lf 1080971123154092056) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956079) (lf 1143997876692008984) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826971) (lf 1144019866925072448) (lf 1826971) (lf 1826971)) (node (lf 1693419988264484952) (lf 1153014974235623462) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 105559559266368) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 918821193455861790) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 1004396186398179364) (lf 16577798375) (lf 16577798375))) (node (node (lf 11611021451) (lf 3293521) (lf 11611021451) (lf 11611021451)) (node (lf 131404458746027) (lf 711647914015047696) (lf 131404458746027) (lf 131404458746027)) (node (lf 8191291231262545068174) (lf 7600923344060025405484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873101) (lf 1099000917376532542) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5704425477) (lf 3359103) (lf 5704425477) (lf 5704425477)) (node (lf 12282388647) (lf 7600815246673852039192) (lf 12282388647) (lf 12282388647)) (node (lf 679959) (lf 1135012667535654970) (lf 679959) (lf 679959)) (node (lf 141303419363561) (lf 1044913185855340558) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6510092319) (lf 1080971123556745246) (lf 6510092319) (lf 6510092319)) (node (lf 140200686117039) (lf 7600977376260437671960) (lf 140200686117039) (lf 140200686117039)) (node (lf 8389369933) (lf 1135019264605683788) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 882798990016872490) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532267570048622626) (lf 1144024269602144328) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8560262142083443769540) (lf 7600842277067709333544) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 1004407181648838694) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43433863536647) (lf 3318163) (lf 43433863536647) (lf 43433863536647)) (node (lf 3154452497) (lf 8855220860888101011472) (lf 3154452497) (lf 3154452497)) (node (lf 62128917192781) (lf 7084369475098456277038) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368015970476) (lf 140753864745076) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10268893331) (lf 79171279937552) (lf 10268893331) (lf 10268893331)) (node (lf 1581209) (lf 8855211858086892765208) (lf 1581209) (lf 1581209)) (node (lf 1630359) (lf 7600959383852160712768) (lf 1630359) (lf 1630359)) (node (lf 9224480056519836713138) (lf 8560226080294565445652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1368227) (lf 783720904101576748) (lf 1368227) (lf 1368227)) (node (lf 532541) (lf 83570937561112) (lf 532541) (lf 532541)) (node (lf 876645) (lf 1144052852273938528) (lf 876645) (lf 876645)) (node (lf 1153060609204256988) (lf 1153051258388316202) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 79791760605864921497911300) (lf 3326259) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094009381) (lf 13087211616) (lf 4094009381) (lf 4094009381)) (node (lf 8634004080183119200394) (lf 8855301938875533361192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110232232) (lf 1044951123436044330) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 96217938911367) (lf 3309929) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124835161132335144) (lf 900799098364952592) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 114912724066449) (lf 1080959575597514798) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192090831) (lf 765686707470549000) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14563877001) (lf 83567380480024) (lf 14563877001) (lf 14563877001)) (node (lf 4094124077) (lf 7600878297068635340824) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 8855365002464456196160) (lf 14564270233) (lf 14564270233)) (node (lf 2023543) (lf 1044925280483246116) (lf 2023543) (lf 2023543))) (node (node (lf 1368103) (lf 95668451147822) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 7084324430306089467934) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 1062965519663857672) (lf 1990851) (lf 1990851)) (node (lf 9445881521099734106334) (lf 1044942872669356092) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1204363) (lf 3293443) (lf 8707908152260916215888) (lf 1204363)) (node (lf 2751782949) (lf 138551552344122) (lf 2751782949) (lf 2751782949)) (node (lf 15503843527) (lf 7527136360068471586846) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 950350790772703252) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793297612932) (lf 3375433) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637770743847) (lf 684626314640162832) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 9372080988917983051816) (lf 1695823) (lf 1695823)) (node (lf 62129722662989) (lf 129749620613180) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 114908697059465) (lf 3424633) (lf 114908697059465) (lf 114908697059465)) (node (lf 1351829) (lf 711652310450946072) (lf 1351829) (lf 1351829)) (node (lf 134704470204565) (lf 1080963973644025910) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946281) (lf 8781587002582412951560) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 999903581552459918) (lf 1135014318682636312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216705591) (lf 7822284261949826400280) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056395) (lf 927851480844189768) (lf 2056395) (lf 2056395)) (node (lf 8389615731) (lf 882796790993616934) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 13221568645) (lf 13221568645)) (node (lf 11342749833) (lf 1080971125838446656) (lf 11342749833) (lf 11342749833)) (node (lf 128106595147973) (lf 1080950779504492574) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 1004407181514620964) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758505093) (lf 3424597) (lf 13758505093) (lf 13758505093)) (node (lf 131403384938639) (lf 7527028265980833103888) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 864785694508711980) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 1098994320709419076) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14295408787) (lf 3473791) (lf 14295408787) (lf 14295408787)) (node (lf 16577388711) (lf 756688308335345688) (lf 16577388711) (lf 16577388711)) (node (lf 103367511432038938879508502) (lf 1080973869248479290) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057856721) (lf 8781713106670514438158) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 532497) (lf 1135014319085289502) (lf 532497) (lf 532497)) (node (lf 140200551833759) (lf 918817894920978456) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353237) (lf 113257751511118) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675216444) (lf 1071950177185005610) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 11208351879) (lf 11208351879)) (node (lf 783720904639398026) (lf 1080976073842098252) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8560262142083443769480) (lf 819747495050919976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205353373736) (lf 1062972118746890278) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81605370723245044590043142) (lf 3473761) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7583686673) (lf 79171280125968) (lf 7583686673) (lf 7583686673)) (node (lf 53331750363153) (lf 95663954542638) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574799) (lf 7674512142180183867400) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671546515) (lf 1080971122617221136) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399027) (lf 6715398552731947221016) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288981) (lf 900825486644019264) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867109) (lf 7674593222366639472676) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10773096719422698307588) (lf 94568939520044) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 614467) (lf 9298239960631389061144) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 950340894362599432) (lf 1892581) (lf 1892581)) (node (lf 14093884496544902398014) (lf 140749434224690) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 84122371432583) (lf 3506487) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234469) (lf 131954482544752) (lf 11611234469) (lf 11611234469)) (node (lf 59928820162629) (lf 900812290893873192) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 140751649718314) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600770206283894702214) (lf 3195245) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11216124835160998084624) (lf 954842292282884112) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 941365585509941392) (lf 864791188308705334) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 132507192058031) (lf 8707628889501600137224) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 483355) (lf 864774695835664408) (lf 483355) (lf 483355)) (node (lf 8389140541) (lf 819738703118647320) (lf 8389140541) (lf 8389140541)) (node (lf 680011) (lf 8855392024062220468288) (lf 680011) (lf 680011)) (node (lf 8523800631) (lf 140748494700580) (lf 8523800631) (lf 8523800631))) (node (node (lf 88858040197222780681601030) (lf 107214597996598) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 7084333437505344225310) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 140752454746120) (lf 7315726437) (lf 7315726437)) (node (lf 9408965512754617893054) (lf 1044949469739221052) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 155659) (lf 141304291885296) (lf 1071984262045827132) (lf 155659)) (node (lf 127005338443943) (lf 100066497658934) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670170696942895236) (lf 819741997492781086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 78070896099342) (lf 7315693637) (lf 7315693637))) (node (node (lf 84122371432581) (lf 3506491) (lf 84122371432581) (lf 84122371432581)) (node (lf 1433647) (lf 5829855753602429288464) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802504260) (lf 927833888658145320) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16846266603) (lf 104459175182396) (lf 16846266603) (lf 16846266603))) (node (node (lf 1187857) (lf 3244399) (lf 1187857) (lf 1187857)) (node (lf 11289920813158002606098) (lf 9298239956233342550032) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 696403) (lf 7527136373262611120182) (lf 696403) (lf 696403)) (node (lf 140203773485231) (lf 882780298319200264) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86871821664394) (lf 954852741401444376) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356244527) (lf 918817891968040984) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827037) (lf 105561170116672) (lf 1827037) (lf 1827037)) (node (lf 16577781943) (lf 1153035864822644772) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 1153052360450097232) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 918841539252813888) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 864777997927317534) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 950373880517230612) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171595) (lf 3293515) (lf 1171595) (lf 1171595)) (node (lf 61026049810447) (lf 6198817656675055681552) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465414) (lf 819749696624312364) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824881924623630630988) (lf 17180647484) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 6346436649659320827928) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 900825483422728250) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584194665) (lf 747675607495917582) (lf 7584194665) (lf 7584194665))) (node (node (lf 532511) (lf 864780749256523806) (lf 532511) (lf 532511)) (node (lf 69823216672815) (lf 9371810764144247308312) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321749) (lf 1144024264971386952) (lf 6510321749) (lf 6510321749)) (node (lf 8255332411) (lf 140748628918310) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1144019869408149568) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 9372026940224896368670) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500755017) (lf 1099000915631702052) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 918828891648376964) (lf 3424599) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 1071961176664260750) (lf 9371702673355143708688) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412361) (lf 927836087681400876) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057627309) (lf 1099005867393450088) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954846693886673028) (lf 711647910458277904) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581239) (lf 774702702684110872) (lf 1581239) (lf 1581239)) (node (lf 1777815) (lf 131948912312378) (lf 1777815) (lf 1777815)) (node (lf 1153054011731837136) (lf 8560054943508725055508) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 6510092313) (lf 92365419511843) (lf 6510092313) (lf 6510092313)) (node (lf 1144019871287591070) (lf 9298086838244058185752) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1040479) (lf 1135023662652194900) (lf 1040479) (lf 1040479)) (node (lf 141304224719069) (lf 1153025969620500522) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1122313) (lf 3244337) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 116561319559252) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 92365419659304) (lf 5167996939) (lf 5167996939)) (node (lf 132506789388457) (lf 93464058888234) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 96216999387271) (lf 3228003) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583834157) (lf 7822284257551779889168) (lf 7583834157) (lf 7583834157)) (node (lf 114912858317001) (lf 864786794020339758) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438094895) (lf 8560027915313891016712) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1253401) (lf 878294296514854936) (lf 1253401) (lf 1253401)) (node (lf 94902964506261946789871642) (lf 783709904489005080) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120967257) (lf 918839883542921280) (lf 8120967257) (lf 8120967257)) (node (lf 16980549875) (lf 7674611236765148987428) (lf 16980549875) (lf 16980549875))) (node (node (lf 11611218085) (lf 1135014320024813612) (lf 11611218085) (lf 11611218085)) (node (lf 46734412161093) (lf 756691602709479454) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1004400582565707784) (lf 1925351) (lf 1925351)) (node (lf 141304358985919) (lf 936853181466918972) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1204357) (lf 141304291786944) (lf 140753326932028) (lf 1204357)) (node (lf 127005338427527) (lf 107215269134394) (lf 127005338427527) (lf 127005338427527)) (node (lf 6912811079) (lf 9371765731446508404766) (lf 6912811079) (lf 6912811079)) (node (lf 15906709733) (lf 950367283044712462) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001391241) (lf 3547567) (lf 92919001391241) (lf 92919001391241)) (node (lf 7449468971) (lf 6715299469142098378768) (lf 7449468971) (lf 7449468971)) (node (lf 14027432133) (lf 1080956277062631464) (lf 14027432133) (lf 14027432133)) (node (lf 16040943787) (lf 107757710114876) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435957263) (lf 3457393) (lf 5435957263) (lf 5435957263)) (node (lf 16308920467) (lf 6715326495137909162008) (lf 16308920467) (lf 16308920467)) (node (lf 1990867) (lf 864791192066850870) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017742) (lf 1071931485487333384) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302559) (lf 83569326710808) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 1080947480969297944) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 9298239982621621616704) (lf 1810587) (lf 1810587)) (node (lf 1693419988264583272) (lf 1153051257985663012) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 4630585349) (lf 3293455) (lf 1153052362060709992) (lf 4630585349)) (node (lf 7046766601) (lf 954870336271843392) (lf 7046766601) (lf 7046766601)) (node (lf 57729259970569) (lf 8855337962174994251806) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 140751649538068) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3408207) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 7084261372214724771856) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644899552838074382) (lf 1144008871808286764) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824868412175078228012) (lf 1044957721847988286) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 7084306412609045069848) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729111) (lf 105559559241786) (lf 729111) (lf 729111)) (node (lf 132507192107241) (lf 855761998687207438) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6509813785) (lf 918841536971112478) (lf 6509813785) (lf 6509813785)) (node (lf 106115691372703) (lf 8855337958876459368472) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 954875277631717452) (lf 6241820749) (lf 6241820749)) (node (lf 16980599019) (lf 8560226090190170095654) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 2617368583) (lf 2617368583)) (node (lf 32438747488267) (lf 109964249792584) (lf 32438747488267) (lf 32438747488267)) (node (lf 119311039013001) (lf 6715398561528040243240) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642313) (lf 1004400584578973734) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3440987) (lf 1171471) (lf 1171471)) (node (lf 3154485265) (lf 7084333429808762830864) (lf 3154485265) (lf 3154485265)) (node (lf 53331750412305) (lf 1135001672419639340) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007368016167116) (lf 1099008065611399276) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3691175955) (lf 864780748316999696) (lf 3691175955) (lf 3691175955)) (node (lf 12953510041) (lf 7600833261072361553944) (lf 12953510041) (lf 12953510041)) (node (lf 2023647) (lf 1144046255204073530) (lf 2023647) (lf 2023647)) (node (lf 16577896691) (lf 1062930883168141332) (lf 16577896691) (lf 16577896691))) (node (node (lf 352291) (lf 1080956277062393896) (lf 352291) (lf 352291)) (node (lf 4362592317) (lf 9298113859841822457880) (lf 4362592317) (lf 4362592317)) (node (lf 1826975) (lf 1144046255204073568) (lf 1826975) (lf 1826975)) (node (lf 1153060609606975708) (lf 1153035865225297962) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 40134926082057) (lf 3195187) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538124898341) (lf 131952334995552) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980235) (lf 7527136365566029725736) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461608) (lf 1004407181917274154) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 113811198713999) (lf 3178857) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583637521) (lf 9298023783451228373008) (lf 7583637521) (lf 7583637521)) (node (lf 114912858284177) (lf 918829987938271278) (lf 114912858284177) (lf 114912858284177)) (node (lf 110621361578709332567638062) (lf 7010510420318724866056) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10330573011789929414664) (lf 878297595049787416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738222026797) (lf 9371729699350954491928) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120901657) (lf 9371864829330008408128) (lf 8120901657) (lf 8120901657)) (node (lf 16980549845) (lf 855774093315112996) (lf 16980549845) (lf 16980549845))) (node (node (lf 11611185285) (lf 878307492130979886) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 8855193846986918133790) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1004407179635572744) (lf 1990891) (lf 1990891)) (node (lf 140204578889919) (lf 1098982770468175932) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1204359) (lf 3227907) (lf 8560226106682844512324) (lf 1204359)) (node (lf 8486322021408760414342) (lf 13087014970) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893181639) (lf 1134993975837933598) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 1071979316391034894) (lf 16443613413) (lf 16443613413))) (node (node (lf 6198790635083801870468) (lf 3260741) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4228243471) (lf 7526956208386795044880) (lf 4228243471) (lf 4228243471)) (node (lf 15906480325) (lf 1080956277599633448) (lf 15906480325) (lf 15906480325)) (node (lf 1941613) (lf 127558314950716) (lf 1941613) (lf 1941613))) (node (node (lf 663569) (lf 3252619) (lf 663569) (lf 663569)) (node (lf 2007219) (lf 7526983234382605828120) (lf 2007219) (lf 2007219)) (node (lf 102762974726248130400632900) (lf 918834385984782390) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372026984762097385646) (lf 8707745983091911983112) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 105014031999119) (lf 89620399194136) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823350956063) (lf 7379562404179991855128) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 7600977402648716738632) (lf 1728715) (lf 1728715)) (node (lf 1693419988130267224) (lf 7010564480006927826982) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1122437) (lf 3490073) (lf 1122437) (lf 1122437)) (node (lf 11342766217) (lf 107215269396544) (lf 11342766217) (lf 11342766217)) (node (lf 99135164195684672269221896) (lf 9371864810638310735902) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 1004400584444756004) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758505099) (lf 3342673) (lf 13758505099) (lf 13758505099)) (node (lf 131403384971407) (lf 9297870661063897497616) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297806) (lf 7822284272944942678060) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873069) (lf 140751649882174) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10182981044251920580612) (lf 3383707) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819292327) (lf 7822176175558769311768) (lf 12819292327) (lf 12819292327)) (node (lf 974919) (lf 1144019866924613690) (lf 974919) (lf 974919)) (node (lf 132507192074449) (lf 1062927584633257998) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 204817) (lf 89620801847326) (lf 204817) (lf 204817)) (node (lf 140200686117023) (lf 7822338305145354944536) (lf 140200686117023) (lf 140200686117023)) (node (lf 761933) (lf 1144026463994642508) (lf 761933) (lf 761933)) (node (lf 68727329366077) (lf 936842186350624810) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 954875282128011340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7969930299079227113608) (lf 783718700582027304) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487820840) (lf 950367284655325222) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 81604190059559036492267526) (lf 3375457) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7583686697) (lf 7084369458605781860368) (lf 7583686697) (lf 7583686697)) (node (lf 53331750395921) (lf 819750796135940142) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298226494919463764140) (lf 639585917903945736) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671562903) (lf 89619862126608) (lf 10671562903) (lf 10671562903)) (node (lf 1384601) (lf 774702706844860440) (lf 1384601) (lf 1384601)) (node (lf 2023575) (lf 7822320312737077985344) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 1153049057888632852) (lf 2007157) (lf 2007157))) (node (node (lf 1400995) (lf 94568939208748) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 1134990677303361560) (lf 17248559295) (lf 17248559295)) (node (lf 876647) (lf 1144052852273938552) (lf 876647) (lf 876647)) (node (lf 2089087) (lf 855781789896507442) (lf 2089087) (lf 2089087)))) (node (node (node (lf 79791760605869319544422404) (lf 3359031) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7315234853) (lf 138551552344160) (lf 7315234853) (lf 7315234853)) (node (lf 1679437) (lf 864783495485456424) (lf 1679437) (lf 1679437)) (node (lf 1080992018976014504) (lf 1062965521945559082) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 113810124955783) (lf 3342697) (lf 113810124955783) (lf 113810124955783)) (node (lf 11216124825265393434640) (lf 9371846788543219826704) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 132505178579089) (lf 95665565466670) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192090799) (lf 7010528434717234380808) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 972861642219094152) (lf 107212584730648) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723570860077) (lf 7822239225953552613400) (lf 68723570860077) (lf 68723570860077)) (node (lf 119311240331416) (lf 927847084408291392) (lf 119311240331416) (lf 119311240331416)) (node (lf 8523817079) (lf 1062939679261163556) (lf 8523817079) (lf 8523817079))) (node (node (lf 30239724216359) (lf 107214061436974) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342661) (lf 774706003769131038) (lf 112713432342661) (lf 112713432342661)) (node (lf 1597603) (lf 1062972116733624328) (lf 1597603) (lf 1597603)) (node (lf 9445881521099733975230) (lf 1062957271447273532) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 8781695128555888640080) (lf 1335435)) (node (lf 22542605918217) (lf 139651063988282) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165191) (lf 7600923336363444011038) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 1004393986301149204) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793767399558) (lf 3408201) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 25841409253391) (lf 8855121781696298680336) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806795) (lf 783720897055146028) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930637) (lf 129757338239036) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14026940553) (lf 3449251) (lf 14026940553) (lf 14026940553)) (node (lf 2007205) (lf 8855148807692109463576) (lf 2007205) (lf 2007205)) (node (lf 9003002018649834406084) (lf 100063611977782) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584211053) (lf 9002947931467330224136) (lf 7584211053) (lf 7584211053))) (node (node (lf 999903581552427150) (lf 1144021517937393688) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638576082975) (lf 864774697781821464) (lf 34638576082975) (lf 34638576082975)) (node (lf 1663131) (lf 8855365006862502707272) (lf 1663131) (lf 1663131)) (node (lf 8389615675) (lf 936839987327369254) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1220741) (lf 3359007) (lf 1220741) (lf 1220741)) (node (lf 15637749925) (lf 105564055994432) (lf 15637749925) (lf 15637749925)) (node (lf 128107132035271) (lf 86869472444446) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 1044957720103157796) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758734481) (lf 3490133) (lf 13758734481) (lf 13758734481)) (node (lf 131404458745999) (lf 7600815242275805528080) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523156041) (lf 9298023798844391161900) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823949) (lf 1062965524495695952) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268876933) (lf 3506559) (lf 10268876933) (lf 10268876933)) (node (lf 105015642841255) (lf 9297915701458217795608) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777875) (lf 112156629106746) (lf 1777875) (lf 1777875)) (node (lf 141303419347153) (lf 6272631656766815633428) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 794641) (lf 1144021518340046878) (lf 794641) (lf 794641)) (node (lf 140200551768223) (lf 9371864807339775852568) (lf 140200551768223) (lf 140200551768223)) (node (lf 16980353229) (lf 1135020364117311566) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050138345532) (lf 1098971775351881770) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981860438178) (lf 112163273244748) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8560262142083443753096) (lf 7084369471799921393704) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 1071979318001647654) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 87420906365067) (lf 3490145) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362444841) (lf 1143993478645497872) (lf 4362444841) (lf 4362444841)) (node (lf 62127843385361) (lf 1144009971319914542) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574767) (lf 6125057697579801018376) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12282159251) (lf 107212048367632) (lf 12282159251) (lf 12282159251)) (node (lf 34638710399019) (lf 783709901938868248) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385289) (lf 9298059838636526469184) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867093) (lf 8560036937906308562980) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10773348923201055662114) (lf 107213927219244) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1614019) (lf 9372026936926361485336) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1004392885984198664) (lf 1925349) (lf 1925349)) (node (lf 14093884496544365527102) (lf 8707718984583891894322) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 92918464454791) (lf 3522871) (lf 92918464454791) (lf 92918464454791)) (node (lf 130303739125925) (lf 1135039060579942512) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249052440094493458500) (lf 8855337967672552390696) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449960491) (lf 140752455024682) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600842263877932630150) (lf 3244397) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 1080943082923098128) (lf 1466419) (lf 1466419)) (node (lf 1080978823360118928) (lf 100062001053750) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140203907735759) (lf 1153014972222357512) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3959676955) (lf 878307490654584856) (lf 3959676955) (lf 3959676955)) (node (lf 8389107757) (lf 9297978751853001097240) (lf 8389107757) (lf 8389107757)) (node (lf 1007699) (lf 954868682172563520) (lf 1007699) (lf 1007699)) (node (lf 17114783987) (lf 8707718976887310499876) (lf 17114783987) (lf 17114783987))) (node (node (lf 88859811120685952419553314) (lf 864791194952532022) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111747289221) (lf 7822203200455068467230) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 950340894765252622) (lf 7852597349) (lf 7852597349)) (node (lf 141304359002353) (lf 1062963868517138492) (lf 141304359002353) (lf 141304359002353)))))))
set_option maxRecDepth 524288 in
private def p36838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x440e2b284db0ba1440607684e6a1ff40d401350fd89e212e287dc537087143e607784e6a1ef04e401350f58b421f3a43dc91f10f520d648f8834a1e71bfc25950f18b9a0edc3fb85a1033543be3d987b10bf143b600e80caa1d7143c3d88754a1d303b425a50e78a1616ec29150e58a16148a871c3f30a3d438630786d0a1bf142c28f50dd91c2237a849c6850e5e424a86dc5cd077e1c043fd40a182c2106c2ac409f813e002c050474d8c66183c3a650d98e0e1c2c2fc50d78f3e0dcc3de50d58de61be42fc50d38b9e0ebc868c1630335433e0c280df033121fe447887ea19b42bc45d50cb8d160982864c8d7218f24dc49a50c58b7e1b0c3e850c386fa42a2860c5c70efa0e443ee50bf8b8e1df41d487dca17b1df41c890b2a17724b449550b9887642de45d90b5925a227a45ec91f117942ce2e3879b21521f74858c92b215f24b449c50ad8c661fd2829d0531255210e4708842907324b441c50ab91be238449150a98f361ef2853c1850335078601a81e0a14b16ec1f985208db302ac15886d8909f01d431fc84f124a208231ec63f0c7a1562851c7850fed0c1e0ea863f060d42862f985e700b20852848c1d72121427e01f80ca906f238441b509d8156030a84dc03f206a030a84cc6391025425e308866ea12b184c82f8672a127183c36950918d1602ac1408262a1170bcc841d083108d216605885a2819b076442c40c98192003406643418c6a1d441a087eb0f1141c633f82a70146095a81bc19507813c860df8b389e3b06ec5604f1581460a7c12b4f1397ea06a465c4f038b4640d424480ca9133235444c4efba0fe2112778c60f0da63b662f3866e97df032c245c48b0932168a5f5c2211de11abe33e86ae91e7106c01343ef87b614541f7486f83b2179c2f78219002e0c4242dc84721060bd242cc015003a08642f48310902b15c42ac48138c1e19ba3a6c72f0ce10c1e0318216800f0c1c11880068bb3245c47943298d0a1b42003c3131e06001c0f38306800f1d345f78beb1de20c1c10d874d1df6073c5f7823f1e3218b4003885b102a21440ff83291e263bbc76c88591026218c78a82bf1e3a1c8c17a83d51e11001e7788307047e3c64316874d17de3bec78a821b000e0d847844007839e095412985d9000a001c100886f06113c7e2df87ce9e37217440c8eee97d71d3477d83131e122fac78149e1855e017413085e70431214e319873521151f56427892510c60bca3a6c74d0d1e214a3a6c30704623bc40e6823f1e323c5478e872303ce0c7c1898f091e3e3c0c2ff874d10a61a2c78d87450f6e27843ea4853860e079c4294f1584ce3c2413c8f1b04d63bec345885383a6214a76ec6910b45240e83a82fa88130f7c24b840890db15c4291430783a60c1c133886d008207ca436c3070c363c6c13c8f08860f0104790831f1e3e0c1c3a6886c860f0c1c436c3131e050c1e481831f1e3e3c2478d87b70c0a0c7476e81d1024640dc409886d06120c1c1b0835d064e3bec78983d720e218543108f191e2a1c9c1ed87d51e3a0ad43f683c2a0e33c2418e8edd0246074481b881310da0c241b08efb03a609f40f95037863e3c7c78489031e361edc302831d1dba23ec48987630a26145478a83df0c42102423b903692070c7476e8f09063e3c7c0e9861b03e609fc1898efb12063c0c0e783610e9a048c184907110e2245c42e47d58cf6189c35485db11f6249447147cd8f9a16343ea508f8c7219ba846c3df0811422e3f68710a06f0c7c78f8f091e361edc30290370d61245631986709117242448a438191160e02844c6a905ea421e84188fca10b017410a5083924e2192840c211042600542f3826492073bec5f7828d1206017476c49039df6074c1438bef051e085431d8f1c903f207c481507f924a213a81bc71b0e4e40dc78c907d8c6619ba429c0ab04c5206640c8852a0f72184476c5db103e23b283cc67d04a91a2634386890b4541c61339070a0ef0bd483ac84f124a218a839c86305ed41c612a867d05063c6a439c92710b5206e40d8872911741a4445506f87be011c3108404a0db1fb4407506b87be011c3108406a0d3249442c486f90a2249c43750678b76126a44ac917112941960e980470c4207ca831c0410185418647f8849922e212277bc6930166098a473c81911ce176a36cc68f04c11b5636a85df0db13bbe0e7804f053e080241fc937107d040e309866c8203040400a81029dd701343168200988b311477582911ded3116144828b1ddd30c6057868b04c930be31d86850e312fae1358361193d19de33b8beb186219446174bf19242228e48888a297df3bc41448efa8cef19dc5f8864f17dd19de3298655188919d633b85dd0ce93b9e112821d1dcd41362e5904ca0bf112421e8558a0bb1a3c389505b8b9a0f2471e5059a08a068482bc185004d117e20c841b0431116622f854308b1415646c865d925a22ea32dc65d0ba6196a829c92d11b14146231847ea09f11cc25d47ef8b9a15643f785a289cf172c20b846b09ce12d2826c41709711c5e34782648e2b1c5c2f38714a09702c413150498cfa1aa2823c6270cfe1bb2822c15d03060682821c2bd04314106308866ca07f1ae436485f8a07b0dc41bd8caaa0771aec36585f8a07315bc3c850379e3a1c7c78d5035815202b42d1503383960782818c03f0189) (ReplayFast.packedGroup 6 0x22fc28d812f22fe32c432a8796917722e465e8cc10eee1f2c65f879b164e45b42ad85730aea32dc658875f0caa22ec3c6516da2da32e28b9d13d0f7945be48d878c98971ddc3cd85610ebe1e4445dc91b125a22ec4958c4aa2db32f46608777164e159c8b68cbb0ca232a40d4917317e945b63e5880b197e330465481a917ea0de44ec89db037e2b248b6912d1fe20d2c1e1489d898e459a3e5c89d23021f2c59382ed19953c4e3d787ad0bf13336275849a998f163c2d087d29143247c4504cc38d7a45f23e5c89d1e264614593889d1e2645e40e091470ffe1eac2a285410fea1bfc36d855b0ae6330c66689dd13be332466386550b8a10343e58cc5097e118c1f384a722de10d23e5c7ff0f5616fc3e55179a2f246162ba9146907b223c41e5179838245e46614f13913a3c4c8a3517d8d6617e2789c89d22fa3c4a8c1c4f922b546060e0889ca2ff055c0488176a2fb2c9c8be914b834e452a8bec1bd03822b2c4ee89df09f22d248be517b8f560efc4884f13a2f62c9c44e81c1034e06f45fb8acb13ba277c8628f1322fb0b4c65150c58ffe1eac86247cb8d861f2c3b3876d21a945ee44e81c119862c9c44e91799956333466886550ad645c63bb87a5071645363ca8919126b24dc2e389350fb944b65a484f71e2521c648b8870a15f1e942e3839d0efa1f72441d0af11053c4e0ab85cf01d606640c18185223a427c0bb4b4982ae173c0758121033201f4043818320ad227644e88b9969232e244ec89d1e2522b62e686ff0fea1fe42a98785078203bc87e489d997222e466087ab197a16b444e87ff229a2c9c65d86510ace170c0ab85cf22e2167c8968cb121d232d426685d111ae237c49b88e1115a248c8bb8795194a1dd429b83bd0ffa067c36d80cf095943a62e7841709de43a2896c6510ace170c2e7910311be23844919177194a0ef40cf80eb225945de3bc8794a2e332ec2e78b2703360efc896c2d71941227665e85670b5a170c45c8cc10f562c9c8518ca50ef222743288795123a247c46d85d1037e458c2668ac921ef03b465a489d917233042d68cbb229a1eac0ab90f7113a15d4048817706421f3a44ec7ab22ea32d487b8cbd21462c9c2b385c302ae173c4ec89db196219548b8840d22ee13dc6598463113a24dc45684a9094e033c36d819f03321fd41df8183030a15142a98783042644740bb80652259227644e843507ce32dc884c573221145de3d59175196a32f48518ca50ef245e48bb50a38b9e0ef485151778f5645d465a8cb1081a32f4593865522ee1b6c25388ad126e246445487930eae1f2c34b86c3090632ca8bcc9db08c2118c65986c309361f2c05e876f0eda101a8bbccbd164e32c432a87ab0b9e27643fa87f90f0a1e0c1df8ca51942084c0fb8faf0ce61af43b687caa2eb173c37f80ed0fea154c87e50f782ae173c65e89d913b62c9c2c785bf0b7a06646598cb7019e039407680df196a45d46588575012205dc09f90f6a2eb118c26085670b8619541f3840d086a12a48b7d155113922e66548b2722de32f43eb8cb91172203a8b8c4bd0b9e27644ed84d1098e32cc65a80ed08d6066425a8183030a107c8b5c0bd004d22e63bb856722e2055c8b585ad0f2a1e4432186550eae32c48a685750f4a171c0ab916d09f202443ee845d02ee116449a8417025e0f9449b8cb51172235c2e884c11966438c65b85198a0e14628b7ccbd0eee32a45938cb90ace45bc65d865122e71e548b8c7a50b8e45c448c516f997a32a459387770f4a171c8b79171926e24d43ee916d229945be2b385ad0eee171c48c88d70f2a17440df84bd22de2b228b6c15722d945be32186550e9632c4361915aa2db173c1c183a1033e03ac650516b8f4a163c2df8cb30b5a171c2e781bf03360664564838301da1f7465a8935098224dc46b85d0a2d30f9c80d5167881a10e28b2c3e70869458e26a84db099a32cc65884e71969207600488d5103944263b79108a2c302448afc4f90241457620b90f2a2b715d40488121014e032c021803f08ae45662aa8176a2af238445f5155926e22b2566c2ed05d62b328a9c0370185432e0eb90caa2a30e9c8a149118b9a24428a7c52f0a5a0cc2871c50b21c5429628590a4a28f07048a349118ffe1c043fc490f9222243a8a6c1bf1591147e328879487f30fe428f486d8a1616f43b7886ca29707045fb51498bd6009a8a3c1b916a5442628585bd221145162df87d0a28707dc198514189da41325a4c1bb169144fe2859108a27b1e44895d12b125544ee2b785b90a0e04cc3af851b2273447c3c851258a0e04cc8925137828a04f401351358c9e10e2899c5bd0fa544c623585a2a25f1c04408512d827e009a890c5b1224144ae496891aa25320ec4708930a2431e6c3bb85070ac21d7c89050fba1f61e32893c507224b1d7c28d51238ae6439a868c58f0b0e4342890c51b117622fc49688e1123624e4498878d0fb61c743dc511f8cba246a88ec08700fa009a88dc77721654466197911786d621e488ac92d1105444e28383e70a2d42fe3cd90be90ef24dc43b47078e0e443a888d0c71231230e49b88c30a79443e3bf87830bf1443649e88b3922222ca885c76f0b7a1f3a626c561189716e4283875f0f7a062c28d4b27989631340dd8355164d312e62581c1189944260a18522a20f15ac882c64f0f29)) (q (ReplayFast.packedGroup 6 0x43ee036865521f547363be915ca397188484648dd9166237245cc4c11dcd148e45c83570a454726321878ca38f115c1f28518a38b1a1436951c3877a066a8e0c6c309e6126c2ce87d2a37f0f9423f50b987ce16bc85c8518a37b44e428d51bb808610128dccbf50f7146de2e3814d0efa20c449f87daa36b129c88687daa367029c06351b18aae066a8d7c785077a1ff28d6c055013146ae3cd91a38eee468a8d4cf130b45469e36f87dea34b1e6c3ed51a38dba1f6a8d0c03f0185467e81f846d09350c363c0830d0ea946762c087daa3370fec22b5199927242ec82c51978cf617f432c86ab11c623c28cac79b22a31ddc3ed48178a0e117422c840b07ca205c32e8516a16f42dc28b415f82be45428c9c7a523231ddc3ee518f882e12d28c6c40d0951462e2a381a0a313185c3685187812619ac09084590086461605380ca924b05944925055a0aa145a8c0c19d0aae16843fe517fa21a129a8bec4ad221a1f7a8bcc5190cba45d646c85d0925716bc1f3892b0a3145ce2069134a2db057401351638eee45763cd87dca2af167c25d5151861604b2896c61d0809447e88f8516a24b11ac2595103a066420c17e50fd88c612a2861c603206542060ae812ca0f318ec10c48cd903a233282dc613080941662dc879f06f21ef2821c0ab01953c5634782629dd71eac3fa4cb199621fd2773c463094d2b3686f80450809278623584b4926f1b7c1d387e0925b00e401e8520924f016c2ac492582be009a48fc5ab22d922b68ba88ac923b173c82c48bf8aea22fa48bc77d22a124362e7905a921313b48ae490585be2b3247ec5cb21f9078630681e091f316e486140a18b9e028247bc1d7210123ae0eb89e091d3073478a48e584463b9a470c2271dd5223e0e7907883fb07340fe430983aa410a0e8c1d106110c160e883048403073410041ff839a07fa12bc1cf04ad094e0e7825284ab073c12a43ed87b60fb21f8c3db07e1077e0e581de83cb072c0f244a98b8a12a228dc5070a35145e28385168ba3170c2e847dd8b8e1f720c9c5c903251f7e2e387de8fb7171c3ed47e38b8e1f8a257c5c5095d12b62e284ac894f171425344ab8b8a12aa0f1c1cb03c507760e581dc9113223c44448c791c2231a418c8e1106120ee470883a914b23844524009922e0022412c9171049232e49388ca9127249c4494847924e211a471c92711f914f648f853c824b247c09248d5923e2472341c92d0d05229e49688a6915724b445548c5926e2312440c93711012236446890c91a7223447b48b7911a22da44dc88d113511a646a8468916b235445a482f91aa20ba413c8d5104d20ce4848832919f249446748d1924a2412415c92510551a0e47c86828bb723a42ed48cf91c6176a466c8eb0bb5232e47285da8b0b234c2c248c9919e1612463c8d10b0923164658584914f23342c2453d918e14f2418c8c90a79205e462853c88d3229c234412590620492004c817001143de2e19102a1c715c42dd90e2a1e7055c0cd47e18b8e1f8281cc77920710fe62de83f89967173465950858aea45fa488c7ab122141c60e79070a09f075484246d983ae1b62618c1d71861117e0ea845ea097172c827471783ae1c5a200c3df0801101e1ef84068eab143c3aa4ee583ae412a096c511025907ce0e981f2842f075410b421983aa086212ec1d704b908560ea821484270754109421183aa0842293c50b0a4d148628585208a4b142c292447587c611d2201c3df080510161ef8404896b172c25a442187c21082132c1d704c9097e0eb825e84c7075c131426183ae098225bc5cb096d12ce2e584b28973172c25c44bb8b9612ea3fec5cd0ff91fd62e687f48ff317343fc4007800e3b92188c1d90621067e2e7819e8333173c0cc419b8b9e066a3fbc5cd0fed1fee2e687faa1d71dfc8754ef783ae3bda822c5cf208943460aa81768343173c0d050cf8832156285ac41709de1172856cca5004d06762e7819ca14f44443c84cbf806e025a65ec3bd21a132ee033816e997313d422b4cb78bd219ba65ac5ab0f361ddc8b6476b829a0cc21fcc50b0ed60fe2659c783215932c63b5876521a932a6359910e994b173c8674ca187ca115a5fad15712612b262069051086e42d445549db8c2a19c24ecc1f71f4d24ae85b84349177447c3c945238a4622e206fc0df01ca009a2adc56f0b724492291c8bb197a1f2c65f8b270a46150c2ad85730aea32e465b8cb10caa24ac408867519520de4804492b997e1d7c2838ca90b8617342dc817d06f21e7c3de892b125224b449b88d9119617442c284bd098e11848798cb491bf116422b86110c6e19ba291ccbd0f9632fc2dc8b271972159c2918cbb0ca2276446f88e1124645dc1a58ca493b3170c2e881bf0352458c2668ac921ee2fd245fc4f9012205dc2aa845c8a472c9c3e58cbf197a22ec45f8cb70b9a16e44ec89db037e06a45648bf5225a32a41bc85230b86159c0ab8ca90f3e1ef4495892d11b2174425e891b0b9a27644ed916d0ef232941de87970336067c85386430caa060c0728cb1223a009c8bf804508b1148e65081570a162764593875702860d2c291817722fe439c652858f00fa32c465981f703320844268811d1f3d45b62b3917299831de43c848bf8ebe141c2b385b9037e06a45648bf519520de43cf87bd125624c449688e11236) (q (ReplayFast.packedGroup 6 0x12a252bca5914ae009a6cfc03702324bfa6cdcd9f1b36131c6d64b5983762d626cbc4d51b2d4dbe26184c91b31365e26684db1b2d367e26084d11b3d4db637d841d096546a62df91a8a6d7112c309803d080d4da62aa844302ed4d9e04888bf02ee19942aa908d08ad4d962b284c70ba14d8e2b293618b5617429afc4f10e894d765cb90e31731469e3d291a6a6b7017497a535982c60ebc0cf452b927a24fc45990dd094e14ac2e853578ae6021c0a08176a6ab159426d8934a6a702ac1325351807a184c2258404a69f1a2c30d827f0da54d36328864f18f94d2e13e804101954d260dd8b24a68f06ec58f52a9a68a4aa461f5345835206ec5905343933206ec53a534186220c9299fc5bd0b7e423299ec6190c3a1f328bac4d122e93b7e1158225045e3b7a99dcf691f7209a47ba4f6984d609d47b453398b7e1b243e85337994e06ec5a240398072027299ac61b0f994cce0dd8b46a663159c26a9242a65f1cbc409532d8042004c065532b94ea193c5274f7fa6563dfc13c8f6ea65709d413b8feaa55f186c0f9524da49a4abc52884d514954abe26d84d114b949365388a4f0992298a7e1cfc306ca0d747dc4fc39fd20d847e14aada49a4abc0e281af15594ca640083d8a64f00440615293a5262de2992cee50b454c8e2d685d0a48349043ca53218d1e097a98fc1a9037e2ab298ec1bb16b94c6e4ee81bb12d14c5e98b8ca2a63340d496980c2a62f06ec5a1531595a606dc5b353138b6e0632184c63b061118d631a8788a4b31f5c91f9258a6234c4426b84e117754c4654f84d5152d4c3e3a5869706f21efa986c24906ea3f02985c66b24594c262d485d0a60f0edc06f53058b5213542e853038b5213442e8530180864bfe05380c4a5fb02ac06252fb89fa4be63a584b10e854bde0ea81d3048948de2c792370a494bd610c87830c761ff2979c3f324d132c63e88cb10f9d4bc6361874aa5df15f425352ed833e167c2aa84baa5d713e4335845c840f081c32052e98f361e4488887daa5cf002c06252e58c7a0862971c501214a13fa970d04525be068448e859f083e12d296fc55502c212d496ec473004d4b6e2cf81a0a14b15c485252d98ae2117296bc5e70cd94b5640183b707b14b4e01f80430a4145fe373840d08c645fc3f140dfa55a037a658c7ab195232c2968c60f04894b3e10282c081bf037c966d2ad033e06740b09056a597443c3fd52c981c2039c01352c7811201fc01352c58f3e1ef2961c0a701fd4b0687787078fee1c1c3fc52bf8126048295ec093239d4aee469884ca2eb0f9c2d39051115645d244fc40d086a227c4559050a5731e9449a52b78b3a126a95ac0af0e2d4ace2a3855508b54ac620f80e909694abe58881b3152149a604992689dab1ddc76a52ad830605740cd51f9a3f20fb2840c18321014aae3c8912b0f814aa60d18bd4a54f06dc58052a58b7e4a8e36687d0a543196403a929f904e23d28c3c4f9230d4a760c185a2a53712c427f5299806e031294bc4c1252b118c2555293836e06ec56c529183762dda947c1b703762bf2946c6c50fa145b60b0916ca4ff03ac0ce4f57a4fe3d5a945c3b3251303ac0cf52878a8a151c87851eda3da1e52942c3d9076a1c4a941c58f0b1a0edc8d89281876e1fda45dc5611176146a93fc18b201149f63cf869f0f7d49ee07c819ca4f318ac46652778bde1b4a55bc1c5156d49d64638930a4e71de491c4fc7873209247e352718f661ff2937c2b704b949b635287bea4d7118c46352698cd613e422c526784d209dc13a8fbaa4cb4984931d26307560e84603526397f20e8c6695261a4be0e741d48bfaa4bf0e941cc83a7183111362b3844ca4bb1b14142525b81de048292cc77d16f9495e8888794a4ab21ec929c93b215d43263f090c90ba111362b0856f179110fe226843f0ab1494631b86350ab1493e2d3851a8ad32f342b48dc4a4972f4c9258c3ca42f184490b5207a40e05ba49ac9350ba149366098b8d03562b72925c1ab15fd49262e785cd07953b562d391bc9da33b443db8ed4a48f0f9c28c50a78f36429c3ee5245a1ba1742921c791248342ac2e8523f8eee1de45c0523d8eee1de4691523b81460a3412949418502432a43fc87f128148e62b0875f0b6246f291bc547033548d681c9233a22242ba918d0c7215d48be4398864a45b105c276845ca4571db43e65229903e1aaa913c7010ff548963cd83a320b242c43ee52238dfe4492910c7010ff124d649a88d6a43f16fc361849aa43b1d7c3c84099801a026290dc6df0fc14866057802691d702bc47552178c1e1f3290ac0f90975484e34782b104c148463d283a10fb9483e46a9038a41b1c0c905c4e9096d48261f185a2a40f019c22c52058dfe12ca901c3e71fe5469e1d091a6a4031ddc3c846698cc619a42fc51ff8d0a17e28fec2bd0e2547ee31c800b042d47e644d884ca3ef1c2438285f8a3eb18642024421884215628f9c8bb0a2d47c63cf88c4a3df1e348f6c831124547ae29e893a9267222449951e9814e030a8f3c55308b9479620b84b28107020c0ac8176a3c719443cb51e18b02120a8efc2b720b932a635e8ca8a3bb118c46251db8a8a155c0bb44038086100a8ecc40d1dcd45e62d3855d09a20f9c8bc51d781d2009a8eac1a123a703c407a80268613017418451d18caa45da8e7c0ed0241) (ReplayFast.packedGroup 6 0xd1c182480d8b9e33e460181af16d90c16406832d063a0cdc182890d9d1a062c712480d865a153c2a8831327720d12196d38927c20cb4763880d068e0d2c486821d1c8a0f542e79402921b4e244068347065a17342e783c7060a3952406d389065a4f842e685cf121a087472f880d079230ba406d389065a243410e93e11cbe2034617ce55053221c2486d389065a3b1c9f08e451c62243440688711c7924369f7890c901b0f5c9fb432d84360cb410982110c7201644068e3f180b08bc6ef480d843608ac11493f8865b086c1a38337060a38f411582291d5e4fcc6f743058b9a173c60293b327aa4f72152c63b0425041615293b502090a961968de1054a1ed49de8eb8854b4e24182832d020a376c2e585cd1bc21c5470b8105068e21c2082c5cb0b9a0cb46f087150f6a203408293b91da63ae473f82a5079e4f72196c3051c1638349dc8e8d1c020cb46174e0d860a382c1a393b51c01381602e82109c033a34438832d85220a2c729832d1cd5378618293891c0a376c6f08e01068e4ed4706829110e137869c483051c0a376c70893c5068e4ed4a008871052237841178e589c234f147084e1785220a6472f4e11a7120c147028ddb1c360c7c70882831da138469c483051c0a376c70d831f07ae1cec73193fd04fa0a449e04ddb8436385c6ed8e110c720d1c1094ddb843608bc6ed834727e9385e10d805d068e0842702d3890436385c70293b9020a4f349ff93b7209e18e431d8749023a50041e793dd053214eaa00cdef045e3aba9ffceb927df0f3c14893dca79b1ed42e6880aa76f39349db8e54820b38143da93890b9a0cb405781051c36202c9f753b786be4ece9d98c05a79a30129d9c5cd0b9e4f74608939f875634da70dce1b043a088c6ef4e1b9bc208a47184e05860a4ee47024e17860a173c2e581010f6a173470d4e059c1a0f3c70293dd0522385c9cf8e009c0b3834702828b27b9386e4058e1a9d5b19ec3554c058b9a173c6028cdf072e2fea602c5cd0b9e0e241c58c04860b4edca009405060a21c4617c7b50b9a0d1c40593fe90e317342e79265180a4ecc66c4305a76e1ed49c48e8d060a395410e82251c7a3abc18f8eb50f6e3ae4758873b27790c169db94011cde3a34a0287b52712099c6178eb320e221744308871111a0c1475a87b71d723ac49de871b0e761cfc7578ead1d03128c823430584360c7c71e8321062e08ac1148e251d024fe40918361064e0c12617ce8d2712172c2e693e1185e3ac43db831f1d69501614b828d1cdd50069db80cf2802385c9cf8293052e3952a00d4010f6a1734a028347101550169db85cd0b9e4ff47469265032230129fed4050b9e0de49fe540586f23372a00d3b7019e4e249f793e11c2e4fdc9ffc34706964ffc2e7940128072ff467181af16c150061b98ea8a7ff173c66d8bfb035a2d7a763ce3b043a394a731ce5d0f6e398a762cec50f6e3b1a9fec1a917f54fee02c8214a7f3084c108863900b237ca9fbc21b1c9208741148e651bfa4fd602c8210a7df09fc9f753f380b24fc631c82149da33b4475453ef9d520c7c76853e1a7c20a149ce939f27214f862e585cd276230bc9c8d3911c6208ac72c5391844a087471f4e459c620a547225389a7224e229ebcefb2775385e70b829927ad385e70b82971d654e269f09388a7d715946ab5389a7124fac0d481a327db0d5c5cf53eb8b9e308c0dd835716254fa60e081bd15614f865f993a127c12fce9f38bf306924f8a9f3c3d51d194f8e2e793e327cb0e5c1c8838b180d4f8e2e685cf27c6340c1c48c0ea7c717342e78385071e30629f0c5cd0b9e0f1263dc01b0bf12fce2e685cf17ce17342e78bf317d20e8c63d4bf38b9a173c1c4838b17e54f7e1d4839d18214f762e685cf19b62ff41d18ce8865b0abc19653db809a4eba9ecc39b1a6d4f5e143829b052a38341968e54a7ab0e7c1d08c2aa7a718ec10a53d1908e219417b53cf837e308a9e6c5cd0b9e0e541c9838718314f0614385cb0b9e39bc14682891c1a4f0472a53cb8b9a203a9e4c49325354f162e585cf014e4f12082c5cb0b9e015408253c78cfe095a9e2c11901f94f0e39186270cb14f0602e80a702094efe08380c4a77b173440353bb809e0aac9d753b98b9a173c1e353b78b9a173c1e393b5868e49229d9c39b19bd2f9e6328be7072e31aa9d8c6330b961734342872f0e1d4ebe3178200a75b028c9bc53ab98564ea60d48d8aa6ef19fc9bb52658b9a173c93253a78cfe0a3c0519376a7230d4c1aa9390a74b1b1440753a383462aba9d0c34906964e429cfc5cb0b9a1a3c31d8718a73b172c2e6868f0c661c629cdcc7906f231929ccc82510cd4e5e32c939591a6215a07ec05501f94e469c69390a7274e4c5f68b09038a2a9a9c9d393035e06cc5445393967206ac560538d83464e329c8c5cf271f2fb40dd8b08a71b06a459c538b81460a349bbd37705e54e262e7938798e64e160d48be89cf718ec827432d8b96173c196453b850e172c2e7828b052e39ec70b832d815e0174082432b865a14ec1955383815e0abc130538184d24dfe0169032a6fb018c02e84b4a6f7418435551fd8d0a18ec39984b123f94de633f828f05ee4dde9178256a6eb013c3169373852641d617b907504014dc62e985d70d554bfe44d8828a4ff0ecc93f4dad8dce1f7a52cc40d098e)))) (q (q (ReplayFast.packedGroup 6 0x390a359c1051cca087411182251c9237f463d8ec88a9f09a471d427b879a173c2e6827b078a38344058bf3066e0f1c08285930a9a153c2c38de10fa60c3484887310e761b0c35e86b3058a190499680a70bf237b600880ca9bc30f342e785cd04f60f141c1831f1d6a4e825f9c5cd079a203c70643d19d3e09dc71d427b9bc22fcc10d810507a237b413d8eb1212239bc1378e3d1c9b0104957427b84e609ec7378e3d0156098c0208e478bbe07ca1e8c3d11bc30f346f08e8c97e70f345f94e3f84721d1271bc0ab04b937ee30a8df7808207ca6f0cde1069617346fb8dfb036a0e5c5ec4dfb8b9a173c588838b164937de2e685cf038e06b4609838b188537ce2518bc49bdf06e40e08b1c9bdb04142e7914a9bcf0cdc6f2c639042535464e689c9223934062b5917498f718541208c0d807607ca601c23b18051646425882700e10e0603a820f904e212a106c5e70da504169c4821b041a0d1c1aa820f07020c7c18b8e1b180a18e430882170cde01740828c0d180a0f642c88c178e820482606cded045238ea2c8c5cf181a08a471e85911c6d30362e78de71bde16461ae8aac820b4e241c0831f041e386c10d820d068e301431c821700ba005400586110cde041415682850d8e1cf409080c487033034107820d068e04141e682872712099c60b8d0103a607c4189827d1aa208bc2c882231c9e394c7268e5d06c2398c1c045918a9e164c3aa820d068e04149c4821b18f63a5c31c82170cde006c2c885f898f7153c2c98755181a08341a381052712086c6f28ed11d8a4ef431c859118f6085a6f2cc0d1ca935466f68dfb1bca37dc6f387b706c20e02680ce1b050a0ab46a882291bda37bc6fd8d011bed354671d8e471c79305e107820d068e4e2410d85930a9e161c2a082831c36075460286390c1e085c337800b0036397c35b86c70bf242343aa831521c930166028df3045238fa606c20f041a04149c4821b0b26161c3e787d307ae0a041418c17181a30161158c04981b083c9c48c0d045237ca692c6391891083e6a8820d068e4e247558d251d561ed49c4821b041a0d1c107810507ae3b4c9de4eab841a083c6a88593020a161c75583d71caa1f4c9d891489d5735442c385930f9e395610683551ca9083e6a8820d06aa164c2c3820f07ae1f3c72a93891aa2083410783d7068e349676882831a4939562e7825984b23104722c1bb164509660d181a917ad083e7228d51041a0d541a381052712086c2ca8551181a089412c92491c7a083c72a4259841a0d541a381052712086c2ca85511c76394c107c1d303de0c4c18e8059025a085c7558259041d49267228d51041a0d1c082938904364f1472382c1058e0164757c63b042d391e2c9858704fa0a0472387d31a02390a755c059042e025c31d820f01c20b1a606c20d068e38fc74b8eaf05063032722cd51041a0d1c08293891d56076c9c8821b00b2085c31d822b1c8a34941eb8eaf181a45269e28281058d30362c985871d8a1f4c6064eaba71208341a381db1d560f5c6924ec79882068c5eb4eaba71208341a38593020a354410d858707b23b4c9de87d30502305a722c21b1d8e300c74b4d51863e354419085510b2a0c5c096831f041a0d541a381052712086c1eb8e451da64e440ea8eaa9da7300c39a93c50591391610683d7064215442ca8317025a0c7c1aa8347020a4e2410d93bd0eda1f1414281d7278a3aac9c8907d0591354610683472712349610d8e49043a08ac7328c031d9134063db8c0c98931cec4094c2f88a2026a60bd3b10e7642641614c0d8b9a173c6068d011aa20ea460b4c0d8b9a173c6068d2507363122606c3a3073a30322c8c5930b221bdc34a43818702223a486c1a9135508361069389121a0c7419085cd1c8a202c2e685cf1d7239241e28337185d243610685cd0b9e2434722880b1d720f141a58e0d1c49243618f820d2712086c486835b1c4a3ad61ea93e7066e3b1a486c5cd0b9e0d2c1e2890c9c4b3894759c1a303522e7a107c5eb041e009a755c03700b2025c10b80b5229139fe31c82169cbf15342a086390e7a115c3394e59842e0b1270bc05900aa0b12706c3d51d5108361e98de10706383470b81050a9e1544722831f062e1db43b3834503aa08342fc903b04b60a12722c5930b9a161c718c7cf274a1f4a70bc5cd0b9e385c6148c1106f2202c7544e179c2e17342e793aa9c4b173c70fcc2303762c4a70bc3a31c2306a46974e0d8b9a173c5078a49074626aa705cc2107ce306a6f0c5cd0b9e4f8c6f093df1c034f646154de1a7c617342e78c091a26377e1d18cfc9bb741a48384c2f843a3992601c63917ff016410b480d8cfa095a29dcce303522ff2196c5cf1b120c160d48c28820b4e2410d8305101a041410982110a7618e402c924928010416196831d063e0c4c4068305020a4e242c985cd0b9e161c5ff83c907ae1f3c60181f71ca6062c70f4c038b9e34840d48c0c97ff2ffc72a8225052a0a247578eb3273a39ba5ffc5cd0b9e0a4492f92651ca6393c1ae8d028a770a64152853a901b0c1419681052712300c2e785870a820c7c18e90e5101a21c472a8eb51c4a088c1128def1d5e4dac755851517fe06a4679480d8b9a173c4064c03843617342e78213042218e402c831f180620361e485930b0e0d541eb87cf1019300e4389400860b) (q (ReplayFast.packedGroup 6 0x40ea92bc7772322194492b54238422084c030863ca843403413a8f8ca83f201c1ec52778166099220dc41b10293e3e2f092768af309d47c744878d16098a240c4810af2121aa0ed41d07460e6c691541d9a9a0ea467f505b888a416aa0dc561224d506602a80968f231ddc3cd8790a8271e6ca0954178bbe17bc3b954158c3a010c8465413a2ea458aa08c5cd1dee02ac2d187b304c5503e30b86190a4d26f62e489bca81b15842b58da0a817118c26086e70a561f82a04c68b04bd501e26093088f73197489340e981d204823c8c7b90f21501605580c6a3af020409040e381c6475a464c8bd1191483e907892ea80713c425b54018c2e1dca7b6cfc104ea3db29ffc41f09754ff60d58b02a7f31c0c07784b6a7ef172c20b8814a7e7200c1ec53ef8caa16bc1f3911ea7cf02bc16453e58b3e12d2903c3e50a2a481a9ecd3df06ee09249ec53e391020db29f0c3a112694f7e3cf93cca7bb1adc2fc53d992660db29eac3a323254f361bb926ca78b13046ba53c18f3624d29dec41708e5415626883e720aa17429dcc4b70976105c28153b78c8611729dac3b526514ece124836ca763187c3e9492d925a05da9d5c2ed05e22b129d2d12b0f1d4e861c783891a0507269f281c918314e763709294a3c324141728b269fbf0bb41738b268af715ec8f047b9a2561ee27d8c6610cce43ba1afc7790eee344a1aec35d1f8a3f7c1b08fea86bb0d7c7dd835d1f610d7e1b2835f1fb54e461f0850d0ab1480e05a80bb004d43462b9813b21a1447e2b0911e8417039c1059202a71314fc2a58176a703177c2f38672825b0554096537582b20192706c0e7083638329b9c4f124b53fbe1f3865520353d2e1e983d51e963f9428a8feea2b3150c8ac520388360192758c09124063ac20e4c38903914dbe22e84570c26423285bc055006e026a7f0c7ab0e021ffc3fa481b9f9e3f841b090028f2f141c2d788a68ec315ac2da83e70ebe42dc21a407b8ec21d6c0e8881b0bb501e603c800100f51e3e3c7852d0f2d44363f0910d252947c62d785610c9e0f9c88fd11f0f2d26f60bf91f0937726ec4de8026a6d705640428176a6d303bc8c7c4ef231d4d9e3bb87a50dba46d289cc5b507ce44e29a5c1630772067a997c0ef0e1a12e295fc4f9257d4cae2bf9190981f16bc9234b318ca2193c59841c9870a0e2c60741b1839206c40da8a9c83932c740e48a86a5d308949ba52dd8eee4ba276ac5671da949f62da927ca20b159488251c18b7e470285cc55f217124ae2af892a9d67069c75952af87224f7a6cdcd971b3549be266936e926f1df449b526582ba0662931c229270149862a193688ad311342b44509a4c61f5c93044698ade45da092c50902490f761ee84688f83169c3e043698c3a0da2860c79b21814926319932ea38702ac9a5490982c6470a0f0c5cd1211072e0e581e08ea71d442f785e90e261d4c3fe51218b8e44821fcc57107f149163d2838b232148ce25c84b7083e4b7289ec7830efe43bc86a87f8902b142c40a51398ebe44e428b44a7898e103425350a98eee44f4854521f897613ea8a5c3df07c217ac2f1857122953f367e6826b1ffd480e2f585e30ce63b1433751b9a48a24c28bac93921761ee2815c6a12055452e22a8457012619ba721c4f51c8545261ef901d8ae6050c2904f5fa03a1c7c80f4ef39c862942769c71109753b462d087d09d934cac5384ec589f2390a75ac35514c1239676f88e51ebe08a47794eb187be0f842ba845a94c306a45304eab8e7a047c76f933a9d2f068c4d94e8d817e39be0db895a9cd713dc72e4e65a6a60a1272fc4e91cbb0f7c1f1921e9c870f7c1f080910aea115a712c4f11c4938ee25f92029c6b15d49b34e2587c60f849024e1b8d8a1f32602c1a913712c2e0dd897e94db06e44c84a618346264252aca2707ce28ba438ca6114aa0f9c536447381c611cc25a47c18aba17422c1c5b12372146a28ec6430e850da628e840686cf0da42c183668d1b18cc34685f88f771eec2bd87c08d6702bc937454f8ade1506919917687a30f4473582751c690f46135854e820b4e2413d810507a2386c9c8834706aa1acc1eb854117e638949e293b1059221c2359c3d10d65153600a80c287a309ec1aa83d1020a15062e7840988122c2c0dd8bf6881306a40d18b5287a309ec1a38bf3043604142048541180a18e410b83d1001600540634541843609ec01b805906aa025a204cbf3043609ec082854d0a82102401b811f00b2300c10b85dd0bce18ec1aa809d08aa125c36986d7100a1d22204c21b180a18e410b805d02421cf440943d18c72183c40984971cbd0cb60218619081109ee082827b0a460cb41e88e3b04d609e471a90911c850f46082827b0a460cb413a826907a242447354e3d83662a4a712ce3d04ea3a3237bcc1f1846130460e45938dfa1bdc2fc432d9cba041413d85230b9a0c7c71281f30c36164c196880b1da1389618e827b0076389262fcc5f0caa3412712c5510a8205dc7124aad86ee2ab2731c1a9184921c62e685cf24ca21c4731925f073e340a731c5cd0b9e21c492f9265181d39761ab827b1c49250605589409cab1a542fc4e53823e1d12727c96b0376277a724c04f26e523860e688e08b27164c2c387d3063e2fca706c20500c937f602c809697e72fcc1e84de1823e030a5f9c27904ea) (ReplayFast.packedGroup 6 0x54423991091af6158428394950b9221dc461840b2936527e1ab8c72a9371de40a881a7146628dc7598091066207d49ba82e3293d52560aa813902ed51ae7598091069611cc884818f09f251ac2ba855323b604fc9b753cd8266146a456c7ab11594e8681a80caa33f0e0c3fe46638b7e13d404990e307e61d9422c8663233e19a289ed0e50a4e15c483747f7a27a1fda1ffc3ff0a4d4cbe26d84d51aa54cae88a836ca557131c6ba52398c3242321b4c3e714b5077e30481de808b01141b452238ef2441a3b8c38f0ee120c63bb887d10f620c449d932aa29b223442b512d8a4244b48724e358e7e0482073c7772299038604884f922be38d407080e722d6456a71ac09122be039c27c80bf240602ec09c8e34a3df15d4969513983b207541a25133872e4e82893c7ff0e021b0c27b8746a23f04d446650bf84464f6a105c417265d05960408165041538463b7913297e303bc38188fc902f10d43dccbf1220d11ce0d3847303523622239c1a70b9211cc89c85070ebe158475988170352361445e8d0b02a21de43dc84eb09ea35cc6ac840d0c9e47ba3dcc5610ebe16c43dc8d590c9e48e23dcc5610ebe16c404885750f71205e23991390ac21d7c28381a709ee205c8f881a9117a342c3bc8e1112323302708c1510b92431c46190bf081610349118d8a917b0d2c759481788e613dc75991390ac21d7c2d881a70b9202442ba88bd0352342c0a887790f73205c321878d223e246c09787b8917b3acc2ba8091227215843af85b1034e056c0bb812f224e22f449790591c2148e63c6891b0cba42eca4a912703161eea89cc1a71d6644e40d48d7aa27311cc89c91f31022069c1ab81430cea06a46c2934d1ead488e9118d72a273069c239834b23e644e42b585bb0ae60d5c0a190e50eae06a46398d0b279a526a8f9c143214947c60d391398352356288fd159223e115a2c1c35718e111ce0d181a708e606a45cf8d671af616e489c8d850d3e160c68587790ac21d7c2dc92ab031648e22c1c75f1b0a47c46ac857501221a7c0ad835102ee04bc2c1513988e6069c0d48d7b0ac21d7c28385b903462e7c2e494a11a1605443bc913909f202442ba88170c861e348f9891907ca230c2058456a2731de46bd85611ace44e46ac54a1834e068c1a58b9ea93b017410b53cd923642ec82c8d2ea28743440134473834e11cc75981a906ae0d2c6b38d8518e6342c69781510ca228d451885b902f617241bc879f0736527493e91d122ee24a44988d590a5220fc463819308c2118c067918f1ae511ce0d38eb303520d5c1a581431ace31cc68584731a5d26f60a883a5228511ce51a8a31146628dc2b985b90f3e52748e8949b1ab214a427c809126d643448ac845707f6009c2398d7308c626f449493cd293f480c291549d8f3e05441bc817b0ef20e6c88c83030b72246448d883f10ee220485d819306620db482c93cd0f7e07dc0fd867d0146095c3ae907aa93747448bb8d590c8622faa4cc6190c2e437aa4bc03f028d525635080bf0a45524e2b7877923d950ee2a985450cd650eaa48d0a50642438a4f0c4eb13c133a61cf8ce8a91f03bc25a548d89f211728dfc463237d522e327865518e9350e0dd8b829a7b179c3684d399a72136c2638d429a7334e42668d3ca91313446ab54878ef2490a866d163219a506aa15d0dd26c917ce2f986d0a48f0ddc3df492b8ed20c323d1c4d3125501ee2d785610a0e05443bc85c90caa4fbc8e8942b23da246448d840f10ee431c32e832f2322491c3d1807aa90b015401351d18ad64742a41c5610ebe3302a40c48f0805391e02080ab04fa391c13050d780fa480a669c75f21ad0eee3c283bb225d1dc61c98cd287fb1dc41fe8526a3c31da43aa4fdf918e221a482c90523c23f7c561511f87ca447a90ec561243951fe00b818681f7017407d51d9897e4762a3ed0d928b1506e2d8941aa8f70fcc2b888f30102115aa3cc56b0c9e103428391eca487159c92154778e025162a3ac4f90e9551ce23d87bea8e3130487e4ddf8752377a985c6510c9e31b203dc12300f5433e04a930a8f0f1e1c867546f85d6323aa36c27d2809328625e8ca0915b1ffc456546b8f561ffc7f083c10fed51a620b84ef26dd519e3b687670bf132ce659866ca3e715848f95465850a1a5c241545da0de517420254638ca21e3a23ac69308e951862629050a8bf079c1ad48f387c223caa2ec619050924ae2d7864f248e24ac32e85371236441aa2dd3ab193151663c283bb0ff9515e29888a6a8ab19ac3a2545384d23df2a28c60f0cd9513e2318796a7bf16d49ef544d8fa60c3481d544ba89633d41768c56a8970b4c16d8c8ea8931d7c3de544798ae0b345935445840a0912a21c7830ff951063b6876721b144be3fb912f0ff94f663cf85b527b150fe21f8672a87b13bc826528d8f561ffc946543b81261172462c46322aa2314a1cc5311dcd50de31e8216a86b178c2f5866ea86717ac2fa8789272117b62f285ed0cd950c62f185eb0cd93b4e2f583e10be20f8c769542f8bca17b433751bd8ac246f2a16c4bb0e7212d299ec0a72679478e1c191928b0715842c1941b0f3e1974633891b23c54cf602a80faa397011c8e551698c9e45a2200d33d080150ae3bb87a50746453276cc5df1db150a62288674a84f13bc92d5425814e03ea3c0c7870f02))) (q (ReplayFast.packedGroup 6 0x85c030855883cb41840f253d78896541a0f1d3d703c52b4608784a315a14fa60e08c3ea79f4f3c0d381a503522ba29e7d3e9279e2abaa8ec015001a026aa8dc015001a025aa8cc71f1d5904de0198136aa2f0cf4601551582ea114c04f5513814641c406c882f10bd544630181e2aa1f215c430950d8402001412b550ba602367c22b54c982c65324a84c5a10341541e3098672aa0b15d44798027010a115a93dc3b324f5540e648950303762cf2a81cc9106aa070463b5501876e4ca20c9c0ed09e2064aa7fc8d7218e469aa7ec055258553ee08e94f983060662a7bc0f9269547be0ac8e3d81ca0662419c0910aea16ec1f990a509ea47bc22b813b016e23ca1f8c3f1153a06f45cf43f1837e07045494137826e20cc1f841b183622c4c71e8b9ea9eb3c442178ffa8c3b18748dd54f388e212ea56acad505d60bbc6724ad595aa0bb456754f1824e061aa77c143210953b60a19264a9d7190c920c567248103a627780e8a9d302bc1325447a88e0b4c16f8ca2a5ff1804217807925fe0fb2a73c4cd248553962b3864f21ee42ac3c654e386f21e7c48f54e18ef2247aa6fd05929bb24bc46a921c925b02bc12e41418ae6050449654db817a037a0c9c157194a06640908183223905fe0bf81510736064aa6cc7ab0ffe428a9f3c60111c20fb44498850a6b7097c9f38262a5eb4bd49ad8161034144fe2b9913ea9af1a4413154d5802a0852a69c04f05260802a68c05904660272a67c77d06615336348825ea997164c3a151dd8b8a16a48ee49bd8ef226f2a64c7850ff912ae25684ab0a6e4672a63c555033153163078672a9871c0ca3554c182ae067aa3ec33728f952fe21783eca8fb0ae41188210a877041ca528d5909be3612349c69304c15036877947ca73b16ac9234e0d81263832899c4c32739072689981c8a4430ed4910524f8aba493a9b5c4f9287549de2b3940c981f157c60750b7823242da932c57526d521be0c19264867f1a4c93b40cd867e0ab4066886f04c94c662859318a1f715ac87d4d51811e35428bfc4bf22fd4b7e0ae92de959312fc56454bd8e9212343a154bb88da1a52a5cc41908a952de3cd87be90631c34a35441d883a12d2239c83108e6356a418c4db106148864019220a96b1a843df4f8784ea3e1aa26c7ab28b25104385944c841713bc10554af8c36079c36953bd89de4ef2332c665295d52ce020946ca9630e7c67e43ab8756458aa57c65f0bf148262869208a95b1bfc90554ab95c2133c6aa54a5a94a2b842708d5a8e5b193c39654a9a01a09b47df54a789ba131c57254a589ba136c575549f8d8613cc24d549b8dfe2042a47caef22122b9aa35c0ef281713ac9dbc46b096d225e36687d2906720cc44b52478f3e1a8492352ab85ca0bac593520d89e61d12905c46b241544c62e59130a40b11ac90651ed912623c28e3c75911d910e603684389f5f11ac0f04f1989e2481272ec41d11f922f620b8bf09083197c22c447389b64aaa070cf191f06087c7d7407b81c215ac759807b034e11cc2e49109117a210404781a91a1635ec63981510ef2141c32a917723da2464205840d10ee35cc4de84eb08d6523c6714841917a11cc7599109034e06a46858d7b0a0e21046c28e5d293d467e1ba8d2e9cbb0384327877902a215ac03d81a70b9252848f68919081a21dc6b989bd09d6496c6714841834e11cc75981a9221235ec28388bd1a16210407043f7a65624e2070c07b23e213d47598575012203848cf81a70b920d2c0d48d0b1b0a35ec0a885b307ee04bca4f85610a0e1de43288e5c87ef069c759807b012215d4519949509ea390c9b5915908ae0fdc05b80269cbb52848f6891b081619748e34831899a3552070ceb323e215d404888bd08e601ec27b8e5d233e069c2e49495218a06a45198d8b1a1635ec07083a902a2158441850ff8a96056487f519f88e644247595169a4a219ba41fc5a9281510ee26a93c482f743ac86a407b9d66069c239910902f610ec0d48a31146a359c6bd8d8b107e4edc0478c73117a342c1d4807a907f05ec0d381a91ace3acc23991091af610ec6c28357101e108c33a840322d11e8e3d280e6887705ec2b58eb308e644240d381a91ace35ec1f3883f28d6361432784d30f46019c047843b18e6228c49091d08f47069c7598473221206a46bd817b1ace51ac6c2883f0f56527c269864f0ef205441f385070ad617248e8891912421e8c8f68877114604bc20689bd0876476c6b98ce304461c348cf8330a8d711cc0d38eb302f606a441f877902a244246bd85070ad617249db808f18e619548f6840d115a35ca9dbc473034e3acc0bd81a9107e44246bd85071083527c3bc81510ad6069c2e4865523a224648f68877081a26f46b9937319c520fe1a58d0a82f73acc2399109034e17240bd884123e20d2c1af81a91af6362c6858561075205449db8d85294e20fc86381930fc2033c36d86dd287a35ca9dbcd7b0ac202442ba834b1a1628cc51b949509f20384418cce3293e245c43b88311232102c9db9176908347c4759946b069605ec2399109034e06a46bd8d851a5e342c2b0839b02a2526c0c9884111aa5292a4dc1a71d660d2ca3581a91a1634bc1cd8473221235ec2b08d852936529e48c94a5a942527aa51c3750a4552863289176a937033c0d38eb3012215d41a58d0b0ef2) (q (ReplayFast.packedGroup 6 0xb0416481851e2917a64b48355164e0c9c14389d52b3a27a46568b4705ae17a440181bb199517a60fb92ad050e275c2f4819d1e520614146825d1f2517a60fb8287064e03b44968f932b420a3c7cb8fa9062217a438c4c9f8ef2194464f4b4787322d1c4f44cad93d22c9c4ea832712d20a1cace81f71f560e645a3c1bb195527a6593835513aa0c9c4b482872b3a07dc4f48b471f5527a61aa89e9168f0e645a349e992d227541aa896b01be2c9c19382872b3a07dc7cd82d716aa200c5ab8b5316b61a34abd8b51031605147a149e381da43a42cf819c93ab2c9c1aa8383076e27544ebcb47195e053448b887b127624dc8e6868d195927561db835513aa2d6c0dd8cd093ab0e0c59381f706aa1df4857893b10f60cc40a68b57050e2c9c0fb877d070642bc49d887b06620524652825d06560d540a682ff229e23541db83270b9e4744a508b4b16aa2d4c346957b16a2142c2b8942307ae3e524b4c355164e25a40a689e30ef23e644ea81f725be0e0c1db833113d249544eb52df9f32275459381d703aa07644eb95a11f2d3e660eb81d501d60ecc1604f9583ee3e647ca83611f4d393e88a954a993f13349204b4d8b7e44c2346d5c12636393cae08b592b4e56fc9998b4d193e06ec5a780ed09e2048401b92df194a1a34065533396b24bc64028ae6969b2d645a68c9f9956328c5a990af029a24ec43d83532b712d3664f8805266616b43be87a5215e24fc86e81bb26ca2d0c5ab8b4b107e159c07384f9169a190c97855c186aa569e5ac87cb2b4e57041ab8b52ab8306e429155bf96b233440dd8b5b2b7e0d64ad355bf83762d6c1aa87ca8d1b1b0c2df88050d1a1f4238cc5ef0e311a3627b86c30b7e16743d6849b0e961d1c309868cab7b0e9c41f55bb8332167c87455b9922e2c9aadbc93d11664762adac0f924090c363b3830cab5f16cc09991bc999f167c24d43bb877a058c0cd85a107752d6666795af16b156ce0a18524ab5f56bcad8c3550a4556be0e08cceab5b0efca60c0eb298156ae36e936722a149d693a927ca8af055c0cd819901d60f0a9b3d36728ae24e2ad4c77d0fc143b601f90ed028d44860999120a53b144494e55a78382148a9f1c24727c50eb61d693faab4b053448b4c9f874e0e7464f4f1f8f5a3c7c7c75031814e40c2a5fc02f297d568e2d0819a95930f9c56455a183ee0e647c983611f353e5e0fb8f96a3630cdc15250db876e488486d85a12361445e88b832aab3f084c15287831dd54a060cf819d0aae1684940559d8426381410885eb00164b327cbc3991f2d48260108025030e482285cc06f026642e2acdc5e90ce556660dd8b56996316f43d58cb0ab2f183c39786d09ddf0a7c0278eef01ae20bc42a505b891e416a781c0431e05565630991baab27156419e9436ab232344376558f8ae6437a9cbc2270c5a10bc017860727ce2384351939687df00cc1f7558d80ae05c404b53958c5a4e52ac5c5ef0dad56268e9891ca76707046db436f86de4ecaac3c9090b4246baac2c0eb2695560e8b68558895b103426584aca2fb1b9c8be55818f4a1f7aabfc777233955f643d914eaaf7159c853c75f0eee429a1c7c38f073634c2186c7ad061949b62dc837f24d946769b286e711ae4554863919d094d347609985189a1b0e84aa64b7b9a1a34745bd5579a5a6037a68ec1bb1a394f362d993ccaaef005406254618b6e5182ab8c5bd0b453436ab88d0ca25344a40c64d0d86aa3432abac3a12ae724e488a954caae3070468e54fb82ae3294a7d911caa8f16a42609546a8f702f427a90a5024e02dca3d9136aadf0e8437387a50fc555b62479300a2d318548b4550d957206fc62b54bf8c0252fa150c62f0cfe0a84a86556ba0fe41a477785d711d13d76ab58f5d044e0382ab5c1db045a03829cac201272a195aab4c7770fc1510e10982a52885559e2dd83f3093555968088fc105423e9aab1c3bf01f21ff42ce85a1097615540d055618b621d7c88d555f80ba0abc10853259dee1a2c99240198032007c07f4c078c5a19f478d4bf982ae0662482c9050a462fe463a82e915752fe617082e315d51dc63b8955f180e0e1c5fc555f870a0e345fd477187121dc269ec5dd1a795576a0b918899ab336c5fe839b19a943fe0aa90feaab7499c7bb826d1ec5506e076935897eb1d7c82c8bf5283555660c28198aaaf124c06455559802068c5b3522b8d7a48aa8f2c6f523c9108603e809102e21082aa9c2391cfd554614a86ecaa7b45548638ee70a6e1f6aa72c77729c952d62dc837f29692bf60fb8f9a95372a6c57e4ae787660f62441c3a106ee220c9084a9baa7a2b9c1aa8a9aa0a7414c9844a9b83762a6aaa7c655098e4902aa6c17d06ea4eca75bceb728463eaa1bbc79f06ee4ecaaa5c79f06f205f41b55549927224ec88a887b06ce0a2419555478dce118c2958dacaa8b428caa1c5a11211550645388b30a6212baa9fc063042954f60e08afcaa77443c7755539903a217aa9bc6bf0bf154d605c80c1004d54ce0b1819a8f470e843d1553189824c248ee88d6aa5f0bd443388192775528e1b894a29e373c6c474540fa81e149c87284970ae246eaa96c7ed057e1c52a95c2af0c72413a72ac50d0a1e165c2cc8e54aa53184c203552788fa10ac1f6552584ce1b4aa91c54706764182a90c88d0dd9547e31c9061860e) (ReplayFast.packedGroup 6 0x45f241ec17d07be0f8c73584f7017e29dc4f3879f0b7220f42dd8a01138a126c53d869722c642c43df483d94ee16e44c88a670ab604cc460883d031927161ef89c494030f7c4c08a7b138b200c941928721be0c842904981873a0e84504958513ed25c65008a030a8e293c945917f13ed12a64d78169130a28ac2548e6b0b5a159c0d481bb12c6260ca8084c1133e1e943bb8935138a0e744b7958512e112a60be8567037626743cf83790352258c4c0898308c61304a03953111ae14c48aa90c70952033c9ac89711d4642bc401899e930326742d6856709ee292c48d88d926ca2604a4889890ebe33041a3897094970f7c1f1865d21761efc626869720ce26224f3c37906ea279a515c9af037e06ec4a24a05aa024cca501c571140316f41ef876f21bd27ce3bb89c493e3055c94549d18f4a0e7449a49c58ace1e949f049af86aa05a244ec0210036200c44e487190e20edc879489d876e436c07f928090e3434c7d647619d6a05a22bbca690ebe29fa241cfb704ea3d9a21bc4cf099a25721c4d4dd19a505a644e81c102d10dbe1a88eb082d322740b4836f037226441ab8eb086df4b7c5154369837a2a6a0b4d27502d2442444e81c114d905a61b7902f249a13ec44e8a0124ee50c44c285c507be0da45288a7114d2297420685070f82169c8bc83e720aa235c46d90170f16228432a88c3086e27440b4835713290da61b7902f249a13ec44e9275140249dca18898510e21eac1c486db0dc21d841ef864f202e0da42bb930507ce236c4f988d528b2120c502457780260094010801b14ae27c43e0945911b6280c46a84838ef244121c4d019249a13ec93b9431130a0f7c241864f202e407c3f687e9202a0e241c28369149626bc5018fab0aee0d4417689c494974c1446e91d886d30da45334483a49a26145278a4d14961f042d3846311ae455445c85372482293c52687c111b222ac2d38482a033493427d9431130a408c764864f149a292c3e085a708c6236445584838e4e120a438d24d09f626141ef85f10bd61c3c407902720321b74438502fa4ea16fc44e836f286207047648a71205e17343d59209037a06e44ad899102ae0b6c4fb83bf251140be2f885eb14e2261453d870f101e1b748175275913a0dbc4089274a5bf070444e5275a8620dc40e08ec9201145c60a694929fdf1e7c2e2846324e93eb60ab9432997b03ac5fc436f913a0dbc3b0c1c1149d0dbe44e81c106dd0dce7e0826d201d0dbe44e8a750ec2296c5158e6b09ee29dc3cf837302fa02fc4ef8fad1252220465e89f7070e0dba65ec4f71cd629dc1b98fad0be2008405f826319793eb62dc879f07be0f8c82c87bf0ebe1a5c8338a66997b24a4863924514f6069c38089b314ab0efc07582c6945728ac44e4a498b7645223b0c985113a29d42b585eb0bc6292433989cd0caa069c4d98a5523b21b6c3b0917114f51d8653a89cd0caa12fc2b5840d0ec2561c5338a0923a22484451916700ce01bc4c8857302ae050c0bb4a5594ea195425f856b081a22c445988d5114224f48bb9167086a4914504806f07ce29ec65e89912292299a3b0c65507be3fbc3b087ff14ed29260dc8357132128060e08a74938713cc3639566913b227496f8952921b1d7ca6f489d946e4b9c5208985113a270c9ee85ad1219270e2638a54921b290452487770f4a159c49a839d0742532244eca410ace4b9c4e18985113a28f4266890d0b5a174446d88d5294228042f885eb2b0a1c4cac3490da7ba290244ec90d113a29565118eb1161522764e18a41098e195452a8a4526c6236c46a88a123a22274500806f069625fa52ac5e30bd6108c33989c3148219541ef801b1cd653648bd8a01042e27bc0fb8fad14aa44241ad54c9940256144f752e7a5ce0d5c4bf53dd80f626aa99ac13317e94cce3d59208a2df0ef4a6447bd8f7a42ec8b7531d82c6067a98dc2bd01fd4c5e2ae9054a61f3ad44d952e7837628da530ca6113654b7e0df8a3694c70de493e4a2b837a256a4c2ca63130a070451551998ae614824c2ca6303760d544c250e18ae656ca7d5c5cf02c64e4244ec56511393ea634593829da3163c76846f199f60e1c6a646ef8dde175c3784d4f8712353a7cbc5bd21bd3e4e36093dc9e8722344304f298d12438278ac48f018932be0df8a9a93d327a455c4cad821a3b5a5a3c0a725ce4b0a4f4c1b716510ebe1aa83ae93af458c3af9198875f0ebc1d9931503761a360df8a8c875f1a341d983b719f61a341d98cdd0f4a275c34683af07660e0c66b8cf7029a42bc2b7893b01ce21eca678353044a315a4ebc68d06aa0ecc5b3468d86aa0ecc5a383b30d1a0d544eb81bb16d9275e656856713ae1de41d983b706a60f5c1aa83830b56458c3cd893901ce24d485d8643097a06ec4f4930f16bd32b61d983b706aa32b2346c9d706aa0ebc1d983b707060f5c1a98b4713d206ec2d685670ef21ed45af8b6f0f4a039c49a8643097a1d243a582a50d8a1a347268cae93d3159c0dd89e91651334618f933503e532be1ba8f7d1f4e06ec10e8b28995b06ec5b74b4783762daa4f4cb5f16de2da43d2925693af0d541d783b32639275677182231eb525a643d94ce8bd30d542f4896907664c5a4b4c5e906aa0c9c98b87198b9e03ac93f928b0e32166c0c285470aae41842f3863b04c60b1a38cc0eb24fe))))) (q (q (q (ReplayFast.packedGroup 6 0x143430791fe9c3f1a143894def884610bc2188e71290239ca6f3c04b021601d26f0c50b008654a482d84231ce6045403c499f8526267a6efc04f055207f268ec0370a1a1444053948493ef18bc9dd914d0dd927be1be90b29343157c889420f8f761efc3af85b51b5d01de01681dd041e01da4a4c949173e06dc574494983720fc23b0c9f70ec207044f747618ec226840d489f68ec325244fb816901da0ebc0cf81570ec125264fb81bf12913356053811b0962017498d4cd38aae548a65bc2a72a252f763b88cd495a30a6c5684a85805e4f9a541c02f25fd280e01a8a028b0f16e42c34a819006436a53fc3b7250129f62b18d1c94ef181ca9340e9810203a22d4c5a9262d27ee13689fa94e30aec8d84a6d8d0a565a535c11b2ad929a608c933c94bf158c9e64a5d88e2479252dc2432a290fbe30583ee94af00eca684a538472379a528ced302d111d61418e4c816702cc23a469381661a4a527ce2502d1293672f816894970b64167852294570abc82785e72705287e2b19206918b17144624a1d8b7e527a50dc09325d528661cb8dde875b18e411d83ad1805284e2f382189423055c9ab80de941700dc8f44a05806e02ac6f04a038c1a47e40e54a0180860cb424b92d923e90af615e8e7a93fb182481949fb851a028c40649f1836e27c24e2c9c515fe06dc5e949c5938a06fc54f49c5838a27124fccbdd037637324f8c1bb160527ae075892c93cf24b412e8185033927960df8a8a93a718249bf49c583762bfa4dcc575011a05da4d1c9a3135f06dc79049a39e3a2a224cfc21d021a0bcc4338849103240cc2e994d2930b0adc95a498381d60b224c0cc3b18821d7c61f4977985230843af8c2692df3acc6f78e1e92bf178465b495d8e1a558a47cc70d02ae0efc07c95630342154c8ab48c980f6069c4a9489d8eae1d7c8708a9a82d322740b48eb5035228da44ec1a702d121c627c867286df01ec9e7416982d20dbc50b455b8ebe4b721b7c8f90b9e05a42fa85eb12ba257c0ab897712de28442ba93910ab61e241b788c88ab705a44af855b0b9e25dc4b78a110aea21c42d6858f130a540450e914914261d7c44e94e714312276762889c92ef156c0b48779069e27f24b7c16912be25bc4f5855b130a131c0ab85670b5a17448ce88d711b2287c8aa865d21760edca8090f3033e28742c780cf2292296450989718b0231324b7c95f02d227c4464495f82d2257a4b5d0df064614824afc1bb12ed25760b481c1141d252e37383950fc123e60b489a2907720ec4d948dd8ebe1ddca6e88f88a5b13042d4852d0a6e174446e8ee68a5716a4231852b2a7a1f6c46b852d0ba123260df894a9183194c8b3483d8376258a41dc1c113551d860dd896e8b0f0df4a5b455b82d2286a21bc5151e9d05a621b8a75107a257c41d84370b0e29f453a81690ab61d844dc9501150a1e944c289f113f616b48d383a12a8e24fc52f90dd1c864d94529483d886e06fc53a458782d23ad40b4843713720d5421b81691332161c1a38a0a8b0f10dc4c281690ab6540454288050efa053457389fb2ade24ec43d891706a6274a2adc43702d226142ad8a7d14ea06ec4cc883d0ae645242c3858f035221c44dc483d950606ec4cc883d06f216e40be879f07be0f8c53585070aba1f04a9888d711b2297c44090bb0f7e1a5c0d481bf1372257c4f884f7017e27ec24d89e506ee163c1c190f2907b133c263895f1d8a294a41dc1bb1331156e21b8a8306f216e40be89850ab620ec5248a7514be49f47f789310a524374982483b886e4d0a2adc437130a29d4541837902fa16e453585071fde297c2ae84cd0ba2236485d924713ca06fc05f895e886f26140b4855b0ace16b421b84cd0ba2235c86384a9135e20ec0dd899f2a0206a44b1483b930a156c21b89af0b5a159c26685d111b242ec41d883d06f249f40dd89829077133441d883d8376267241dc5ad0ace174446c90bb248e06ec0df896b017e251204ac57507be0f8422a8457012a50d22bbc5cd140912a63d291a2886f156c2d6898502d212a42b38577107620f449f90dd0ba24d9425e8ef3086d20f60d489b502ae540454087772ade27e494581bf12b920ee254883b0ab515de25489850ab629fc41e857714b920f63cf817d0ace0f7ca03953111b2141c85d8a6920b206ec3ab90e1132915de254855b0aee20ee0dd89948aef12a453f83790f3e05a42ad834f14922dec2bb94e08ab726bc2f884a914e205a44c28013004a17ac4c8883d1076156c3878a7b0f4a1ddc36e91a312762304501814714ce04cc7a883751d1a277a460c8d50ade3b243ca483b930a05a4254883d132205f453b879f06f24cd453385bb1cde29dc1ef83e30be2178c41d849b017e1b4241dc5b914e213d4a188ec9017e047c24989df296a1a844988f23107605b40c6483d932205f42f88a710bc6296c23184c30b6e20f453d855b14ee1b3c1bc869f1d323fba41ec5c50f4a56aa2add5011d2d12a60b489850b8a26bc254899102fa068c0db89b312b620f452d84630ab62014a808a7b0f4a1ddc4c0897114ce1e5c49c956f15ce27da2adc5b708c605f44c885c514ee1e7c4608a670a0e23242ad48c194ee0de43cf85b708c626440db895b034626cc0be85c507be28044e28a7b22c624e488a90bb114e0db43df85311d0e3a3c1d7828d08fa) (ReplayFast.packedGroup 6 0xe74621522f815648ba882c0ab04c543560eb8593264142e640286c51da21f343ab81d721aa0d4c91587670ede02fc22680ab25461d1c3a184bd09f2190c9c0910524fe4aa485c87770f26246c491865d21ba4c8c9608bc917722eb44d0c5af134142e68bf8c951b922f646db90b91b4d4b0652f92b5834630ea882c31f1cc9435640286c50f9a4ed4527835324561d9c18f90d5220a3992951c1d70b261c5a944c7470c661d2a7accf5904d63d6a943c27504d23e42941c3e122fa05a22c9c70302d2164a6f6c01f1bd94a062e2944ea4eb16749b68f12a49b007400780caa45f00dc065520785263e428ffcb3903462fb28fcc50b2ae147d68d891ed987647960d18bc8a36306ec8cbc1a9163545fe0d49348a2fb13c425a4e7b9cf6304a8b3cbd90346310a8a4c1a317b144a68718b14a22f474c966511389a60f9c24051058e8e1d0c27c9380a1e3046caab50db81da500a869c17d07ed42fe12e892d216302c40cc43f78f4a09241d083f724212fbe2de85268257003c0958beea15b4944339504b803a003c0614c6b8c2a19ba631d587057a067a62ec7b10e9e1ff262dc63d27f531462d0858f25452b16079904a957b2b0c55e869f1589225e2df8896989f31746278c51073a316a62ecc5d07420e646314c5d98ba0e9c635506782c61e14878505581a245f2829d05317da07045f481bb06aa2c22829c1a9034e31cc0d18355167140be2ba90b4a03f200c3a3874b0df24f5a666c75f0b512f762358ccc83871ffc70d41b185ce0b7c62c41ab8362407c0e181c50356308a0e1c1b10386407a3b8c77117ba40bc1cc83a5182140bea588c08a04f06e45ea5023a06a427a80fc1b12746071c0d68ab087e30fc40dd8948a02b0adc02a84b1023a4052756c71d1d59406638e9196a02b02bc07f463f80e218fc9ed422d8c0608b4819420d8bba0832782c1a9183536660e08d98861f0c3c3aa456982d21c4c960870e8ac709b4085828d13f648bc17b444d8ad211342ae856317a93c0661e81a317a50d967828ef506ca3c027efc7b10f6643649654fd9873230027d6c1bb034630f27d5c5e9266d3b4e7f88ed31fb93d9e0ea81d705853d463d887b321aa4b2a791c03522053b2e7658ef3834606a40d28a9c9da70d947e04ecb9d9606ec0db8ab09d972a1c0df8b1c9d930e640fb91169d834cac43c4eb5a74a4162758c4d520a649f274bc675201138ce7198eec9d1f1a7c6c24c278352309a746c15723de42b273ec1b715b939ee0d18b8c8c2352643a186130c22437a73cc1a9164539de0df8aa29ceb003c04d4e73834e4fa2719ce331f4139c688e81769cdf3f0c7ec4e6d8b7205f489490589cd707046054e698382304a72fc1bb171539361848fa69c970a9c1b64e438c364b42719c22d1eb5079630481e50d55284e00a8a129c570d5c4b74e218f3e05f47ef836c9c07380c38f87291d81380e76587251d7d37be157892c83ff0a540ff4de3855e30c26f0c29b05ed3766193835a993738ac76785151d7529de11283ce916b005438b48b189621ce4a964899866e0ae470247d98c760aec10c462b84664fea0ffc62f03fd18a63db8dea8b4f0a3c9bb450d851e4f1a0edd1ed0cb1052e0a58e33063a076a282c4af052a088c3ea44e58a16152429f845b08ba123c8e543cf8c5a534a0eec603044218b432c41db9c42062c734414b8296142c28880371cd2062c7108173028d052e6f1802d079e099c11481dd108a2134423907f11a621940ed8e73022a052c73c8725095e0bdc7258287053239b45298e750c0610c49e1414b9bc6076c7398115005a08a40ee884710ca2134469884b116a209c1e782671bb214142728e750e5610c40a582fd038e01e2272cde303b639cc08a802d0452077442588270a1618cc272850d03aa0044725804d00ea108c21595291ce113966f181db1ce60454016822903ba211c432884b104e22641e782670a1614442a4853f1cee29dc3948e7105fa184c0218de1079a101c9b78167017e051c72141db9bc618ac2118def1cea139439b83cf03b60a1473a863328a113966f1862b1bde39d4211802d04520774422907f1cf212bc3148e4b021608e431c8e0309ca169c38f8e768c57378c114802d03ba212c4138de71c06211483f811b116239d43158e4d0b4e1cdc94d45a79cea12f46f1802d04520774422907f0b32142c73c84af1c9639f411c863900ba554c10a8741191a0cdca2c8c8f1936325c2d38e6d0fb24902726c71b253639e4257871f1c9639f473b82391a4918ae1e782670c5522c6114802d03ba212c4138de71c062134469884520fe180c9e18e7919aa392c026862d11c201d416e86588cb7044403a462b88ee123c5018e708c5300b411481dd108e2194422907f079e099c2578e4b047218e42728e770e3e0bdc143829b209e380a272c60f0e7a19c2257c295217d052e08a8229005a180c39584311bce196432d84e300ea01e427286270c5618a42b78463029614f445884ae83bb0f3c13381dc9bdf142c6f74a85885e2a12721cde31c42152c29f817702da0fc21e7c3cf1cea08ac7348275164e0d4c1ea8522879f39a413a8e7d1c86392c10e8b2704860d4c6f18523005a0f3c7368e4d1cf20a5485f8851108e0772726c73520d9390e734827504722c9c1148de318060cdc73683cf1c4b0d1c291450d8a1e)) (q (ReplayFast.packedGroup 6 0x1de432784c9220e103448c917122aa4bba5e4c8c512512f0607493cd01d235ec0dc8bc8975715bc035917296ef08bc8bb4b658aea0244a344b518ca2490259bd2fd05092c6e053812094ff1a8c5ac4a679c9e24e2532c4f127f128be328878881d30d540744989801655da4c3c939127a229c45994389113171c23186e71b5a24e4aa0893c91071df4ade420f8b1616743e740e9841e397c441820f01d24b6c85c8cae9107083c074844d11062edc4448bcd17962f3c98288d7218e261c5e881a90f4a42bc8c991a72346454458d8b7707062d945e086db02c656146b24987a76a491a444c1bb041f03a46a28dc7041e370c85c8888841f2f247338dc9068e2d42074c20f1cbe29941078883176e16d422681bf0f3e2a6c5178803068e46c40dd898713122f345bb8bd1247e465c1ce8b65126a551c25e84d117822eac07680e9277a21bc9c88026945f11345174a65841e11345328883176e0d1c5338e5f037e1e7c1bc81bb15362ddc8d883531d460f645738b372a620ebc5e081f701da23f47d34a65910629945db4a6782fa397a532ce5f145f0de475881bb1795083e4418bb714ca299c5e48d451b8a05f43cf83791b5e28bc4018dc923da0d1c68d8a7f215e0e7466489391276445485d887b036e0db41078a9b048e1a5c14281ef03ce037c64595a5075d28be1bc8dc51792220c5db844d1b8649f4494892f22aa23540db8a9b23ca28ba6d7cbc9034630ec1a38d1b06a6322c1ec83b7075e372492a95a494ff4f7c49490c71ea242bc6e44a2f987629fc5178d1a94ff5614a0d935919e636e406791329107220c23b849f1a89220e1aa8477093e2f240be8fc71b9229fc6e18dc523da1ddc6d788051b8e4a3c8338883017e33226d7c7a515ce33cc90883a112724454aa68daea0cf33cc1d794809f8f0d5423b849f179229fc6e18f511b5f36bc6644f519ea20edc95a4f5184ce200c0d18c3b150233cc4f38fc720ce346a3fbcf510fed399ea8092b494ff399c23b849f06aa29fa499c17d0b7224ca53fccc917920d1c68d92b514fe37242268dc52a02371c3cf94b5125e2354517d4a1145d29fe5e48a7f1b894ee6aba91a69ccf0d5423b849f179236be0db949296a32f246e28d1b14ff153c3288a2f86a6322a444ca9b036e2f2224fcdaf176e4ee4a42849f111207045168a2f2932148c7338d7d1b0606fc3d28a9b2b0a3384a279573234d222624f8a7f290a4ee46d78bb729920704a518a2d145e148c4448b511ccf0ef4a6d8cae96a336043cf817d1b06531c670944f06ee445449c87df1b5a06fc36d8d7125a22a6a444c17d29b2360ca638ce107ee1ddc6bf458584b652ea2bfd2ad23a6067a24fc49f2772521453f8bb7038235f42c28cae882b15fc3d488cd02a61054461458596a216b46bf85670b0a174446d88d50b0752842c1458589b613346ab91011ae1127e6d793b9290a29fc5db94c9038205f45a894b128a6055c2d685c31b02148c3cf94c719c20e641bb8249293e221c4448d8321ba35fc2b381bf0ba22a6c85f8fc11f66399c3f6858525a23ef424f8d70a98f28bc51694c6a99352645db54b1838229345a8817d145a5264a5194b1298f50c465754b18a463384a4f90c51b05527e3be83f6a93306fca49c0bf153552169dc9433838206a461053b986aa29fe0dd93b914fe36bc5db81bb195e26244c39433236202f49835433837606a458d9433232f2f443d29196a90313dca6181691f3252028cbc44d0b5a261c4c48b7717a249648cb839d037e0ecc49a8a9b097a520606f80eb272129fe53f81bb068e4ee2a2ac2ff2a95514e1bc83711b01513e1c383a11b0529fe53f93cd0376491e5b2944f179524ce923893306ed513e1a982d7166d29fe53f93cca86b03b4a565291873255325a8c1c11a1129fe6d78bb7195e50d405f9291100606ec8d88a7f16ca2d441db89eb1f8d50d694881bb21722f4405f817d03761df45b28bcf11062d42a19d585195d50c627b8b489b5f397c1aa8daea8571ad4a9b41b1859a06c2a01c9411ed94fa625d8168a7cf13cca2a53e18dce46529eec0b722d54f6ea8d9152a79b06ec9dcc1c117394b6e0dd8bce9b5f07046964d6581f24b6c9dc4bb79b5e2edc0e08d64976f36bc1aa8bb6a05f02448174bb783762eda9e3d42b127d230626487b91181413e15c904ea36b41bc4b5457da36a15f48db48c18ada01bc46053678952118c9b34e5d8df639729d1c16303314e4601b8120a7074a0c963812091fb0a9418388fca6ef4ac42359322a5b31bfc968c0ed09e212dc47e859f298d1e263bc92408907120c3c4826f25a11e2696c8f728e9f1d3c3c4442182ea10829a1c5e12b35499e1aa90b9a4ce42e492e88050d8a4cf618f87cca41305a494185cb01da4822933c80524ce0104915835303e54cde1a98474a667105c500532b844a0f3e1498903079d4c8e005801501954a86026862d25414c6e1348f44a62f3ef414d8f2ca5070f8c94152ff846a18e4a4e52eb8b260b0a973c82f10d14b7e2e992dd8baa1bb296cc26b09054b461348fb6a4cf42e440292671edb3db41359452a4cf0d1c93344b387c20f8c2598168a4cf0d4c7d5cfab08113daeaad926704d609e47b550d5847e37ea85cd0912172201491583530f9a1d9c86a87470e8613e49c09104a59702ac84894d70fa14b06a0e8c0b1826) (q (ReplayFast.packedGroup 6 0x50e40e0894912de263431181c1027a0b6c5b3413d879a3acc0e0813d079a26445ec8bd3163a1b143ff89491c363b4492a81611c7904f61e681c1129206f44b79433131a26445ec813d0d2b0ef420d413d97ae263472f813d0c4702ec8f6413d9322263409e841b8176037a09ecb8d16ce16e40be879f2a4e26444c6813d0b3a1f9c3f88fb121b61d0c3a48bc30d2e1b1c25e84f90f7e2ee45d6892908c64554462829b231904f65c6817d0f3e0d445bc83852a4e1de41c48bc11322263409e85450f061dfc3f587f326d63e4c3a18bad0c86199c2b58eb50f2a17e43ab891927c61a5209ecb8d06a22de41c295270ef20e245e0813d0fda1bfc5e185c503ce2e343cf817d0b72106c45786231c2a4782311c6ff17861be436d8991131a3e4c05f92fd1ea22ee220dc6ff17861e7c2dc8991131a445445590bb2a9641643df82ff0eae1a5c0bd8dc3017e199c25e8bb9237e188a09ec991131a04f40b0815d240504f69688bc306a22de41c28b672a4e1de41c48bc1083604f42e285b902fa1e7c1a88b79070a1de48408e1585fe552c88c80bf110e14d49358bb888374b445e1821b02fa16e42e78991131a385445780bf1772480c20d8bad242a476270ac5c50f3e26444c68267222a0db4127828d26f202fc9018bb901ca118c70a88a6aa4f0f341ad44a5894a2f0a1ffc1450b760ffa5dbc5b30b6e2eda325d245127623542b087770f2a0b6c90082e70c9619143ad907b04ad548e16c8c58aa2b145424050d7825e46f246ed0d702410da646e8368a9bb3c4ca6e551380d601b45a0452b898214aa78ac0431e290e262d88388a9f318bcaa85233896648ca5a4c5f516913ab62fe8eac91bb23741a846f187661bc2153c721054d429e2b090a699a7152c66948ada4ce22b22fac3e10be908b6016822c941704645054a7d8b6629f2a3ec05d28f9416e021905a94bb13b452e54e78df21bcc37f81690bf13ae61cc95489d6f3ae475b50ff8aa243fa38cc2932a5d1bc6ac287188dcb1b943784f1f83aa5672777c0a31ddd3a0678f87cc854f0a9c7404f5d80ce3d7280cc6272031485614d9214a9c323cc22e53e989460aac4fb51718e4e4022813c3bf0e0d39ce07592b52af125763c2895c86a307040de83509c9f056c1dc857e9b8b1b9c7274dbda10239c21a8d02716024fa46de8cf706a20b4c6484dbd9ce6409c6de8dc52212409c6de8dc514e629d468f8d4919ee0dc40be8dd10f3e15cc0a183571ce2540c8b89080a96315cc0a1913f1ce20c5c84053e9960236f46e2902727d239cc2b98a7314ea055c5a49431197a13e49ab858f028644b290ac463296139c60ab8ca51ce117d62f185f52429240648086aa94ab1c0452a4cb18ffe32c2a6fc34b078628429f4d0270382372c17683572a053f7e1f083e327d11c1e7ef8706a9bb40ec70854d185da319aa64c0ed2879531e07583bf033a163cabc512981c650f2566c75722511a5634a94bb0b162b3487254b1897e4632a37c2f128dd43ae87590d887f70fec29254998dce56dc6d654938db6436aa42c04708b152065bd8cf503ee323a977ccef1a2e07dc64144b5896a05a295ac1d503ae0b02923c6890da1433e0b492c89c63163c2d08e309b7b4bbc0e081bd160239cc81390cf1a3e29cc53a8d4902fa1e94857893906ae540c1768dcb248e064ca188dbd250236ca8b2d1ef24a9433e95a81c11ba5340e2ba90ce99b313448b2438d87220e5c6054387871a340c1c38cd8a8d30e541c88cd6871b0e341c28cdea8ab0e441c58cfea42b164c1f1921502d1514e17582d918ad513e6918c9503ee33ea372c39507163372371c6e30dca23b2a1cc1c117b150ce0dc81c117a5506e8b694f8a817163c8e981988c7b156431e953ea3ab02e4060916d23a94fe60de81c116054f361dc9532a6cf20bc06b5339872a0e445ae50fd881a12fc8aa90fca5fb19aca3a52ef8696409a8a0c6ff22814b6e2df87ab26721f443e786b9288254ea95ace73204e07040de8b012b5a491a947d59f1f4d495618b831f0642420492e81d72405491e67b82d306ae32428f6c3bf23ca4ab40b49116a3cb0efc4ae80f90aae067a8f1c785077a32be3fd8caf0ff946c677586bb221d468e3fd87f90aae54228cbc3bf058d45ce2a59034a04f070481350b18e2e2614858517185fe3b2286cc70d02d243621bec37106fa352a8a8c2f105da2b0285cc59b0331419e44094549f8f0f341f84d399a72351c69c8d3b1a7213246a04f51a3b22eb2733c0ed2815278607689e09cbf0dc41be8b929b871b04333874a979b06e40748bcc8b07160c0748d7d0382370a4c3c463098616dc36f85c702fa469c3d289869c9f0344256458381d2160c6bf81c11b89371e0fb914f294136e607280648b07160c5e081c105da0d5c6454caf8f5620422c1c0e90b06360c6bd849f0ace4c1446b90c7195e33848d38d2c995f03a46bd849f0b06360c2b3930511ae431c5e08dc7195e53048f18d2c8b0736e45e080e91af650cc6578157093e159c98288db11aa235c8aa87ab01d2393c2c18d089c9f0ef48d7819f0db6033c07692971ae1371e07494331af52f262618a630dc22f226dcc0e91b0235ec24f8567260a236485d8a631a5936be074943282cb058c0758165017a24726b2d07f11c12f463d285c726cd2f3e07c84e6979b06ec6bd4bcb8b8a) (ReplayFast.packedGroup 6 0x4b221bec351007a26cc4d88159027a0f3462085b9217a43049e78757130224ec89f814311aa16ec8e882ed185a30f4048918324ca4344901437b9c0a23f21b8c77724364444a504159834e056401e836986e2304a0acc1a7027a0d5c01e813d02b2442461d85b306a2310c0de8ab106d626cc4d88bed05da30f43808fe10ffe449c4568ca9186630e43a384f90c4630b20acc37d034e0dec0de803d027a310c5588c411816304c1b4803d136626c409e82df05da2fdc61e87010afe0e240aa815924050e2609e803d06a21de41c48c3b028615cc0bb457f827a00f41a88779071230ec0a185730f3e16e40488c2d23a2195448d8eb521761d5c3df90e721c21a5c9a88e5286fb0d2c09e437b834e0dae01e813d18020b4c1b4c35717d90b6e048948c831b14542c1403d8382063409e82db069600f41ab836905be31821b4c369197a05e42c794c1070603ac01e83510b8e0dac884837d0f4a491449f82e705be323c4e689c9191650c40c985070b66320c9358c8686d70dec1b5837d85be319a1b4c03d037a0b7c2ed403d86a21ddc3eb83cd007a32f41b4837106fa40f471891090eae0d5c6a28c670b6602fc8de8d3f025e4fbc8428d3a86d300f41b48cbd0b1e53041c18351079a27744ef835729621f2c664956116b10da665e81790b1e53041c1835106d228245038cff06ae52c43d2924518c2346c49c80bf0ac2345c07392810c86195468c902f1a290da665e858f29820e0c07583510fae0f341b49245127623541ab836b221238c43ab92010ac249dc8b0858286d70d44922893b11aa0dac64982ed23a237348b08da486d70d443bb85b9189642cc3ab913f0b06322c8b091d11b410da665e858f29820e0c07587d7079a285c50a83572962319c6a280bf2ac2534469f8d4b1a8e45847188d3b0eae4fba052c8d523a100f601e83710afd00f6a2a828706a2171c0de895512b625644ab8ad915ba05f43d29245127224ec88a88d506d60db417f8303007a4fe48848a9b0a0e15842d988a701ce480434080a50bfe192c12b885d20d2239c431864905ed00f61a89245127242ec0ab836920b215cc0a18757113a05dc840913f007a502a16dc13d115e0b6a2bfc1bd15b90b6e0c6813d06960b6a29ec16901da4a0c52842db837a0d443eb8157079a51a41e182db0ec2328c4fa8cdd15a628443d28ca519e6067c95680df223a15841ab81ef01ce315c7028ede85b70f343eb83c3037a0d440ab857f194a067c1ab8e0505b6329c655903d04ba2c9c92295a11d710b6e1e687d707860d44a348157033e03b40b490f302f20b6c29e893905a627246338c8714221e9405f8c8b2502320a2bfc2d30bb514f63bb92452ad2252c6a386db25a235020c6c1c1031a04f429e81bd2b5a222cad688f902d20efc581834b15b215fc56e453d82ae0d4453c8a7b037a2c146528cbd01d6163c2cf8183223a52c46e485b306ae32541768dcf286229948af93b30a7a3702445d17b11162bfa2bfc3510ef2255c0ab8389153615fc0a0d0f30b1e05022c2c58528cd2956363920c831b07040c649ef830a06820c6c18d027a22be1ab88ae919b08048a686ea915f099ca23489fa6ae450a445c2ed0bb70d5c560401f803e4c9a2c3c0c90b764c620c6c13d0696063229ec6231b4d0e16842813b11e506360e0853d06ae0704a2581c1031a335c1698c60831b063452781c106a2161c0be8371079a1de41c289dd19461f2c5ac8b270f3e0e247648cc905fe15cc0a18dbc870b0d443bc92d9149e07041c280bf176e176c62b8cf319de33c41c4862319f233ac3ff8e1b0c8f0c8484246238ac219541f384bf113d176e3bc8a4f05a6322c1c48c930d8a1ffc76891651c350e160e085db028642148848573070a0d4416989f519f233ac73891d12102419c48c45db8ae6055c0a18177210a32946a88183216e06620c6c357038206322c3c357038233741698c668a7b0f346a686e507860dc41ab944f094b3c7c7cd42d983ee0caa126c7a904a20db20c6d453031a2b4a125d0e720dd063616c82d3158104f61e6896f03823f1c2529585171a188c1bd817d027a0e2c3d28351248a24e488a836d049a092c1b5893b11aa42ec41c898b131e3f1c25280eb0eee171c5bc82e706020c0ca1982df04da2ce42c392bf175a15ac90087950bfe191c2ed888b0ec6141c2d9818d026a23340a984110a791fc63cd94b4894b0d4409e87770c460dec0e08b6721a62e3209ec62305ce188c09e81c1079a2f645e994d907761fc209ec62305ce0704311837b1f8e04f45ec8bd316f22e341c287f101d60efc8bd870114aa2f5c7f682471dee16e47458e871e5e29942528e208fe30b345b34623a28e04f60e087f1027a1f5c1e686230e36203c1a887770b8e2e341b8817d0f4a491417682db127224ec59c8b6711aa02fc8838ea317722eb42db8093114e509c2318bc28fe30f344a4462383820f344a4896f0c4656145b382d306922ce2311c1c1171a0dc40be813d07161e941a89245127244541b6824728660f34311945f24b9188e1e6896f0382252409e835128662e341b892450c4603ac143838b0f4a05f449c911506d62de4181836d1276235485d81bd0eee099c5eb85b913de52dc3ae867d06b6262c4c7821b257e0bdc5d688670ad6239c32387948c4726444c687d7079a0f0c20d413d879a)))) (q (q (ReplayFast.packedGroup 6 0x185448a4e33953e06cc58f42a98cfa543a151c46b26f90a7e1518ff508623c1a14ec29d053d0a8e214842b1e150a761518f27053a3cb2151c2a905463e4214fcf2f1f360a7c7d94213842608442ee800b03e5087e719821f0442089c771421f9eea3c2c10f8fa095ab0ad43834009824600224eec015001a0272059c0b313b90f3688c83cd15aa0b5457551199586548c63a511184ce097a83ec61520f9292e9558a4b05c2314a886c5cf2b05430613e9320a17b22541f750b3a1663cb41448f26a1670a349034cc98c66332238ec71d1e12043c76b5087885e379a6fec03b1bf9420e3da86a8919b18bc46640fb815e03ea833c23f206718548474d3b8c2a34ea817c2251dd940667508e910a2a388a150d06905413f86257829520ed32b60888cac9ea318e4669833d287d3b7698b828f051a3ce2769c27720093ae615683d893ef016401b811f13ed3ab67568ee3045e3dd2756c22b04523c2a753c10d05f127564ea8229043a3bb274bc1171ffd3a3e14a93ae9b4b211c4328cc5821a0bda478c6270c5e3e82477c10d1585232e1568a528f4318249bd89d28ef710bc6d247218862180c11692bb278503ee15780fa8e3b04540858f328d4f04548814657a1063502227c1112205076e3138f1108ee124c24b90031ff653d4390860103b652fa220c1cd0e3a189c33d93af272a214447188cb0eb21a9a216c23d08e9109647788f120fe224c100800107d90e468488f6c82b708eca954051a01e402423b848f00a20e4408f85fd0e4e11dc0ad8fa7044a18b472f8fc104fa08f4593415b80763a94754805904663abc04d809702b611042278d1a80a33fec80790091d463a9c8088743198a3e9c028839184ce28141b94051852a08940e686270cf60f6c2fe872720323ab4216842511f623fc40f907f11a2233c2ec886b03fe0804375877b0f42195c17a839100a247ac8c84cc5823e00ec80780590466026c04b8423198a099c1aa8904998b17f475688ff112a05cc662411d80aa04726f0c4511bc13a2e7e08e5f8cfa0a24914950e9c9b1ca408782931c920bdc8439370807305cc01c4e3d80b208ec6174dc9822a125c23a8ffb043600bc21590d520121cac30092a11b91388615d8568911f54642578ead0c0e3e9c8048ffb0c7208d422295068173123c7fd802f0c0e01040e984772a3223ec47f907f20d2225425783ed297e3e9c21190090c7208d430a8dfb0ce202e413e84e91f8205a44fd828f1e76223c02e92ff209e009c1858ed29c2b02bc2434e0b84723e9a6f0c73713b537261188fa69b871cac1e74dc18c0618b40ee88ef11e241fc4238201000240ca6dec50d000640ca6d5cf111ff653d46d24da78e6647126d2c02f0c0234fe6f3929f2785346e19e8558998b0fb40198f528df7086c01b8ea51d52047ca368fc10df640241128fa700b227deac6809b0882113cac946fb8cfa047c2288c2f0a0613f485b80590e361cdc24e8f3b1f4e40444fd8f4329f1031e01b900f023e51b47e083730df6108c22880c720123cec39380a3021a34fa37dc037023e51b47e0900f0a0613f424e8d1b1e7627dc4fd90090e86217437d8703103218ac66249f78e36090463d8c2f0e6e09f402c90112aca27da617c037023e30ba27fc47d1405031e80790090bfa1c9c02080a70236031c13e8fc10cfa36847d38cd520221d0c9e18627051e13fc477849d2b213686144862d0cb2234ca874d9d82364bec2814d518082140c38d856328da3f026a7c4af229a53e26a2c28704c135060858de09a7f4de48088d3f05ee219c43185d920d2095c2ea85d70cb134fe14682891e763e9c11982bc823b047404d4d3b8c7219ca68dc03b00aa4be4120809a93b718cc12089da99e7099c1164cf18c3246ea665c6531d2d332630a867284a741fc834923b04a6095479d80050bae19fc1009011057a3e9a1e6c3cd05a62b524fbcfa70cf627da318cd0b19c607dc63940538c62014c1004cc594ee3e9a655c4b123bd32a6a258c731b0a0b5c6714ca39ace35ec1f38d589917322ca378d8505de31ca645caff22a22ba2623c3bf0e02468a61dd07f20e5305601b94188fb322d43ec4bf7a9ea4022348c69129d12f469378d9d09a636aa5dbc2931f4d2c0e6a68d23073233ea53fca93172e01b45974a6780de2bca528ca9d00da2eb209ec289051a0a3c09e49df8d160cfc4eec85904c925564aa8d8893671d7c9d249b1936626c46a78d9093673094623838b182926c61cb83a31a61260619f8edc8d431a846e68a7f1b6925567478d668d431a84665869f1989252e699807b182123f67058c1c91f32e743af8ba2915f42bc1ce8a66915b34b4699875f1a69222e13387d329ae3daa350c6a10d4a36c22f0c5e12b151f2e6118d8706df063c1b7464b8caa3ad2035c06b157601bc570406b80d601a463645db89862f422bec985202115b6264856d0efa15f22bfc3a1293115f636e840d0af90e3637384c501a244321c4c6550f450df61d9927b01f24bb20dcc5b9223500f60dc803c86d7010c24d436987f215c43c394dc86a305a4a2641bd843a3df20acc1e7048904f68088e4d1e7500f60e081a7027a0d5c09e834b007a2fb40ac838d18160da41a8836b007a26cc4d88159027a0df48848c3b0ac206f41768ab1187a304c3d280e70c86195461685750122458445f9495007e) (q (ReplayFast.packedGroup 6 0xf404e8f7d04e218241a7818d20210d3e14782f510ce218c42490691b79063611b821b1e2206341a683091e75094e433884924c502e67e0803d201e02741b980b9057a3cec14689fb20d2218c75340b9a01e3f0403983ad06e602e433e81cf007a3a8c808828f0a1a40242fe8627069e323c4e7908905ea219c43188650bb2239c468825311c619643ce904702fa54642b29530869f3aa4752809d045e3c444fb9003069e1bec9fa833707b10d3e02c8171069e05d4a1b46fba02202746fe8a5702322b9ca1e8f3b1f5a37ca286c09d075a40cc05cc373075a3f0401e900f013a02e415e8f3b051a27ec834886305ea0be4087810b20063c4439b850c875b01cc8078fc1013a3df41388285164e08a41158f1120120eb41ec4073813a01cc1188f4280e73f0401e900f013a3d0c1b98073057a3cec14689fb20d2218c17a82f90216043c78890031bc2143602886fa80e73d0c01e83730a463f04807809d20220a3c05c8d8510e2041c05f82f91ad2219c431882520d214344fd8003000a3cec08d811920063c440dd84d100e521c601e809d1e86252405cd01106e6403c7548ea50e861d1c31c861513ee3d447888e7f017221c44c44aed837e2bb27a1d00f1f8200f47be8271050a148a3ecc2ad0fb134ee13e8e369957381451dc2a51db925268b28aea909b0ac445a46b191960f622a6c2351a7511061d08d8a855318eca6a9212854f3d0c15340c78016153204ec0c706a60272063c2a92012403c393803d1f4e027410d84410d62031c3a59003228e213413e8d911416041c1e78f3a909b403c39385fd0c5a3f041b9867d1cbe13446d046b188820aa4804900f0e4e00f47d3809d04363df413b8523050a213479d811912921d2c80a874288830aa4804900f0e4e17f401e8fa7013a086c7888245009a1ac413e8d9123864cf40838477079e3cec3598743202228ec8a38d8f052a19ec4668441196a4e52358d00f0e4e00f47e08373051248520c6c03d201e3f041b9867d03190aa6807809d05521c6c38f87292022400c11f905b1ff618cc01e8fa7201e3df413b80350a460a14655899f1e750aa611f900f1f4e1ac479d803d04363df413b8523050a0aa41218f108553182413b803d005a0aa48819011022a0adc80187370e311ac610d86b1047e3df2358c293007a09dc30482f510ce2194424881911c64dfc0e594d31e223fec9b8847726a11ab635685d50d613c1e155867b11993a2e79b826d1e59367614a8903920612ba6c8c0ab04fa418a6a8cfb10fe902c62d180b10e2d35160dd8a92999301344664c998f564a924a4c137037e451a493d1a31b211c6631984b120b91a9e0df89488b2300b42c889d289ff00f45674453807a339209bc03d15d502767d3809d0e3240241128b27026e403c39384ff0d4e323c2fe80c704fa400c7e084530cfa108c6d047199f4e04dc04e900909fe1a9c01d826706e607cc2ef91048d4f08948078727007a3df413b8b27050a15f46e082f50846219c85b881914ee3cea2bec293052a15f479d44ff844a18b478884ff0d4e0894593804d201e1c9c4e785fd0c5a073413e831f1f821f3480982890cfa543c64c91c727291a9e807826706e641947fd8df701564e5c2ef8d4489ff3c4480785fd0e4e00f47be871904ee00b43539002813b3e9c09b809c88a71ca463f90b709a2393479d418d82164e2a04ed00f179a02745938ea91d4a19d4211818d1e2250a4225845320063fec394847d09fe32147be8037017e56348b4418d8cea108c8078bcd013a2c9c01e818d20fa4044154c71f1fc10636026900f1efa0a1401689d3108a212c83f8827095e01d46f39011022a3cec3198cab2005027610e82231efa3c4418f831d1ea6404c33a844b08a63fec292818c80af027402b8926826f1c6c09b90090e961d0c11282a91992031e02880c699930894807803d1efa09dc5938285202a3cec426c29320ee29da154c1372012089480785fd0c5a1d2c38d8f110e320aa4083947509ee41bc7fd94f524350aa638d813720121d2c31682250e323c448048225201e17f4316874b0e36213421184f30cb2470c4698fc106e60a24154484d80824024112900f0bfa18b44268f3b23d23674133827d08ee3a2a426c2251aa20a4c23b848f101b2a147fd47199e22403c2fe803d1efa09dc016822d2206213408588d31e76196453594f4826f403c01e8137179a2c9c4068f110e3218cc39b93d720063fec23e8e4d1e763f746648f07017e024464181bb16653c1e8078bcd0e6e400c31993d71ff63f7401d941906aa3c1a7eed00f1efa13fc21190b68e33403c5e6871b007a1d1c80884510e3242dc79d480d979a2c9c38d804d1fc2404439b9003022a0bf443388631092209483489d31efa33242118075000609f47e0828910192f3613382771bf63df209bd00f043a088c7be8f11063a0c4c01d8615063e3d4c7ee901302461814914928920064f5c3398ffb08a611f428a8525179a04da914cea91d4a1144339811f14b7296cac69250a43700bc9505215a0ee2382906c1bf15d5481e13380c2a3d704b488e51bf837e2bba667c58f199d46361aa89c4a2cb06fc6c25151833225ba0d0c1570341453601e8c74a28f00f46c25143a3da4f3a893c3bf279d446e2118674a23300f46714f07807a31cc0df8aba916b18ec45a8214922b) (ReplayFast.packedGroup 6 0xf402887330e5e400c80484311b62209c43482fb05fa0a3413386d91f810c260ed871b1e2200f4028821b07620c24808834d020e0454801849314d6032439e8ffb04ce0a0414190090c023f041a78f7c869b0c2480886710762017410d81db0e363c4401e80510fb240243a4834d0c4e2f4401e828f0cfe0bec43180a70236234407f849d0dd90c261d883090ce10ec610d81db0e3619c4788803d00a23cec085823920120ec480887491b560a6c24682fb10ce20941188c319efa00b46f3842319e10ec602883b11f82113e158894087633cec08582392012014439990030862086c38d803d051a0bec43388251bce00b41188f7c83b719c4227879d089e3c446189009045e19c401e80511e76042c1d890110e4636ac14d82fb0c32219c42485d903b61f5667980508bb3014423a87d48763042c117803d00a21a1442683b11b7611d4028444f8ce217647888c3120120444028830920221c8c117803d069a113c1478bd19f821c467d48bd104ce15347be444f99ea0d64227434d845e00f414382af05f6219c11888491efa3db41164309869a0c222eccf11186240241178671007a3cec08587112022189c3918dab05360bec43388630bb2234467690030862128c96e93c299db042c117803d05361c8c17d88671092014430c848d19da33ce345934f0da633cc7be4ced84621f52388cf111e76042c61890090ce20144342863b076236f46e4871320061cac2188ced266611621d8c63b050e0a5c146871107623fc26e4c63b00a21a14085804b201208bc6de8713093a2504636c03d00a23f0405180d91056218c1798c6d1ed936f6804822f007a0ac41188dbb9eda3df4845822c9863014430786710c7219bc3ecc2390ce11f5601e8fc11eda4e9a1d8cfc107621f62338c6710e363e9c788803d04461f548088295095e41fc431811105f51f567d38f110ce21f54804862d04461c6c026803d00a21ccc8018115079e3cec6dd8201050e0a244a08fc08fab088c01e80510e5e1cf48088d9b20051d3606c849d09f519c61a98fa71e2200f411186710e9a404414a862f095e366c42a9003104e30c480487230faa3f82618c223009a00f402887d50402041c249865a8fab014413390f08e9b3e9c1a986711e22088c026803d00a21d34804862d1b761f5480181150e5610c417e93991b611f56111804d007a01443ea8201020e4f223eacc3100a108063ea82009b77099c3598d55a66e3db23a6c223009a00f4028860f1aaa1d348018423022a365c6d8882710d20bcc618c287186136c60288075005a368e23a8f7c8ce33c44111803d00a23cec08582931b6240243078da3202212bc6cd885520fe400c41388631a360bcc3388267092608326d8c2931e22042c111803d00a229dc83f886305e611d41c84da3a4920142449c4230526042c111803d00a2111468d8ffb1042208c413802f20fe224c43494d305e6174c13383ed08ee424a6cdc115052a240a618c28918623f026cbc05104ce1acc8e28dc91ed9196e2818423088a3fec017865a9aab1a142588633250a1c3a6a8c477091a2032481c7251205346e21184451bce00bc7fd4c6d892652ba44cc0f909f91e7644c83d8853f0a7c3ce4bd184fe3ea256ac5dd15a92f3619d8d1a8c2315143084b27833e4f3a573c1c718d92b562f386d6939f218c46886ee871f0e3c26884c11aa91c3631d81d50e1a38823fdc61b0ff617e24d8c03d270d262601e8aba8ad31c3415f8568929300f46c64927823253f2473c70d02d2075c56a488f9b36368c6d884bf1b7521c67da8f450a2a3efa3fdd4671d011e767fe8f09085e3fca3aacf130eaa40ea37dcd9717a11ac614482911f651536301802d220514363619267019112d601e8a32875b0f841f184b4831b183c0c64099802a02621c7cd59097e35ca0c6d10f1aa102760db8bd880e71b2c8d84051813a0634118809d00e6213404e8073031a01441c78f3b068e557a1c7c18d00e60274807805120220e3c38f829b075a0ab467a8355089f06ec5b443ad813a01cc0c683d900a10e3e80790110e3e00f43a187472a562f341c78f3b1e220a6c08582f910ce219440c88e3111e11dc8e14051909a09f401e900f20221c7c1d68c751456148c4828f3b179a0b2c8048453045e470c788946b00a235d42519002875b403c01e8743179a09f4291438f88a2153214cc2b10d1e4d4a0c6c18d01730d4c05c418d80e60274055818d05621c5a0c6c03d1efa403c13b80b904361824039809d20221c7c0c68d8504e2339414d8f3b037e440c575802d02323c42138c03d04060abc1568b7b1fe234c41c7839d124e30920c6d00f20221c7c05c821b1efa09dc304803d013a1d0c11d8f11005a113a05ccf7d201e01cc04e884d202202e4138818d075a0a6414d8ff11e760cdcaaf43ad909a404438f8eb918b10636807860904ee2134808871f007a0632138c0b91efa08ac358900881733df4426900f04ee182401e90110e3e02e463a818d8e861d1ca95905b1c7a3cec7fd8f1102163c8a05cd00f20221c7c0ea822904563c4480488cb00b2545c601815b1c7a00dc7f887fb06763f7c3a3891d136101ce807809d00e61c6c05c872720ce402205cc0730e363f04807809d1efa09c414287290e4e400c8048239164e08a4a148f1080e7027405c82310172086c039900f1f82))) (q (ReplayFast.packedGroup 6 0x342a700ce7d171937ce01e8c2a95bf071456f4de3898e35da6e4c1bf03762a425b1c4d1152f02fc5cc49ef837627924a2c1bb037e2a921d1c92d13de097215fc2bf0e890e2e1c583a28d1b099c3468611037e496486983af151e25144a18aa1073a42bc2a681b912720ffc85d93df152d1a3692c90d3075e36f44b6876116d61a340dc915d01be24e41ff90bb27be2d8a6dec39d07422d72180c35517ad049618081249b7700f46114db1a18e4f549544dab9816068c5bc4da3807a34ba6cdc9f11ced365e25e89349b2706ec5f24d8f807a2e826a8cd33115a53946934d45a1f22c5a68dc3551a2706a49a34bd197322f445cb4cf38ca2153a676c2d105c6314a650c55d27d531b60df894e9863075c90c891c9853522424f4c1b8b1e151c7394bd1837e174454984cd22022e6a588c1bb16212f260dd8e78962306a45884af592fe06fc4b783b115252b860df8a92954f15c45534ac982fa1e7c2dc8bc8954f024c50d866b08be0562536c4db0c9e4902535cd5f23a231e250cc29b28e126ce1a58c0892071de44814933837e1bb2481c44f1535239e3538d4491bb0efc0ce819f0b42155c8974893a41e4162426c1bf15ad07e63bc81f9066120362d5939d099a46e23fdc6a50b72174446c88ab217615ec9364775873224ca1ffc7570ebe0ffc07443fb828a15c41fd455f90060ed4913855f0ee916d62da8fee8eeb1dd422780e88fb303b44f08555033d18461a986f08abf1c041da8f6707fb200c3809221076a489c383858d0c210d3e2dd83fc82130f9c2af834f28c2042487e88a88fab00f46c9479d807a363a3b5c03d1851113e3af85b1243a44ac96241c98392113a3a6c7a506d91cce11e951c8e272b5ca508aba8e234b2446e470d807a3082376c03d15b51b4e01e8c1a8ce300f4570465b8ad644d2307cc7700f62fa22eccb83215e2dca2ebc9b3069915fe3d2857e87470e8c1d08bfc8bab177c96b45d397060e745b9444f889e3804689444f9432113a2d7c7a5073a495a2d3c5c528f115a61a58ad68a9b4ab488b448d8db60df2242c7a52771113e9578c08879f16042bd8ca109090ec61df80eb256a02ec96643818ef21daa1a7c5af15910d362d8944886130c24034806d17610c2657a806f154109fea898c8084e3069c553425f8b621d7c2b090a884a710c41c0822c8403135457140519e22044412f81db1e2200f410080511f4e0af48088253201208bc3918c7484a7097c028827f1f4d0146100825f03b63c4401e822318ea2aec02890090e56046c801405183b600f412f8f110446080402882532006366c924901084a70144307803d157631cc138901103520a545f480eb18a5080612f81db1e2200f40288f3b04020c24804822f18ea1c8c808884d08ea094a184c20104be09fe84c805084033c4479d804b04be076c01e80511f4e088c1498c7504fe402453b872b0e4618b442a9003202208044138267092611d48e28f7d0c3200b4a7a807484ff3c447d3822304be0144924830884bf3c44088825f04363c4401e8051069a400c1d890090e5609fc388827f069a400c1d890090e56086c788803d04623df47b6854c84ff01441d8834d2006402439581db007a3c442188d5b08b2186412f821b1f4e09146cd90111b2e148c1a7827f1f810ec611c80510c1e0d34801825f0436076c788803d1f4e366c8088d970a460d3c4c28fc0869f013401e805105120bcc10088670ba6212493182831ef90d3612f81db007a01441a691fd20220d3c804872302362baa1a7c25f00a20d346f1834d046a097c02891fd2022086c788803d1f823db414785a705e6046c249800510ce209432d434d84be086c78880511f4e01341a69009048a18b41a780af269e09fc8658477091a0a1c406434f807a3f04144820104ce029c08d9062869b3c447d3804d00a2390c12f821b03b600f413890110c5e0a5410082671c2a08fc7b642718d0a18cc25887130e1e15a408d894e84bf076c788803d00a2097c804827120061cac2188d851ab6116424b8a011ad2105c9e2427184be40247888f3b0216012c10d81db007a014413890110e460a6c6d58d8505f61864246886710c6212441587d51f82028c0d480d684e309c47888f3b00a2113c31d80510d0a042c025821b1f82094c146861b18da1274387870d0e2509c612f90091e223cec085804b043600f40288fa71c860a4c1e78dc30c5a1c8c80182012022099c6a891c484bf3cec10d81db1e2200f412f901105360c2411a8253069a400c392827119c90d3602882530d16183c24982810da50c2679d9011053601443078f110216012c01e8fa72776240c317885520060804413882f04ce346c184868b09261b4a184c0511f82028c249874c84bf097c70542539efa042c01e8fc11eda0a349c582f30baa094a12fc63300a21a143078f111e76042c025821b069a0eb41a781d7061217e453690931d02410412f84e711ce1c3a1a7c63300a21a1401e8fc1069e099c7b68a6d03a61fea1a7c2930402175c9c5434d8c6601443078f11112619b2184c28100a1076e78880510612076c1148da283b70c2433881db0f3a3cea0edc30903b61c6c3388f11007a0144085834d20220a6c2ec82fb10ce20941a790091b5652f4618827f20c90d3e02580510c1e1cf48018db1084610ac7fd849723750d36085804b0e36) (q (ReplayFast.packedGroup 6 0x53c2d68b9316fe2cfc3be81f707ae2f842b3919313e61e8c49d84bd0c8621ec3a4832b06620a9417f814921623e5229ac4a5053a499c0a781bb0fae14f44cd841a894b0a742528611029e4bc46cd44a5829e0a7434d868d029e0a7437188052a02499c2528adf0a691b8e96a8d928d1b053c14e868d0d372d6493389ee8d1b0a743719267100a06ec34d8b6b0d1a2e42371c347029e2f1c14e44a586ea129229ac5350dc62014a808b950d1a2dba371cb9316da2f94401868c8d3727943bb81bf1b920fdc546468d86ea09240ed8fc12a36097229acb592a022d6a252d3db03b507463ae87590dc5053e14e814f150206ec14e814f082a07445ca8b911b920b646258bc083a3053c1a9834706f21e7c14e83b3082a06fc0e8923f123e113c3ab80e905b2251454789430d1a22bc2a6880d05fe07bc0a2832485b30ecc9458c1b24fd07461d9829d037e0d1c20a84a5132e2a840c4c0bb0a99053e14e92d503760d1c1a985ad0b861dd45ca897512e62d7c5968b9116e21e6c6258567074e47340fb8b8b01ce24e449d893f0c9a195432490bb11aa21ec5c28cc1299e0b643ab87590a6a053c0e890e310ea2e1c47684650d36231c0c494b68eeb0d1c1a9817d06f21e7c0df87750ace15f64b383d7075e076c9fa813d1f4e15f47e04967a47e3c7c47b8b6f1702259c5a048f79b7a1f740738f9b1272089488a8b2905121d323bac79f06f205f42d685c317c62a8459e8b7d094a2dac1d081f7215e24e449d893f217621ec86e87bf299e453c2e88535114e02fc23d8bbc894b0de45f1868d2b310ec647b8caa853b220c1db9329053a27e40df829d11061dd425281bb153e26541d844a5853a0d1c1a98883076e06ec5bd8b8f16762da41bc81f7073212923bac29d0eea06ec3088a9e8eeb06ec14e835316762d541658b68853b06fc0dd835311060a743ba83470b5a47944b28aa1151e2a2464f8a9892cb47940b483b08eeb0d4c441829d068e2594548877512d925961a983b712ca0844702944302c254224b2c3b7265225945518a8d151e2a241bc896787322bf24b2c3b7265227dc2b38b5d165625944b38b3f0ef24c1c1bc879f1d62247c1ff8b3296bb0b5c4b64a8b87fe4c1a4fbcb6b05ae2cf214ec5ad053a0d1c1a986f115162a843bc8a8e853b220c14e835316be1dd616b8b2c853b0d1c1a983b713ce4ca478f880d053a2cac5948775167d20367d589e4853b0dd44fb8567101a0a74547480d8ace528448c891b10ee42ec9ce8b6d0732568416c429d96ba2dfc14e880d01da2dd24fbcb6b17c21dd45be48838376220a447c23713ed1c661108dc083030eb49704125830204920fcc7a51a19054e0a981f88df71bec44746a7820e1a9a15bc2b70e31292e1338a4a8ef708bc3bd42db8aea0b6a5abd377018d2d461de8c628e1b03a438642a985620aa25a7c2331bf917de08c8c148aa3154466945f5892e33c220ac5f70be904ae2e28414803b00740954165877205925a5c22725412d1626f8baa954b4a1c7ac4a958bea50c24ccc3791cd9264e07c816923a5220e4cc8bdf110616b45ed85670eee27144c983b301d656145a18b7b171e12f44e84999837e0d1c44185ad152a26645f18aa5247e0d4c5a88b4e93330d4c4cc8aa1151e2a4454485af8ace16ba4ccd259076603ac7cc927f2516163c2a389990ace2d0c25e92410ba2194446b8b2d24622caa5a1c3ad2722037a4ccd25913322df45c88b451ce61e941ce844d12692a5654a861115492a562d6925906a62a2e3788a891542194492084cd09b64c4454c8bcf1529220e0dd8a8b138a2e3c5ef8bdb0eee2d0c1a38b7b16d216b42e1817d0f4a42bc49c893b11aa21ec1a98b3b23a2245c5d78535114e11848748bc5110602fc5dd4b4396d22f7c5aa8b8f07ef05f41ba83f6951706ec54543698a160c341b44a8b96862a2c1a38b4b128a2f8c2b38b810b5a2d442e888db11aa52841a98b4096a3135405f8bbe96972d440df8aa10ace0d4c5a54b518b5a0b5c5c492590f4a0e848d39355127e43745ab856713e64c1425e84cd16a12d5e1a98b3c96a32d4405f8bb5257a2ea25a8c0bf16652d1626a80bf17792a2e5a182d116b62a2c1a38b44969f2d445a04b4b837e2a845478a8906e30e9c1b84b45a4b22d0c2d68b89090a1e941d08b57168a4d544f985e9169612f42668093239e2d3a5c4d2590dbe2e445b88567074e432426684d509b62e245c39101170925b64b68761075e106a5a1cb6b16de159c1a98b29068e2d74a508919218e42bc5af4a8b95160b745a14c6382c6318a75cc46b09d64ac48988185030645aa754cea909b6349a754c4cd09aa34ac8808d288b97172ca618bf109e2299407785490b1616749c893a09d4f1c0c9684e8199fa0d5c8e88c649b2f12f42638a2916913586a6083832b0a35745108d271ac20d7c5a487a51b2d39f673e8b97098e13445cd94c3173139f64bd897f117a02045cd93dd09822e626dfd3c70bb12f469828bd08a6716b42e182490f4a0e840be90d30e9a14cc3bb8887222a357486e88c712724d9423087df292635da180cc4103460c023f1c3a10f4a1f8cab786db25a236fa73cc3551b252f1e0dd8b9316fe2db46de87a50efa4a4488a89392ade1f8c5e386db037e4b445514e43813a2c12710c70306f938569538bd4946f00f451b4e0b807a) (ReplayFast.packedGroup 6 0x36e21f4c3e9067e002c2d6803d101e36346ca87a50826343ca2b877d073a4d546ae86470d19104e1a5800a87d703b4add43e980160cfc01e812b1022014404780911b1a3574665950286db0ecc2a6436991ae236c86388d5215e375c64e91d11b510cae0ab832a86a3173c70290b928450cfe1aa800a865706649ba905683f34b2c7b6414983f2341a095c3790fa9049601e8d8106f234b206ac03d2735034e01e8cfd06f23442005c149007a002c6a14089a8be0c92005c1bb029200f44738369029200f44bf897b06a2002c0448d8f0d8a32c4862917b0ffe2f045cc85351c361d5c3b385a929ce2e5c27c874681130d441b487ab029200f45d1856701aa2dcc00585ad0112236446d88ab11aa528459780bf173213540698b9d0ede16f48858e110a16002c0f38149007a25fc4bd85cf0b5a2bd44ef9465017602d4a07846108c6037c89b8b9b0fda03949ff40d3829200f400580d516e62e8c2b385ad0112236c46a94a1165e02fc5cc88d911ae1de41a884d50016079c45591551102052401e897d12f205f42d685c315ea2d841cc841b050a091c19f832b0b021e9c2bd847f0d3a0f9c1f58b9721d22e6c37091331172034c29c8413025604c4092432b8cba05f401e83e906da0cac5cb441b89aa22ac0a485c3007a1a5c8898b970af60fa63cb928108c243a45cd4369829200f44738149007a2e943cf835102fa002c2d683691746159c96c8b9b0d362d8405f8b99280e1304a9888d7118a14c48aa8a1886d3052401e8ba506f22e8c2b3800b17423ac454b435183760d4406a800b029216b401e897b12fe2e8c5b98ba7247e159c3d290af0ba6239c49f893501d6437425e8121272202246c780b5283639f21a8c1bb029203541e1800b007a25ec4bf841b11cd03560a480d5007a350a06ac4a502c6002c1b483bd0f0a44e406a93cd12ba163c1a840d58376052401e88e7007a05245d185670b5a12941b494d91742022446b915512fe0ef40b1878522721eac3fe830d001617643ab876d23ee2e6c06a876f1739035601e81491746159c2d6808911b6235446c865d11ae45545b0897d12f21ff436d817d0016141c28d8517026a04c405f8b9907d244cc29695311172034c06a878d0f4e1ea493c45d9877a1e143d587fd0db6058c44b8b99033e033c076929717350da60be84a50016052401e85d90d8a0da41dc93cd082a1684708844d1782141c0dd897b174e1e94a7b854d17360304a988b9886d312940dd817d02c6002c0a485cf0b5a170c01e897b12fe2e8c5d38b610ace27cc3bb87a5242224e449f88e721ba2d8c5cb8369173a141c453846121d22e6ca038a968bb3129400581490b5a00f440785d9279a1a34628875703762e645d18ba717421ddc99845d9829206ec2d6803d17462e9c5d08b610ace53fc04444a58376002c0a4803d17462e945c185670f3e0de40be84a507764f344058ba70b3e3a8c2ec8665017e29945cc95311735199601e88e68bb300f45d185670b5a2e8404488d7218e46aca7b8b9a894b12940a4803d12fe25ec0df8a930d2a002a252c03d02922d845d28b8302fa0de43cf8ba3001616b42e1880b174e3a8c4f987772422239c49c90bb114e1efc23d8a96811343dc5e8400b83760224005803d0292148c2ec917b0ffe38dc25245d9807a05242918b830112002c5d281bf152617645b9866516c21a6e07588dc8ccb00f40be81bf15261e7c2d692910732221c44093d921ba24a482c875711f24b649ae9365173517660a4803d0a4606fc549897f12f6022400583bb077a5514ac389e701be1cc40208f6a894b00f45c1930d16c10f3e29e89528657062c60741f9a2f23412044c1bb0112002c01e81490b5a2e0c5d18ba70ace1e943bb81f911ce0cac75395850a0e2e6c2e98dbf173a24d43b784c126b90cae0a4803d17061e94291837502fa002c2d685c311ce3a9cac280eb173617642e98dbf2a6224e449a8b971732445445384bd257e16fc361836d08c2128424d826920ca3c920fcc149007a2e9c0448ba5007a05242918b8306ea1e940be85ad11ce56142ec85d31272445485d836d04da52da044c1bb001600f40a4852316c22e0c5d381f90f4a0e8488a89390fbe36b436d8b9b25a2239a005c32b094a00f40a485230cca06ec01e8b8302fa2b84075803d1746159c4bf897b17420efc95685ad23ca47b40cf8b431736002c04485470aaa12f4a6385d127ba160c46b88d9173213ec28388ab0d460f3c8ee466583761992346c58f21e919960a4880f0656129401e85230b5a2e845c18ba3174e0dd457087a50eee01440499585172e174c9aa4593910207e214ec03d06fe0a722beca3b21651296252814906b5129619581bb029200f4ac28ae0865705240dd803d0a462e841688b60853b0dd469a414986a60a742528149076610540c4832b100a48ac3628e1b1da21d9c190831f062e497484081d704b647542c994cb28ce1d1c31c866511320b22195c1bb053a12940a4832b03133e6420a814f876606220a4c29d0292053ca8092671289053e0a4829d094a053c29a81bb17ca266c4ce83b710061fda29ac5df03e20a963608e64829306ec252829d054a201470d876f089a03a43ab834702921f5c0df8dc9154205f43d28ed5031615f2195c14f1ced0a960a4814f1b3505260dd8535075e0e0c1a3829d24ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32941c241258016055c06993570ae604ac19f814302ee0494896858f08b904960a1910906ae15cc01e85bb1492439ca588757144227043258a4281a7002c069815707d60244842857501aa13e40958ca5067e16b401e834b292a04fc092936f11e6179451489ff144a42343bc84c129d61162092c00b01a64214190834b025e04ac06a833f007a11dc24f8bf5024a290c36190c5198e515a092cec5152a0522069c12b01aa0cfc005803d0826034c0ec85e50022074c4ff8a2d1442101c3bc8369024a0804512812f0b521d5c1924125a18a04921b4c03d145a2434521412589ee00f44ff9457148e163c2cf839d13ae126c3618a4281a704ac2b3800b02ae329406a817d067e16b401e841b06d256b452792d901a604bc09f813901be009c1c180e523de0e3c1f48c29093e35c467081251b0217443cf88d72a6223144408e4b1c0d0fa601e8bf507d10e3e2c787ff251a1a34291832303f1034e06a800b06d24b6420d84130256159c19f85ad007a0d5c27d838f2612236c46a853301a634246ab91d118e114ce5278157194a44740c1845d82320662069c00b06ae03541b492d9149e56b420d84130256159c083833f02ae16b401e91db22b213ec1c7930911b6235422e83792946034c3ff81c32b3e36e492a40d3807a29ac069445d807a16b427d838f0e3611743ff8f5308023bac78890031ff64a3c09a87371eae18041f38b4a89f7354c6838c6f09ce358a1b4c41b082604ac2b3800b02ae329406a833f0b5a00f4a2b835f0b1e167c2d08183241244741b4812f027e037c1c183c314ca35846cb8533257245e46c1436980160cfc20994570b3e00f4095835f0ace03542d6835722b213ec299838f2612235c86383691a1242bc6c14369807a0d7c2d6838f24861d5c2b39309121a15a4a518e3106d2034a2b4c03d071e159c98488d9115620e41af85ad24861d5c0be845d198e1a5ca8a93128a67354c6838d631ade131c4e844fb81da45f220dc4130016035419f8477017e127c20d92d9218a0cfca51812b00160d5c22ec5ad007a11746888d5f18f235e4273c7792a9d117601e879f121a175c3bc8c5e88372a541e1853d29b50fa66b691791abd0e165088b49070a106c50d833706a104ae005812b01aa13e4762833f007a28fc5a48149812242142ba8157194a0d5c09f813906960d4420d412b8016035419f81490ae605f40ab803d06ae0d2c884814318ee28fc5208d0f02561f540bb8e710f3e53ec8408b4905fe3b246734201944245e4512414988260cfc01e8ca101aa16b46ae8d7f1a1e05246b584d126120f9c46b88d9218e22ac8578d9525b241446bb4149867e00f46ae8a3f001603540ab8a9509ee02fc6738523294642fc29982491b2a3edc96c8de281ef204402840f38b423ae206ac33f007a1174906800b06ae002c06a8139027e0fa422e81490ace0cfc2d6803d037e03cc20985d121561c4a079c94f099a08040798ae501ee139a06ac3e90016035422e8149067e16b401e8357082606fc2ba856702ae253c55d8ad70e2619443bc89192482431c2668201137249942528ae50b7e03cc20b846b0a22060c3f792ac81e712f427084cd04020254572802701e6139a06ac00b06ae11741f4833f001600f406a812f028613ec2c140d588ba05241f48567067e16b401e84130ad2160c85282010ba2236c46a80d52942213206ac03d18f203547588c6e840313841004569867e00f428981bf0a072bbc56b83791205117600581490aea0fa419f81570b5a00f4652908501220fac1ab812f028604fc09c834b064205a42c18bf50a06117451c8027083647bc1a8868d2b5a203a22ec15707d605a40488ca50aea15a43218651138223cc013845d08b647bc27a9239198d15a60ab83eb02d242140978091194a15d42e995ad06a2106c4f682d71381140e2d6803d0f3a31e46bc8c9f1a2105260058357029113ee5fa91be82930fa42d68567007a0cfc0a494a50ba2236c46a85688293002c1ab800b02ae32941f484fb025e050c2c18bf5027204fc19f85ad007a19d42c285030826174c0a48b7b147228f43bc8027117649048f787570cca1a320a4c00b007a16b419f83e909f604bc0a185830b0a2fd433a85030826174cad685d902921d5c92788bb0cba1de446c90f71a0905262c285d30f56225c99792410ef205222ecc03d19da148a2e9c80f28ae0d7c34687571175140e01e88111abe40248bc94a3017e35b227dc4fb06ae002a27dc5ad07d2159c01e833f09f652942e888db11aa176400586750b0a174c88487ab0b06140c3ab878e8a071a542818f552042145420190168d2b225c4824569867e002c01e81bf0ce22aec8e885688ba719d44088f5689f717641f4833f0016055c01e83570ba6204488484fb0ccb12f423980ed033e06643f6859f096d13ee1f48583067e20443d5803d0b0a19d400595ad0ace055c2d685d111b623543c787570cca1a540c58f55023e046c27d9159033e06643f691568d2b3d3428a84031fe919962df803d112e1f4c29190bf0d9237dc99d4647a0da1f622ecc3e9067e002c40785d3807a0d5c33a8f570b0b4c2ca458d5a87d30cfc01e83e915d915ee3c1877f20761eac95288970fd21612298c33f0a5b00f457644a595e242bc56b43e9807a0cfc1f48d8d001656b4673835705ae31da20dc02711e6) (ReplayFast.packedGroup 6 0x2b7454e8aff15b2255c580856f1126528448d90bb0346298c5588af907fe47b2203c3fb06d90ff61da93f283870d1c07981c307ae0d5498a821b1d964a4c1db81f707960e141bc8d4d171a0dec6a443cb87623e9a0e1c0f307960d549f993152526070c0fb83fd04363c7c1c28f9b05aa0de456e43fd874e2c0a1e5c0f307950fae18e913c87970f2c56982ef19e90fa62b0855a879f1ddc89d43cb85aa0b5c57f43aba7fa31021c7c1af156d0e260d98b22870b27c45eb4369ab4a0e9c43f91cc83870d1c0e18c43187e2c746008c0b188248f41d395a510fe45720e1d14903462f540e18b6706d22f5a1bdd5a5074e21ec49d916286d30eac43f89bc86bf0294648431986aa3b2a15fd38d271d092e6898f0083c306ec5f682d72aa9070e0d48b78824b0c64125852481e70d540528bc9038606a40f081bb037e03cc1a38355014a2c5c54380a506f2159c7588b1f01a60d4c829812512c6258458783fd10062c341d889d8824b0d4c05283790ace3ac458f8b0f0ef21e7c0be85ad164a04941ce8b15126a130458c88bd06f60f2c47b4201814a06ec58b41e1837e0d540528b11037602945e481a903c203cc0528a87068e02940698201162a0294587896306f204948bf88030abe076c58680bf06a6046471b857c824b42bc49d88d523a20492100d0a521c604bc3ab899883c3029458881a9014a2f24079879f06f2034c05285ad0376344c1a38b0f024a1de42b386510f7a29b45664153802e39d2069c1bf01a503ce1aa80f2824b0d4c58440d3838606a4069815306aa499c092415381d20d5410040d386aa054c0f083550352034c05282bf276a0d4c0dd8b0d05ae2c2215fc0e9040302941a38e45014a06ec5908b0f0ef224320f0c0a51a35034e06981c386aa054a079c0a52689034e1aa81a9014a45fc05280f301d215741a387a5014a16b40dd8d1303864964587839d25724d5426684d5162a351406941c3814a16b40dd8d1325522c3424289f30812135405f8b1682a702945884125814a03ce0dd8a8681a702940dd81a916310296069803d067e0294005910901e604ec2d68d33037e1c6c0928adb1a4e0d2c96c835719fa34ac2738c64814b06fc09d8153007a002c19f80d3014a34cc69b90c522f628345078d2d15b634a496c81491a56340469340f3814a0cfc01e8a4701e5054e069833f1266034c19f803d115a029469b8d330276002c2d692d91a5656b45078a0d02920d2c6938cfd098e521a09dc12b01a60cfc01e8d31126616b4069833f007a34cc2b38ea90ba2236c46a800b2b5a283c506814906963a04693412b867e029401e80d31a6d04965068d3102562b6a064c267019102960df80d3067e00f450687d701e6002c88480f301a60cfc00581570b5a00f450786ed1a5a32940928d27014a03b40cc858f0b36167c2d081831d72447469485a922f21d5c097868d22b250b44074125829242140488cbd01d60c848af880f0d1902966958d331a4e04ec9b2958506ae236c67e80a518c903ce0df80f3024a034c19f800b007a283c3768cbd0b1e52c2092c03d067e0f3c07980d30016537c37640f3867e034c01e81531a6e034c19f800b01e600f469a86ed1a6634b4a609085070604bc86640f381a60cfc01e8125141e03ca092c33f007a034c00585ad115a1bb46998d2d1a4e0494ac28a9506ae16a427d4153867e034c01e83cf1a6e054c069833f00160524376415382a603ce069833f0016055c01e88ad0dda34b469380ed0b520664694858f0b3603ca0a9c03d0b5a0cfc069813b99b634cc693957f1a5504966a88d3081ab13449b140d3837e054c09d800b028642941ab91090a2604942b380d301aa05f419f85ad007a2bbc5718abb06f21e7c209835f15ae1d5c44e8779227e162c0e181e115ca54c426094071d26236c22388d516ee37a20e1cad715de1e7c2e1880b15e21294751839d12724ae485d9473114d054e069833f007a31b40df84130402049409d80d301aa05f419f800b0b5a00f454d82bf15c60494069833f007a2b5c3bc80d5001616b41ab8abb02a645ec3ff8acf03ee4a3ca51818b03861d5c8de4153807a2b5c3bc8507129a25442b3817d0b5a170c57884a50f4a0e7449c893b114e4ae4073865d11aa21ec232846708f219343248cc102a614643ad81318262447a15fc50715ae254c2b3857502ae170c27985bf0d86431457884a50f4a24e449d88a70cba23542308a1d07ca0fd466091770a321d5c321812f198e1f4c0bb819921e649d415f8926840306fc092800b01a60d2c100413b837e04ec005834b067e034c29685670b5a00f43388ad715c613442e888db06ae23548e88aba8277002c09d834b067e034c2b981430a5a144c8738757037e0d7e19f800b007a2b5ca47877929c504ee06980d5067e04ec092835f037e00f43388a9b15c60da41f385a90ffe1d5c20081c329463fea1b4c03d0ce22a6c5718ccd15dd0d7e092813b067e00f465080d308260d7c0df85ad007a19c45788ad715c613444e8413b81a603540928413027643140df8201867e00f4281413b824a0cfc01e8ca101a60354005813b2b6a0d5c0df803d0ce22bc45678389157504ee01e833f082616b465080d30276174446b90c7037e129209dd4a72955049629880d38016034ca7781248257421409d809109f23b140ab93570ae6)) (q (ReplayFast.packedGroup 6 0x10262528408895312940528408894b00f4ad8448d8752429a23cc3530bd1117601e8e24889f16ac9e0444da936202a20dce8d032a037a070c0e107f90dce1b9826b04f23f5220ac03d1acd104e01e8a38880f00f462943fd9ebe1c94394902881c31c8c3959024800f3d740708beb000d0f2e04e850c876b38dc7b5431ba13a3daa092c31b02490ece832896a84ff09fc56343ab9a2e33bc1b48c82874b03bc867439f8f3647343ef8b7b0dbe335a1c7c1af17790e26894816909de12ca1c2c4ef22950dee0528ad886e302945bc433f867e2f62181c0a516010a9619f8bd284a315bc28f41c5a49638cc0d781c48417260413241898312304c0c48cdd074a33fa100c2af056245ba0fdc1f7126e0e9c1b8957d127507962ef81e9054907860f0838f07550786551838917ad07160e28ab2829f43643fe409d86a6027209dc5b30c4502760f2809d03f627244e683551672068c5f6814f03ca07ec633809d0276499c0f08c9506aa2ce41a38c6119221ddc1ce814d215e24ec43d832f06060cc441a89390cba323c2a78645269a190c91a85ff0f4a272c4e387b518ae1b7c10080e90ec6524448992ef119e094434c84650d050806630814d02fa16cc53e8a1f017e13bc97785db190d07ee0f281e1013a07ec6e98d4906aa0d1c68f92a924a62f545398a7510f656940a78cf683f707940f0809d0276499c0fd835504020d1c91e820b06f62f4c5bd814d073a153c857893b10f60894198437b8f4a19441bd856f19e61e543d1891919ae431c25487db091a34621bdc7a513222de41ce90af01ce24ec297844d10f6245c16c8b66841707940f0923d013a04ec9338a7914f62f646e78d230ade0534a50891910ee053c6918b03289e0cc2100c09d027607840f281fb06aa499c50a8a171a9a351c5c687770ca215bc3ca8919218e0d1c67f8937029e33720fdc1e503c2027409d926706aa39ec1a381fb188630f46058cf3163907ee04e92671cf60d1ca0e85c902fa45243d293d51b62068c49d893f12322de45e9887b2942371ca3191d10a5211345b38757175a438c5dc85b70bb6231c5e1846126d1079619f81e503df0d5415f41e5867e0d54954809d027607841aa9267067e344c2d6865103524d243bb924109aa02fc10041e1827654040f280d303c20d548ff41e183ca034c09d93b52a02027493383551e0207bc0d181e083df0b5c5b341e5827620040a8c7ab221504ee04e80f303ca05446338c93192a05f41bc905306aa0d1c09d8b3918c232446278c57215e24e449d911510f61d34144838082a30794079809d02a2352c6ea81c306aa0d1c09d8bd71a42374467c877d19e656946e6887b12761f8a0e1c0f3060105460f280f3013a099c2dc815106aa0d1c09d853d02fe0de40fd81ef0386281c68f8cd7247a15bc90887a31272190c328865521762dec68a94b701761a5c06f83d728e9070e1b481c319ed07be67d8b03289e0ec40f741fb97b22de45b38dbd076207dc0f7c3cb07ae3e6a0bfcd491a9a2e3467f837b19b905460798355068e39ec6d592a902a2068c0e18c4282a30de40be923d0b72262c4c78b1d17b250740a892251b624f543ae8759125224e449d893f296e445443d88430e9a533c0bf867d03f641ec47441e581e602740f289c9139a07bc82941e581e602740f292d512ca082c67c82d71b99082e04e81e512ca4b54079820b19ee0b5c6e5420b841602740f283b7068e0d540798f1f070a281c50481ee870b0de41db92d5070a15bc449839f19ea52041cc8f9a873f528448d90bb24fa0b5c3b089f5151633ba1c2cb6705ae2f4a105c09d03ca03cc50a8a1703df02ec98341e586aa03cc7638355255202740798355068e07941da81ef07b20d1c1aa88031b560de41aa8779089e03a41058b1d187a15bca50891b2176298c6199491106230b44608c3884170de40be83b507363a1c0d18bd30ca23ad47f487570cea438c1058bb90b6a2f0a0f7c3551cf5079673d8379031255540f283b107ae3e9c0fb8daa83cb3fc440181e483130624605839f19ad0796aaa82d71e0106261cd8fd882770ecc0c4941e813b0d4c09d809d036e3c7209dc09d06a60d547908a88813b0d5404e813b100a1b149158e1b0eae0c7c3b7876724ba03a422680d301564a8c3a18643070a390c0f28a5f0cba246c95387770f250796321876f01a60d54226834716f22e342a08bd482770d1c1aa809d07fa101c20981ef036e04ec5808aff19e62b6209dc13b035207920f7c1b703de220c56e4413868e0d5420984150f4a06fc5bc8bd3132226345ea839d215e1944073893b089a15ac46a887b0ede2eb46e381a507f62d9c1b68b1c882b37245c6441395222a3c5508a9f0b5e2a72203c09d07fa0d5420381b7128a2c12203c94517b10ff61aa8385aa023b2a0f7d31f15b9070e1ce90af029a070c2a741e595562a1c55a8cf31565070e49d822512d102761a381c301e60ff41aa838506aa38541aa923d08262434074840708360d542098ecb082a1c6c91e890d01d2101c71083b30f3e0de40be85b904ce4a4c04e81b7215e171c1ce898d178624e4743836d222a42ec453802903de1d34a5b868108c607947b74407960a2a744ad8ad912ae068c449854f15621d5c32a840715e5104e1aa8e0087fb0d5407981c307fa0e14209841b86aa0bbc4e2441386aa) (q (ReplayFast.packedGroup 6 0x99c77847a39c3610223c0c26718f51dd61338dfa8ec7099c99046b384ce1aca3b0c26723d11d7613391868eb3099c8ad475584ce23aa3a4c267213d1b6613386d88dc7099c83246d784ce3bda296c52d08111aee35d840885070a0c204427d84fa1022140c28108111b561338ee484b7096c20446cd84ce40f20f3c1e7081107ce13381f284bb099c12e46b78d6e1022363c6c708111b2e13386d48d8b099c36b40cb84ce032a131c26704c5098613382608d431b2c20441e983d210220f8c1f1081102d605a8408817702ec20443ff912e10221d7c6cd081102fe05f840883b7076c5bd8347228d076e19386e31b9a451c04e840914de0dfc3628bd3049627141ff86d50d421d2406f85d306da0e0c1d781db1b9d1d2601b803f1e1a05b47a743ffa28e1b8c6e686c5049627145e981a314de097c2e98d471b960ffc449425f88ee05fc12f4713a28e1c461aa824a8dc71b143718d468e0f4d6c16146e397a63eb48a395011b9e05f48a3809d08120dd44e2834707562deca4f8cf48da33cec3f68f2e8d9f00f4367835518491b3e05286c586aa451a29bc4c5071a14dc82a46c1aab2009a34fc14b04d609a471c469b911602ac00d443790e209b421b8ff68d33412c27a924c8a4b0c7418f85248d2b4aa4328824a8a1b09ac13c8fd088370c7c04e841b08121a5400681f319a20d5430d8805198e029c0ce850c8d2b106c04e81d3081211d43e6880506aa010483180df0a1b07bc246c2e30495106e04e83d7008233421fbc0d32aa90f3e4d7835e875302f406f439f9b9238021afc0a515810a8683f82a086033ffc13b8f7284bf374c61f8dd107560d541a38d1f17aa33dc1a9836906bd076e3cd839f1272445485d954d0fe2351a0bfc1c101e60d1c180817f03b60d5412f8b1d079e03a41d4949118590ea60ed830102fe097c1aa8b1d06a62fb42b7879b0caa4b04073425f860205fc0ed835506a60274204837f03462de459c83a9091a14340dc80e912321d5c8e890e3175905fe1a9809d08120c041bf81db068e0eac3bb835504be03a4a48817f07ee2d9c62b8cd719d619542a7417f82fe319a180c09d08120c041d5835319f20b2c64940138026106a346c0131d191a0e009953486db004c1b6468180265032195c0130655052600981488af7004c2bd4671802630c216cc01305b11536009854c8cdb004c388466980261d520c6c01303191996009910c8cc7004c44f464d8026409a325c0131ce119260098e4e8c8b004cac4462380264b6a039c01300e50596009816482f7004c0bd4611802650aa2fcc0130e0d17ce0098f928327004c0c945f18026330a2f5c013258d17a60098cb081c7004c07145e5802651ea2f1c01328cd176e009916c8bb3004c87f45d380264c1a2e8c0132a09172600994408b87004c33145b580261e022d7c0131f61163600992028b0b004c492457d802646a206fc01301bd15de00992cc8ad3004c334455f80263c4a2adc0132239150600991368a7b004c8874533802643ba298c013123914be009903e8a5b004c81d4529802617e2013c013004d147e8b1887f07010eae04e861083b7076c73c8dd483b7076c1a38353192a0d545ec923d227603a4009835517b2027420481a318860b2c16c8cfa83b70d540dd833f22fd07060ed81c11b6d076e294851f0a5214b40ed8013068e0f3c07482d906a60eaa296c1bb0a530d54291cbb9014a06a458b451f837636d2289cb311762194c59e450da18e47346d545038bca17ca27dc4fb1da63dd227dc27504f23e22273c26b1dc1132600993dc89670ab410a4021a7ea0082254cad5298911e60908bff18062b543a244739ef609e47c643e3802605cc8f543b5813a0ed420443e18aaa151c65c43df807a30721d6c6a1013a00f44aa438b871633a4615438588e635646b984c91b090a16a52943b15d1084e01e9384842300f46ac41db834630ca0e0c0a5035230da0b4c6c50811030e3c281d503b20ef40b18344812b3144204401b850a006a012c58d256d0086108821300ba4c8c7b584930241006e7b58408802700840d484a9003616f41ef80252b1e1d5c01085ad014a139c2bb801309f626fc4da877729ca490c4d684bd0129009601081a90042029441e402189ce140c9874013803613ec009926706de0f840b483e300263c645f8853d0036499c41d40138026008400d8a4d0189006e00d8a3708f200f401283e102d20f8c78c8bf10a7a041c00d84fb119226aa012c025003613ec2f885eb0bc61b3c06181c10cda00f45118a45144e28f4327869f102240b20e0c4a9070a05a2061c01300420314012c01b146e12a452481c0803712a40128a490035009604e932c8037006c04e816900260f8401080c313c2298200dc013004a008400d81db014a06a44dd41db813a1024254816907be004c2f880210bc60dfc99680c30b7613ac5ee83ad09661b4408c873103b513ee53a80a5180911e60df8478895300f42548a7501a62902254c03d0a0612a427d850380260084281809d018602740b483e113c24cb2281c0a5146d13ee069930e89cf00f45208a37014a12a61b789aa8383070458544a58aca4c0a23cc03d12a511761409042872b0644777439387262fec66f839719b50e4e1ca8393273d0e5660c83951821102622e84a9194e12945a9803d0a4610240db84791595) (ReplayFast.packedGroup 6 0x11e41a383250a0623a41884479807e0d5404e869f07a2006c1a9847913a2276405b94f109161f0c43a89cb267511e61a3835306aa006c04e88030e621cfc402873b20a64cec23c89db88ee206a23cc8eb08f2089455249d993a21b2c3e188ec93a31f2424c86ca939b11dc1aa881a93971a5415f41e1955a07824e4c0d315e5271e91b8526938b27c40528bd6938720e42d149c18a86151c03249bf8192027242cc0c9240e126405490350f8623da406c50328011a4e349880d10b209724dec2751ec926ee05589348ecb124c064446d813a1f6c1da43f987e6438c50e83f90eca11b429449b58aca33624bac5df12e914ee01e853a935f08946e149ada6a6006a4abc02f12ad06be0c781ae923f075448f42b78e6e0ada378c6f1013926ae0208283092e032a4cec26d1cbd266e1128da08cd31a8433440b1856a02c24ccc24314b5241604e8904803b144400e499780ba04824cac0b50a8126462308796931f010c903498d829609ac1368e9a9317051c192406b807a01aa4c0c8bb003525fe01e8d5c80d701ac53f497d92fa390413c8e3892fb09d413b8e9a92d7396c73087b71ca1054e8268153246525564aa827704f23b8a4aacee904ea3c32496c61b12d5247e053805d004d213e026884f095d22be6c3870b184d206e0bf92a88fbf02ec06f472f814a342a389c0a515d11c2e0528d868dbb218c66246cd814a398a357c84913f9193639891af10150636397873b03190e4e04e93ce87170e4c01e838a8c3f0174972456d89a63562151c2a30431127e01e849f1af50e961d281aa858f15b416343458f0a0d1226cc6330c720b0a26bc4d715d213640ed44d789ae135457545f9814a255221dc71b007a10ea266c03d18e510ee21d84cd1ac517266118c1f099a30921c2c03d070906be38981af054915b619b82c48a1f027420344a18d1e098a095c0a502550ca6194827904d63f12194cfeb04da3eca0f4c5db1b72009a095c00b12ce04ac0ed84a10a1e07a419488110ad907a6287800b12ce074c0f488110c99143e05f800b0f5616fc38581d30a1e17243e9450f83a614bc287800b0f5616fc1df80eb208a074c2e781eb113a02dc96780268943002c09595ad09420d6a2b6c3bf03a617e430a832322e2403a250d5850257002c09587ed094104ae005812b12ce247c0ed82d122310ff6366919e82570ff44b3812b06460464028412b92ce0ff4095863b0c56014414e80be8943074c1d443fd92ce2042191c03d1a5e0de46c4412ba23200f44b28d2f06f22edc79d400b92ce0ff40058953064604ac35784a109d611ac874803d1a5e0de4028900313b61cac80444a18d5e00f400583fd12ce04ac6c5832312a6074c6b9871501d634bc1bc8051007602dc2bb84a1173e21bc2ad44a181d60de479d8ea302fa00f430f879b0b8e16e41c183b9056a1f7c70589390ada22bc4538d5905fe128427a881a8d5f002c1fe896712a600f40958d8b0c3e0c8c808837f017d187e36d86dd1cce35ca194c61b06510c8e0058965007a0c8a2c1c6070d5d0c8e052800b07fa259c69783230f9a186c1d7837500a208f44964323814a002c1fe8d2f12ce187c191876f0b0602fc1ba80511ea624b409993ec8017002c1a9841a80170d540c7800b04bd0ff61fe897d12ce106c403497d86a60ff24bdc5db033125e60958d7a87fb259c40740e181c21c9c1fe49758bce11b42be496792ce02fa4b9c5bf0dc607cc01293b092cf02dc27b81d312ce01042ed8969033211d43718cce92d313dc05b896892db202c3a3496b8c2a1d124b4c86f2705259e07281d312ba13224b2c03d014a36224b1c61b03e61b1a4b0c5cf253a074c264495d863a0c4c840495b86ea352a4abc601085e2d2a3a1c5af0e8525560d483de8e230f7c0d48414860b36240528304854b1c4458f82a51b1d1c466c7818f0e21254e4a881db02561c424a8c03d03b604ac731470787721532133c2670e0d1a6613386988bc3099c882447984ce11e2010c26700410ca613383288a07099c2f044a984ce140a204c26709510e8e13383a28767099c1d9431b84ce0c6a0f2c1e508111a0e3418408929f2cdc204457b8af6102204ec09d081102260448408929b099c56a494584ce46ca29ac535081107e613381f88b97099c2e54943954e102249fc2671a7924d613391528cdb19b420442a984ce0aa2334c669081124ce133922e803f099c00f40c784ce031a496c267181924961338df6923f3264204491d84ce468248bc2671b4d244e13390ec8b0f099c2c3415982b21022482ce310811240e52a840891f34a9420448f784ce491a039c073081123b613393a091d7099c8c248e984ce4932473c2671bd923761338b56919f099c99148c984ce4352060c0c10811231e1339182841b099c10648c584ce408a45ec267213522ee13390629173099c85f48ad84ce282a44fc26720950076133801c913b099c992489984ce38da44bc2671bdd221e1338a2a9107099c482488184ce27aa243c267090d21fe1338a0490eb099c79446f184ce1bc22f9c5f3081121c64e18408909b099c8e2484384ce3c0a41ed465081120ee133955c9073099ca6b480d84ce53323fbc26712591a4e13386928fdf099c8c447e3a8ba10223edc26728111f661338f8e8fab099ca0247a984ce50422dac5b5081116362c684088f4f)))) (q (q (ReplayFast.packedGroup 6 0x1aac47d906913f6382468e891f05c225ac203822320a50d863db8ec31d0a0d843768115021e0b8468e8e18879b07c40f3831f0626011c31081f907aa142c8e581d30a220cb4247827d017e1a0c0a583cd088b3a6c7418ebf06c21bb408a810f1bea347470943cd879a3b0c3db8e94879b1ca44a88137079a04548758e1705c1101e28885490a9601944b589930512088c20343ef8bfa18b44ce43d5863e142c0f891cb07aa08fc37180470c4207e418e859907fe09f4196844503a60fbc31985030e6a38bc0c58ea48a0707c411f86210cdd0fbe72a8e030cbe1e721eac1f1008e18840fc850b23960f5437183570a050f560f8850b239613940e983d50a1607c48e580470c4207e428143d58a22021434142f18a160cb44c641f1863a07c2170c6291bf107c618f81f0859f0a344fd810b00964d9c42f41f183a6166c288854b0d8a052c1678ea104d602740f882e10d0e18420f8c2cf0d8a052c750826b05063b3c2cc85890fa607c40f38ebd07b638b401980410a26074c2a4853f07aa116c22b8df90aa60c4c0a58ea104d602742888e8506c2048c1f78e19123e39841118abd18ca0bc463443ef839e028c4fd804b2a710f5616786c502963a84135809d03a6347470c83131d0a0f54086836115b50b3e362814b0082144c0e985990a92162429f82cf1d2209ac04e828303ce07c43e98ebb0c0a1edc30b86fb0a2a412447d906913f6383c68e83ef08ad145638d93ab0f220bbc63c43ef8a22152429f8d1d123e116c6f88e570aa61fba167c4230b36142c2a585151c4640641f780331122226c8348829059e0b8408f811b271206648fa42e183a614442a4853f08ae11543c08686859f074c28585490a7e2a6c16784571d2a34740878e08859f142c54d86c50082144c2118583131a251417282cf05c2186c0698475122e38246708de706ae0b145a78dea8b07052c0e9850b0a9214fc04e828303ce07c474d85e513f6154c7048d1d08b5145630586c50296010428981d30b321624135809d0506079c0f886170fa6326c28a87b70cfa1bec3fa8d1d1bfe27ec430881f0b061aa423e87271c4e114471447f58a22152429f845b08ae37742a98791021637fc48f8e1d0fdf088ca2d8c788f232af457782ed160d1bee64d859b0a2215242a5853f0d0e116c22b855302360eb49c4819917911b1628991c28c2f074c288828304fa079c0f886171a3a1a1c2858a9b0b3216243e9809d0b36142c2a581990e1a06cc19146878102163230bc09d0b36142c2a4854b0a7e116c22b85530bca2a6c308c11b271245422f2c5e505d60bbc6be45e598e20bc464645538e6e197c72a45138a26124c2a984f51b2226322a9c1d30a221a0c2a98597863a49922a9c09d0a05144e2cb85490b1214fc24d845708aa1e0414145038b3616642cb854b0b120fc44b7819901ca2582204c29519910fde1ba839e83f302741a981f281a702740698037019224cc47381f9067f4cdc1eb80df038907e604e80d312663552069c09d119e032499b80d3079625341a981f90c2e1b1434586870d0a0d1c10b833f25aa200c1fb87f520a6032c2a2855311ca3aac021845708110cfe04e80d30796253446783530a0607e406488e7266e185c362868b0d0a0d1c10b832106aa3db41eb8c49038a09a497588e525a20cfc59a8b39166649645948c4f107d07e6069809d01924cdc0fc803f11d6117471a8f6d01390fde99b809d25aa414c7558b1a83f3034c1e5809d0a064cdc47485e481a70d4c848809d266e1a7c1e8861101920fdc08d820d0d960d5446780d3122600fc2de89d903f1034e04e933b06aa09a4152851301a64d644e540d3842e21b447280d3167118463d3809c87ef02741068813013a1b2c06486fb0c220f6499b87c50242496c076894107ed1bee99b809d07ae0e42308c09d266e032409088eb0086116437d9091090517961a3934089cf09d4273431987ae4ab2134c26904ea0c640b684e684d31364134816d263509a61348ef489b33d040b68ee2863309ac79f41e18e264f3a0e2c09d00360c643e281c51006078426c894d08ee126424b901d0b4b206c76541e18036071439d880306321f1404e880d139a0d541a981e089b3006c0e2880306321f143b487ef0b4a11dc308817f09b1169600d809d07a21a7c18c87c5038a17941aa88030c2e1d5c34b86c50d1216943c8883b22ce3b1ca0992a890770d1c960479180360c643e2809d07a21a7c2f286170d8a1a242d283550eae1a5c954856710761e445e4483b838a0e3e401917e83830d540e0838e8fdf02740648769013a007c30845e5813a006c34f83d10b1e16842f288bd137e125c8cc8eca83c307849c945e58bca027405488e9030d0e3e6d9838f186917961aa81c51006006c18c87c513b513664db81a914e5071600d83190c2e1f1404e869f07a212a4365893f08f2071426c90410bca20ea26cc01b06321f141aa809d0d96124c241933b0e56092a0e2c09d00360c643e286cb0926120c3f78687127e274434f83d1117a136441d90a520824cec39581c489b302743e286cb092e27448cc883a88f3274434488f72a4a1f0c245431987ee0c620f0c21b267607847568225197e016455243f786aa006c04e847907ae0d4c43a89d1281e0afc4e5933b102613641fb82cb013921d61aa8803100a276c04e801b100a) (q (ReplayFast.packedGroup 6 0x7c40843558d1617821a7c27b23f10d1e36181690082032c05483cb04f6032423a81d30d7a07c43359269012613e499f8a01108610642af42cb84d626f20d8c1b119da33941658c74867f1acc09040f3813a03cc4ad433384623e8a18cc62d084a1962035c37f12c9003e00d80c9113e003c055891d240e0c94021889900d6333c9e793cd062d01ae055893512aa2474192889f0192003c279831706920d2c035400f8636006c055801f001e00fc19283d906660c5e18885ef04c50c2606f837a859f40d449a42a781460b3a13fc037014e0d8212cd2ad01f9094e153907083df02940ed41c3852e06441e98bfc838300b412941138a8a479a074c48f00861f52069c1c9007a02943978d8b073a368a037c191184901a636b89c2803f0274069806913760f5c034803706a6034c00f861101be01ba06dc0db000a0372037c0e9013a24cc23b81ef01560d5495483170d2a13ec76c826280d30d4c069801f022601bc30881c308da0db401f832501a602ac04e88390386034c089801f015611b4308836d007e027436b86f112fa2fcc4aa84a10bc20df42f780c90382163c1b58355013a2fcc4d18069100a0b8c8c64069a82e4b8c3ab809d10062014a0b8587079e0fdc4e28571061201a465a827e84971b9409041c386aa07bc04e848d1d960c6406981130156201440185e700de027495481c304b2169423b88cf0e920c943ab824b068e24bc10b88d51dbe1e3a18cc0d30bc20272125c37f0f75044e08983d701a6007c30891c307523642089c0d3003e0d4c074c09d063e106c46491c302260d5423b80e90b4a07bc954825910061a543af902b04950c0e347885285b3177c492425d84ba284c88842c184d63bf215fc0a70ec20394013425f84d63d220e1c09d100a0c5c35281c2838b1ca43938ffc83134014391900a82970dfc04e40d3803e027400d88c906a6034c286900504da3ee2089c445063a0d3a069c01f0036010404e83d706520d1c1aa89250bba18440698015014e085c2bb82c113960624284838e81a7006c020809d06aa18444c080cb060611dc95483171395007e1aa801f01a6052c4a940d3838a007c84880d309260afc04e8801076e12a499b81130905052e0e285cf003e424406984930932027440387c30f8a0d940a5850b281e438c12f88bd007e002c16c8483067e34e453c848513e9052e3e287c3038a4244074814b0632525a0a5c5cf01a6126424b82bf013a052c81a839f00160c921cfc09d11760c921b2c0a50389097e2e78499092e142ca0790df117a150c4f041c5a1224cdc0e2401f81a611dc40188050b4a2014401909101a6124c15f809d031e0f5c99b84830226007c079825e82270ea41cf83f706f600fc01b826902260d921bdc7610aed0c5e401865e862b0174a1243038ba6002a0a5c14b04d6406215fc31300df0c5c037406994a201a453341c18bbe168c4ba85bb0ee501be03781c1212207120e0c35507ae0d4c04e806f01a607641d480c7197e0f3c0e0918d0e760fdc75641c185c60272089c113079905fe2c7889c80df076418a835306aa0d1c1eb806f06060dec0bf80df0086271a0bfc09d12aa0f5c1a3835506a601bc00d80ab057e05fc06588cf00860fec5f781c30fea19d4aa9880303821a9411482231ec105fe1aa8353013a0afc954801b015611dc2dd9491111605fc3fa88030ce90dee1a98355003602ac04e803710fe24cc06f84770b765244954888b0a4e05fc80f89cb0fdd0c0e0748303013a0eac95482bf0ebe0dec12c43ab88e650821bdc09d100a1232181c3ab076901be00d80ab013a0c6c49a8ecb1346010c4aa89c701d201bc44589c502223b2c1e6837b060605b4939406f813a006c055893512aa0c6c0218ecb0192163c248819b0602151c2aa811308ae0f3403789c88feb255411784fa88e709dc23947ef8cea13ea38bc04101be1d821d0c2650e2e49c21c3c3a126720e1a3dbc67d13351e7658d94e08d9b1c0c9af43718d9a0dc2372c6b30e8915b626a856c88831b9467184411a5d1e46026842f005e255c03a82d11aca20821fcc4f307f1197e933817e87f315c41fc83f30cbe52e237dc64f0ad6205a376c0a5173d1b360e38e0a8d8b029431846ab814a36ba354c6cd03b50d161de83448d0f14f43fe46859b7613541ef44cd807a22ba1a2c1630689084e2668513042519de0e381da8c1f19dc307807b1291183e33b807b12fe194c01e860e8cdf19bc13b82791ef11a0e15a87628cdf402c13a8f8a87432d845c183a1174d06be15281db035e071c612462981c2254a30bd0f3279d0ba60ec80110046262a03bc42f00ed0b9e17482e703c118460e981d70035182e24986ca8be308cc5ff436b86360dac0644301860209e413a8f848bcb1f4c3e785f1101d025e70b80968b0700eca42427f84fe160c57b80691765166679b847d1e61162602089448b0709fca89806f079903c60c280f10331154e2ab8b268a9715d4a704515808225ca289c0a518e5140e8028a851fed139605580ca888b01040fc4407935a0f56347868500350f361e68ef3150d0f360528a9c86c3015401342e185c206a44ac42e1928e02944ac41f183e20b84371823d047e1392170c31f062607c4023862103f20f5428591cb08ee074c28881e7079a1c6c4b184f3017e09f4341814b088a19f41b08ea10c0a) (ReplayFast.packedGroup 6 0x17741e541c1823e3c348028225020e1e447fb839f0dc5035e0898f370066041c06b41b582263cdc8028033020e06d4786811f01af3ffc4d7872b01ae076a0dac0670d1e044c79b8a7710a2211c09080ab036a0f4c7f582b504c243041168f76836b02ac0898f3714ee41fc43182250526041c17987911fee123c19941138236044a094c223009a0a5431f41138226403c00f8fff00660184392872b20164014319810302263ffc019900f003e018439590050c261c9480586330c223a6c74f844b1636010c0da80bf0912203c408906d06121fa42be905f0252061a0dac1131ffe00cc807801f00c21c94805880f0fca2044019801f00c21cac802861300864cfc3e98e112829044e7ff81130e564014392900b0c66403c00f861100663a6c407881120da1f947f583d3115e01ec0da80ed01be477c05d8717003506d62e48685199e2d32089d00f0066037600f806081af06d40e386cf0549018601e86a88067073478680611fee07047ff842b022600bc0198289020e0dec79b80d701ba403a06bcf0d00963fdc7ff842b005e1c6c80284590e8a08bc9e98de7050e0aec158870110423fac7dd8c811056028c1d5839701ad0376025871b0e6a4fc4805828709460ea46f388211052209c41588b710d2037427181b505f50dee0e081130066075414482bd0e8a1d1c31c93f11cfe54ac82780eb0036007c7f5877507a61634185835d129507060308ff7039a3c34144810709f20b3480790050e7210bc300900b045e31f49e188f5104e007c5738078822701847fb81cd1e1a00cc02e8f3707ae0b3480783cf2009018e1178229200a1dd47bb406187b6401402181cd1e1a00cc0ea8289045e0184031874b0e8a007c15e93d30c763abc53882b10e02154419a8feb0a620d745f3406380c2073478683db200a08bc021803303aa0a241bd84f90236403c83791bb003e006c2ee89b1096615442984061839a3c341ed9005045e00cc1bd871b020e012402e806300c23cdc08984f9201e41bc39c8f77201600b446786572185044e7869005045e3a7c7ff81131eee006c1db81c0822741bc8e5811310290f6e01982891d363a7c1fd8449087a0f6c5e68e7e87b70b341ebc1cd132e00ca1d4c2291eee232413e8cb71f75073608f81cc83bb0cdc7f541cd8066016414481cd0e8a4fc41438c030c723ffc805837b0e36041c08c8f370946077416384b31fd60f4c0c882f925ce036a0eec78107ad0736019805903aa0a241bd82bd27a63abc79b82bb05621c0c7f5801b0082047c3838fff07a606440e687810e96007c608831306b907360c883d3013a1bda019c28906f61c6c0838fa303ba3c340198ff726a2401408f874502323cdc974932b0dc60f4c00d86831fd500ce7d18033200a077478681cd02323cda0e6c2250c0218b40ee8f0d0e3629dc42b88d30cb210a4091c11f1ffd00ce7d181dd1e1a0dec38d810700663ddc00d821d02323cdc499829327a2072a019cfa303ba3c340e6871b020e1e0408c827d1e6e42cc7dd80a3009e0f6c189831d1fb63d3c0918033103a21a401e82f883bb088c1bd871b020e0ea40ee842307ee3fdc83783fb200a10c47ff801b2376046c2ef8f370bc24ba21fdc37b2b290fde38d810712ae10ac80282cd1ffd0ea6016802b1eee0c747a741dd809a1c6c08380751052234c1d4900503ba2d2c7bb85ff063e40321d4c107201e1cd4427900a85130a2401e83a887b308dc7d143d79266006a199c04301950bf61e98fea859b1d0480742898e36041c166827d1f7608f4786821b047e08c48028fa30c5a01341449074859b0b3411e8f0c859b0b3411f871b020e0bf4802932b06650f3e39c83ce85fb0bf479b43ab851a0eaa166c23f06f61c6c08382cd0666401410d862d12ae23847fb885720de234c211831f0cb217fc80643cb884610bc2028ff68753184410d871b020e3ddc00d80ab0796401430183d7220600b4786808f0bd604641d443d78796401400d80ab06f624cc06582fd1e1a09140218f370db23fdc1e7c77b20150f2e00d8f7704360dec38d81070cce19ac8dd8ff70c1a00d488189331e1a0bf479b900f0e6a1d048058fff053610ac1d5c2fb2732379a17ec21b06f61c6c08383ab05fa219c42483cb1eee072c6cf8ff71e1a08b4802866b2b290f2e1d583cb06f6470a1e5c1e700350eae1bd83ab0036010447543ab84360dec38d81070d66402c44b8fa31b3a24cc786439d912e3e8a1bdc1071d363a7c27b900f1ffe0e747bb80bf06f63c341d5836d00360edc39a83cb0cd600f4457807b1b761b4c21584c71fee307c24a946b0d250f2e1ce8f7706f63c34114836d13620eae1ce837b07550ede0168fff0e3640143a284310c062d2c36c8fa2875702fc27b801b110204821bdc39d017e3ddc27b8fff0e360dec05b88ad0c22006c79b8b430942178444c82ad201619e47d1821d27d10dee1d5839d1eee0db41bd89b1045608748028fa3076b0d2c60143ab817e023c03f8611099222b41d4c86f06f50e7605f896708ee041c1ce8f0d07521b8c7fb877506f640140b3822f15050ea64b3839f86ae0dea1cec967073a023c1bd439d8f024014807801f12ce13dc7ff86e31fee22b4214837b22c247c4369438f9f460df614a8c3b095d0dee4b7836d803e403a1b5c3d10d3e22f21b2c0ab01520f4434f848a86c3))) (q (ReplayFast.packedGroup 6 0x3fdc021876081b3006c7bb82291ffe1c9408a8123200a0e3c04e8fff022a0362091c2290e41036601980d903c103a604e803309fd00d67bb8f3700360a6c01a8f0d045203a47ff84a30e4a044c6a0886710c6212446892df26fd044e7ff87251e6e02ac0898fa327d219e413141139ffe1c9479b84a302161b6c0198113276e0322089cafb1c7e2afa074cf37006a3c347bb8229005a006c019811301d23fdc306812303c63e8a091cf37006a3c34019801b01d23fdc3bd900502163ddc114823902460b34561412380661c6c1b688828227042c114804b05361b6c06b8845108e41fc4328e8f1a820bcc7d1818901b30f4c4658fea81af08b40e5900520b63fda01acf7701ae01647d1821d00923a3c4288847006a00dc00d80ab0066044a06bc03501ae1c6c01b801b01563cdc14d86111eee00cc01380d9200a08ac78a8ff7113e05aa06cc243185d00d600d8f370db600cc7ff810f094603649db836d0069036605580332531035e00d80ab1e6e1b6c01980d71ffe043c251872515f64edc94c40d7806e1b6c06b81230476062406c809d025105ae6d281ca82533cdc019810d026d048e06b821b006e006c0558f371eee00cc7d1804f0245035e01b801b01563cdc7bb803301ae3e8c027821d02473a3c4288847022703640e58f151fed0366019831a81af3cdc7bb86db006638f48028189045623ba037c88f1f4500d601e8ae48067044c79b8033020e00d4805806f01ae086c0b58fa32776214442380d91eee006c0918f0d048a00b44278423025202ac3928fff20b63fdc2ea82610395048e06c80d7006a402c09181ae81b3035c10d81131e6e00d4805816b1f464eec42a882f10a221cc027862f0536041c0b88fbb014641c477780d9031e128c7ff823f038105ae06b8231036205ac78680d7043601bc0898f37006a402c14d80331eee006c01680ab03ba40143bd86031fee34fc21184311ffe123c8dd85df04c2027422941dd836204a406b41b181ae00d411c818882d7035c01a823b046606240d740d780de044c79b803520160a6c01980d7200a062462c822b044a08bc7bb8fa31e1a18ac01d85dd03f1035e03781131e6e00d4805829b0066035c7d1816b1e1a06c410e8f770c2a00ec0ee81f983f2114a0d8c16b1e1a01bc0898f37006a402c14d803318b2048e392812282d7044c79b806f006a402c14d80330446403c00f81b10a1d035e03781131e6e00d4805829b006618e410a908f27f6419c00a85df1e1a3ddc00d82610452143a037c035201618440898f3701ae3ddc00d806f0e4a06247ff900f023e007c786822902d6095c7d182ad1fd60f4c0c88be92b0a47ec2bb425782d6035c7bb8035201601bc3928fff023e3c340168229031200cc083911b109d05ae06b8f77006a01bc0c4900b0e4a3ffc82d8ff7023e3c34016822902263cdc00d8033020e08e47d193bb109e214421185d5108e17840e5406f81ae05ac03781299eee06bc786802d043600d48058033020e08e47d18d9d0cee04a2037c0d702d606bc786801b015600d4805861102263cdc0199005048a51143bd82ad1fee3fac021802710de0d4c03741af803602ac30881130066023c2f5900f10de007c0d7416b81ae3ddc01a900b02263cdc0198257200a08ac0b58fff09463224a1e93b718fe321426881da82d73ddc301822b006a402c0898f370066041c74c8e9d097a047c786804b005a1dec7fb848f190a12044548d3f084610cc213861d201a0a24038816b11861e2c64b42898456208c423951084af095c019900f003e453212bc0d700363ddc0898f37006608741148fa31e1a0ab46018feb2b0a403c00f806e81af044c01a80d71f460b140b8821b044a070c80241dd8e4a50a47ff4171806a05c40c4823f03871dd413e417182263cdc01a900b277641fc4318107053600f417d40d7806a402c0898f370066035c80281890386086c1178f0d023e3ffc80784a3003e05c452b943d007a35d20b8c05902263cdc0198e9b1d3e1b3c0ba817103220774a1b41c3806a035c0c4900502263cdc80581c304ae0a24786877b1fee08c437142898066047c1198fff18fe1b8c2148ff684af00d406b81890386401480581131e6e00cca1e82310dc632247fb84a30ef63ffc08f8f0c838700d480581131e6e041c13e93ad1f75035e0199066806b00cc01a8fa301ae419c80280d7006a3e8c31d81131e6e00cc0e1811f0be218ac7ff900f2b0a0aec395801f1fd601be1e9806e8387035c01a8fa30082044c79b86111e1a08bc0e182bb1fd615dc1e98191201e007c1188be88387035c01980351f46095c7dd8f0d0226048414480410c223cdc38a900f003e1fb47f5857703850a2611781131e6e012c051828d020e127427784eb01b241bc4168ff7104a00bc84342578562430206bc0351f460a6400d403582263cdc06b825705123ddc00d80bf056a267c01680351e1a4d447fb42b587a6403c7f582b506050a2612b80d702263cdc01982891e1a0484111905b04fa3fdc7dd802f2ad620846f38423047e2452144c0d70066090483e425781ae23240e6c01b036b0f542f040d782263cdc149804f200a29dc42a882f020e06d47dd80a301b21274112862d1dde063c00d804120fe218c413885110e600cc1ca8feb01ae047c786900f0fda070405f82f304ae06b433c80790e1e) (q (ReplayFast.packedGroup 6 0x1bbc37582f711e213143a08f9e81471f5c16487e71efa3e9c10e80548137006c159803b00ea168404e8616812f1c0400d82af006600ec04e809706b645bc0d5409780360abc03a85a1055a068401d839280bb00fc02e40758e0200ec04e861100ea00fc8a14075813a0fc4308805d006e476c89387fc80bb02748a1403b803602ac019897d1072488401d91270e0202ac41c94590b9a0b243fe85450aae031ca1b403b8e02006c055883928b2003c01985cd2abe0acc48887fd0a8a161ca0b8266806717340198701003602ac01d82af0566244402e800f107231743fe854500de199c2c3877280df22b4122405d80360acc15786110e02096c037824500ba00dc8f6406f8cce16bc343405d80360abc05587010e8a091407e84e9253100ee019801b0e020a1c10d87d70e36000c01d82ad00aa017479c8fa50cde01bc803810d25d101be10d866b0cce1d048008e4d08ee11f48dd8ff880bb086c38d867b00ba3c9479382770c5e2334000c6eb0002018e357890680bb19ec10d871b009e3d6c13b805d1f3e1d0447886eb11a21b7202ec10f0946273c17b4055a0223cec7d3804f809e3c1a01dc0330c221c0401d87430ff100ee40180330e0200ec3fe85a1033a4f3a01dc8030aa500d6304937b03bd00ce015809d005100ae44c801a80530d5c1f84009852a2332002c01f1011000e807801f007a000c01981e080070024001900b1d2e403c39c803309624a6c2808477084600a47bb801b19aa0adc80a86b3091e087c00240298006402c01486b304f900a674b80330006402c80787392536123c66a8fa3014e22c47f58fbb051612c423b86110052140c786825904fd00a674b8003201637840888f0c8013043479b400594063fda001c02900120014001802b006a1b6c3a282350ee900260158fff0e4a00140048035006608c45614005800a000c01a803300821d82002c0051e1a3e8c0158fff0e4a000c0048f3727d219fc0898fba800b3e8c002823d006900a60158e96800b0a540158fff0e4a000c004803500661b8c7fb8005021e045479b8f0d124a162485b87750bf611dc21183192009001601a80030dc63fdc0158fff0e4a002436d803315861d14496878103e63c34014842b109d000e0158fff001200d413e8fbb0e4a000c79b810f2759000e01a827d00563ffc39280090db6000c78680050e8a08f404e914c800b00d40158241015d000e01a827d1f760a3c33f802b1ffe1c940208009022a03a49bc82f7000600144338863104a41a4150807504aa3e8c21882b9123e40141ae830b25fd00ae1b6802b1e1a00240198111131200240158f0d022200d436d8033047e08c40c48fa31b3a0d5c7e3402b86da00d411e80631f46017402a802b1f760a3c33f80350076002436d8033023a30bc2118447200a06247fb86010632266c23b858880c73a6c74f888e80bb00ac74d8e9f00de3cdc7dd828f0cfe002401a86db006607d431782c51e3608f402e402b806a09f401a823d005501765258ab8805700ac08688ad1e6d00ae00480331311002602e8f37043600d401980971e1a012c085806305c209f418e8fbb06263d3c0e780a320e23f6c0158008812f00d4020805d1e6e086c0e986db0066026c5a7809f1f46089480281c308a2025c7ff815315a1026e01a80331b2205d410d8033006a0104ac6805d0db63a6c74f8fbb013640141128fa300b2316c1639436813705cc7a78175043600cc01a80412b1a0c7c806805d1e6e3a6c74f86150eea266483893d7215a21747fb84232179017601a809b00ba3c32004c00910b9017602080a7043600cc74d8e9f045e088c8028fa30c2a017473f891f0c720c7419e833b02be19cc21f905f199e031204dc21b006a074c01980550076026c053827f01ae401422880350436029c0e9827f01ae40140e180ae81af00cc10d803b2832055402a809b0aea3a6c74f82251f4651f4a1b92ad179a105c07e40af806a00cc01d941903a609fc0aa8055013615d436d8e9b1d3e1854221844b24a204e42ac950b199e009409694bb0ea214a201acf77006a036405782291e1a015410d8e9b1d3e30bc802822100dd02be00d861101b200d40198e9b1d3e048c04e813701ae3e8c18a80af04fe3c34088803d0e2502be18a92ad019a02bc84084912061035e09b8123006a035c786812914d1035e06c8f77095e3bec06b4129824604dc01a861102523fac053801b01b200cc74d8e9f015e124494c412987060f4c0948f0d04fe4ab453441378246006c30880d9006a3ddc36d8287055e0acc7d18feb07a604a4786827f255a04dc428907f108e218c0e582f51fee416c0c4413780660f4c09b81291e1a027436d8e8f000206945f48243200a062442d90c2826f02741798aaf15b6219c1cd881903fd04a60888504824700d400d803302460abc1598fa31fd60f4c4568f0d02223674807801f05cd048e01a87f7003502be05781950415036636d803501b23c340918fff00361c94094874502b60f6401a8fff01b23c3436d81230e4a006c094874502b63ddc802803700660a5409b91ad08460c6c38c413780660d6408b813682b700cc08b8ac282533ffc019824302b63e8c14a8117201e2ae400f82b305fa2aea091cf77003608ac10e900502b63e8a06cc0d9006a006c1ce80d9006a3ddc1148fff022a00b4019884f0856) (ReplayFast.packedGroup 6 0x7c1b7411d803e4f3a087c01f03a6075c00e41058086115a07ec01f07f903ce00f896e81b3500c06340d78722031e06c8f7d04ee000a04ec09d000609b47a240b984f20b0204ec27904bd018e16c85e0803f007c06b809d0c220dcc2f085df0bce17bc0638063238602e406cc2790af1031e06b80d9018e02e206cc0d7013a0dcc2f085df0889035e848801f1aaa0272063c14b01e501d62df855f00c61d9c3e740638abe14bc8a2402381ae007600d86c901b201d407e80c70f8a1f0c0118493092e02f405b801d00c6438c22c809101020ba4013406380ea036400d86c9018e1f143e1801d01fa124c011811d00c6043c4b783570c1d018e03184c911ba0e1200ec1050a22007423c40638826018c25a807b09b61b4a08ec49309060e143238e66822714440c18478821f3ff47e5826f1f0503fe385864f01d302946ac4097807a02946b940238036031c3e187c501fa036408280750d3e03a41b280bd0916008c00e84c9012e19d4a2885eb041218dc0f48e2a812f1f1405e80230f86007426488dd092e1ae48718097292e020419283e1101e03fc924835b23c6061a07fc08111e615a411c83491c1a07a41e08752803b0414093801c812f04142e88139003b00741924023804650bc2f6809729220d5c0a340fd81b2031c00d87c30d9201d42df8493020a1a7c241836b279e21641f88157137200f414240fb88d61072074c49300350366361801a81af007c063cf6d00e902be3d583ff0ece1db42bd814e81474ab40ea891f0aed026e03b93ce812f07641924077814a12d203ac3af0035018e01e8a3e80bb3e1c801404f809610ac1358efe809709ac7e4403584d63f3a018c55f0a66202a015c03d014a1cbc88c83991b4500260008701218200ac3f6873910061c040018035001209b4745832900623eda004c03500561ce439a800900021c6c118804b1f723cb47c88fb7021e4ba2025d0b30082086c001804b009e158c793404f847a3bb2025c04b1ffa3cd4087956b20e5012e001867d0bfa18b44cd899d1e36108c23b8f330fc6166201ac0010012029c4c081e680570024380800103ce43041b940098e020004004809d1006391c1b940098dfe1c04004802b057a249c019c033045e40ba019c03304463e9c39a8fa080673c4439a8f0a8057002437c8701000200ac39a87390fda00cc01a84ff05a6078201ac2250e3a04343158f2680673cd47fe8fe90063043c14b83d3159d00ae00486f90e02000479d80330056402439b9003021e13fa015c22f044a3c443158fa680131c0401580311e760024019c70105260a347d388b51f8100c637f8701057a04044938fa71e2200c41de89851f82044409e8ab880631c047f882912a1900ae37f86f90e02000400187350e721fb401582bd0202249c723950d188a0d7c35880748057262438e8e470c5642cc6298c5518ae133c7998f9f1ffa3edc1728c06800300c420380030fae00cc01a804f00ba200c018802b0e3601dc304804b1e723b5c33d822900024dfc793884511a2018c55c86eb0e3a189c3a08f3480c7018c65682711575018e8b783b0809700cc0188035009e0174401800300ee00ac04b8f0f009608a40858062812f000c0198031006a013c02e802b0036025c756829b0011025e40180770e821c7404b8f0905362b4455c84b913aa107c9f840978156012c03189d51bca294c3c283a080ef3c947718f7902160a6c55c8acf1d5a27540d38de522de2aa2031c59100c62aea02ecf7d009e3c4401a8f3b006200cc01582290a1e0a6c149829720223e9c5388ff0809f00c4019809700ba013c01a80311f4e3d6c793822b1f421cd43a080771f4a2b447cf405d8062013c01a803300ba025c793800905363e9404bd0a11359013e01a803100661f5c38d8003012e00ac02e804f00020a4c004c10d1571000679c867b0c5e002414a8000809f3c940278f78812f01240de8735009206f43a08031006a01dc10e8f251ef22b447b94077806200ac01b8035295a253a024c225043a3dd201dc92713a900d601680310066006c05380a313aa54ac756402d8062101c018801b000600cc0158049014e028c01d871b04ca19e401687452702297401a402d814e006c01882650cf2000c019802b0092028c01d802d02ce1c6c03b8035806a11dc5a340778cf2177c3eb871b0006127452e84e9270246ec0ef884511a201dc31786e880ef3c3c8038ff9009a01da024c02d02ce029c018802b003600cc001809b0146025c02440a3924e42dc52e82648093026c7d2867b1eb63e9c3eb871b1dda274c3d088451096234441381110b222b0403c804909a203fc7cf849d0e8223c4374409b8dfe0af449392c31f4e3d6c77680490e72164403ac1151f3d00b6018802b003600cc00185f700ea017401680979c0a03ec34891ae805b1c6c7ad8eed0c1200b203ac0330bee00c401580030076017403a8f0f052a27a203ac6090e3600b60168111079a440c031c1c715810176018840680771f5c38d8f7d1dc601340048f790fda3dbc148850e801319ec004403180661f5c38d8003050e1c04308803b00ea017404b80a3013617dc4ea80af00623de4771867b081100c638d80c71e1e3b6c33d862f0062018c37540c7813a01344e9884520fe37640fe40af93aa1c6c7d38fa51eb63bb433d89d30f42211442388d110ca))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac0fc86550f12137426384d10e26025ca1a813c800307e400f803900120d6c00f81df003a0c8c0b885b90f3e03a42b580390e5e00240d8865522ee246c85d87bf0d2e175c6bd87790f7a1d5c07b8157227e15cc870858f0b7641bc00095ad25b20d4401d8bf880130074061801f00120efc1c1803906ae057c008816102ba065c1f8807f013e01543f69079176d015603f8edd00aa05e61498fa4813f1b4479c407f8db63b7402a829b052a3c9a02ac1d704ba1632008c1f906ae00241df838301ee03a400881f5046208dc11c80550bea01be5fb873f053d015600f803901ee00740ef8407003600043a28247023606640bc802d007a05c4376879f1d820e02008c1df00120efc0af821b01ee1c6c3eb8099002201bc0018407000201fc0728245182e015204cc1d303ce07ac0f68313063e08fc124817b01321f6c7de82951f2102663a28d3b216606843b0406f81d207e42b5835700120efc1c1803901ee00740ef85cd00221844203801b0002091c0558899017e16342888183041617042a0908105fe0d9c44288d5005a1de43ca86431ca60912016c01f06e21cba008c009077e057c07b80e9005a079436380990022075c202806f034e4bda04cc0f700120efc1ab815f005a1adc363818d048a01bc1328ca5013101be6cf90b2805b03643ed873b00de42ca004c21b007203dc00e85cd013e002438092ad03363d9c2cd85a10ffa1dfc3c1831103b20b244c182c301ea264c0f581cf02fe00b20ecc701033616843fe87830efe15142c78f67255a08c410281cf0c8a4b4c01f83252802505c0a94009803e00e407b85cd00563fc474480091fda568c3fe854502be0a6c14a8f2f0c3e3e6a0afc03d0339027e00f803901ee077c2aa8557013e00ac7f880090ffa07f43d981d903a6075c3088fd702be1cec7e1400981d21bcc39c87310e6a00247f389ad1fd2259c214906f1fc907f63fe87b30b5e3fa40af81ed04621904299415f81d226b439f8fe7085217d47f2409f82ba05842ab855501ee007407487011ece489c3fe87b30f6216bc103853303da027c00681cf04ce098c0a982370bea057c0ad41cf8be61634000409f8e0205740b08993004e02ac8cb4039869206c400e80c3077a058c108803913aa0d2c04f8119033d00e61088039270218e4a62801b040226b201cc01f042206c40fe81df003a030c3c283bd02c63ab402c8039066a42041dd81cf1cdd08465a8821084274e049a186390c2a14a2108c313068907f607481f90caa0d240d841f9803e07e20a2c6ff2b0d03de01e801f03fa1cbc0748145033a479404b840d025a00740b881ef0e161de488389211246228c86e865b26c6019c19180f683fb05140ce801d003e0eea0a2c14503de0074104801f03de204407f818903c7090c80441bd9e4a0aac7ad4145803a030e0b8837903bd007600f803d0e16030c397877903c603a40f787b9003e078c01e81ef028a00740ce82dd0e25007601e8145033a030c0f1801d012e03a40f786e1037a24648aa91d9027a0b4405f41bd803e03a40f7870b24461cba00ec01f007a1c2c061872f0ef203a40f181ef220e007c01e81e303de051400e813d0ada03b40de819d018600ac0fe870b0e5e1de407489191236248c43b88ab21ba0844376814d07020cbc0fa82ff0426129420584b50b6e0b440f3821f158a12eca79826508c220f210fc7e90e0a1c2420385e30cd1007600f8e67017e04ac3b1801c8427007c076819d01d215ac327813d0ada129421a865b096a328c1f2806705a21dbc5f78f97016a27042a0421186ae06f601e8145033a078c10481ee828b007c01e870b01861cbc3bc80e90ad6078c0f7864f23ca025c2068145036245dc46089210dda228cad681bd0e25051600f803d0e16030c397877901d2078c0f787b9003e078c8f28145007a1c4c07480970e1607bc5a283570dd9051600f80e9007a479404b840d03c604b41df870b01861cbc3bc81ef0f5656b407586ed255a4ad40a68bcb0df6169c36d83e517821ff44c185bd0a8a155c1028521028a1912061c01f007a078c0f780c304220d242894211803e561417787128187007c0f1803d03de067416e80c30e25082616b81b081870ef406180df05a202ea0fec7ab2216007c0fc803d03c607f43d581df01d207bc3278209021e188c8a283af033a22641248fd28413007c200901b03ff029465141fd8f56485c65941e3803e078c0fcc03d0e1505463ff815083c7029400f80e90ad653640ef90c50ffe12d470584150bd21de4200803d1af6328c7fd8375245605a43d187570ece2684a73865d123614743c94097803e025a0f0c01f0dd9077e00f80a51b45077616a81b080131cc400441cf8ce200341d040e9807a03a20e5c3570361071e231883c81d3007c0e380e91e09071e00f82108383007c85191af1022193400441bd8ca6137c21c41b1807a007c10941afab5a05220d5c0eb0241069e39d873d0295068608d8edc833b007c0528ce28313007c07b4173803e144c03687411e1619543854171803e2592074c01f01d105ae024822b1eb5057e39f860a82b7120c99d843109ce0a7a0a9c5e10035053e00f86a682973fec788842b2005051e00f83f0800f1304003413d803e029420a4137803e4cbc26a84db1b3104b600f83848053007c0144129a696049e00f835a8247) (ReplayFast.packedGroup 6 0x10ac2148ef51f721e0439d801a81bf018404c80df02a34314091800681bf015404c80f300c216ac03d8195000e13dc0a880df11b603a40b8c8d523a2072a04cc099000105462b39361097a01ec2d5806101e6037c074936503ca1bfc418920b04e2088405f87f70306057c12483751f65037e03d81950ef2081423b8575012220cc05f8233051e003c22c845721ae498204cc1df00c200f406f80a5030a024c33583bf033a0a1403b8383035e0754004815110f20e040fa8159048a03f404c415180ee06bc93483e502fa067488a865d14fa2f040a8894306ee05c20c2c077035e049a06fc061014a096406f81af0176049c05e875c82cb048c004412b8f0a0ef41168165025624242d0818521460e8401183608487090c093409b8caa143200fc01f013501ae00f806a8057007c0154061803e0182155c01f071503fe00f80fe81a7007c06942a1803e0d3a14ec01f0ad90a6600f84408523007c362428f803e127a146c01f0e210a2e00f85e48513007c3894285803e1cba13dc01f12f109c600f853a84df007c6d14267803e0f7a131c01f1b7504ae00f812a84c3007c26b425f803e10ea12ec01f0539096e00f832284b3007c25a4257803e1052044c01f0111095600f91188497007c7054241803e37ca11fc01f0ed5072600f81c88477007c6544239803e322a11bc01f0c6108ce00f8976845f007c657422d803e478a111c01f20d9088600f8770843f007c9e5407b803e01ea109c01f04f5084600f8eb28417007c51a4207803e28c2102c01f134d080600f8a3283ff007c6b441fd803e359a0fcc01f15c507ae00f8d7683cb007c60f41d9803e35ca0ebc01f1af5075600f8b9e839f007c40741ab803e0f1a0cdc01f0785065e00f8c22832b007c604418d803e30820c1c01f182105fe00f8c2a82f7007c5894161803e0f220afc01f0781057600f83c48277007c6c540b1803e342a041c2c5046a084a032c1d503a601164728245036100c63bb875f0b621e6c8ba91a4801f125c01885950b36163c2478039003604ec022800f01621d14079869302a6179c9eb81aa801f00e4018800f091e04ec02280650b1e168402185d9003605740418f7f003e0d2c0e4415d952a22e2058c01b01521282041c01f003616842cf85950b36163c05883c50e8a054c2f383392129011600f8031027600e4054848f0086019400785a10b1e01144b78969032a037a022c01f0036010c2ec808f0496048433586b32a5225b433185730d360114041413b806202a44c740398062010c01c8967003e38ac3714125803e202a01cc0a9240d003e86280310b2a166c2c7806500721b8c24b801b091e02a436a85e70de61d149eb938107e6505c0078693003e06c42d090c528ee0a744ea835b1cfe2a54a3f4065892e184201cc0390d6a1bcc9f3800102b500e601c86bf02bd00e601886d50072125c1b9403980621b54862848f092e019439a87010fda0ca41a4801f005600e2032c01f00621b5424b801b0152123c021853d0b42163c3a293e70ffa090411a866120d614a43b491e112560c3c89f8125004e150c2a38065032a0e9481b41318ede1f32018c497026204ec05b80310dc60572018c4970062177c0afc62102a500c609d8497016e04c4018815d9072006a018c01f092e04ec30880b70262123c4b3815d0e961d1401887e50dfa20e41e3838b06510576308883902bd04ee09d8d9102761b8c31081d30262125c0ae815f803e1984018837282bb007c09d86e30c42074c0988497091e1d2c3a280310fca1bf41a4835707860ca422081bb070d04ee24b8043063504c624b813112fa142c0f8906a8263007c244849504f6168a082c01f03fd03569e38dac80ef007c03b4007803e36ec2d693cf12de027c06a834b1812056c0d88105000e13e4321800902621e2400f815c8263007c4b793cf012215d41a58c09292a36ec2d689a7028649948ac801d0f12009c26093bd183d041600f80d502b606c4082896f0aea4f3c0489495134e027c03080510d0a058402a837f026230840a192650b1904c600f896f279e057c6dd40d5803e25bc0e5801f12de04c488480d500a904c600f80e90012195404f8dbb09a24f3c4b7870d11fa04ec60f813122f201840c584f11ffa56547f94161803e36ec4b791090e1a4f3c04f83570362057e004801f069630242ae87c111b62354a50917700c2190c0034105803e04146dd85ad02be0022098c01f0e1a1f0446d88a111b222ac2d689a9134a03a447e91790b520d5c23f848103621194233869d0ca626d4208840f02621d6c004415f803e25bc9e78dbb013e44241a58c0902be01843428a2e82bf007c1a58c09000e190c3c4815d918e130405d8b65183d001e00f84f90aea02441a5821b117e0b6c916831d060e001c60f4105803e269c6dd93cf12de027c2db805506c200242b3815b036203542ba809109f252541a58c09020a307c26087fb0f1202ec321879c820b007c27c844d082e04141c440d5803e00246dd896f013e03a406a88db11aa47444d9415b803e38aa07bc01f2751030e00f80a51b15027e00f85f91acd022e00f87ca80ff02440744055803e0c1201dc15b08b203a201cc01f0e961d1440587ed0e021dc4194401d8ae2022c8cd4011937203a2004c01f0999000601e801f001206c401c80f7003a03a40b8872f0002)) (q (ReplayFast.packedGroup 6 0x1ec386405f803e06c410b805b01ba020400980631c8e184402b8003017e02d402f80e90fc6096408d80a280bf13e42a5401380c6016c06e801f0362020472382170c22015c3a087751636048405f80830026009c071805f001201ec11080850aea53b49b7408584ce03a43f18e3b0e1a15cc2924083a1a204e48e58009069601ec18f895d000e057c7a5870c8103020c00d40638362007c06e805b0102006c03180839d5a1d04129406380c6007c02d80bf0362184402b80dd0232047c0488b4901d2002403d86550106099c7fe86cd097e0882041c09101d218445a4807b04ce1cd432183b505920d2c0ae87ff047e098c00385ab09a21e247354081803e018c05f81b1042e016c308805701ba09f404087410e6a2d24336800900f6021408c8091010502161339373292a434411081e908061c3471d80e88103018c13e801f017e06c410b805b0c22015c06e80030102021408d84f901d2028e004807b0caa3ee479a82a71e150216336825921a2472a040c0dd003e016c36681b10c22015c08f8091169203a4004807b0caa088413184c71ff9018e00f805b00ae037400180810dc6021408f809101d209b40318184810b007c0d88217010207cc2ee86e30eea015c06e825902361ce427b834b119e470c72c4081803e06c410b80dd00b6006c05580cb09ee020412980dd00b606c400f8217003602ac06584f701021cd40078ccf00ae18444be8bf30b96046404282c90ab605540ba83e324a20d0421040858c72545c21040818036012415487448067255427d842f1ee1007e02b811d02ae173c00f8037036207fc06e805b0c22016494c803304fe347485b92ad0aea13cc04080850e6a4944221844b224a199449387eb0c9204943a791c0810b045c7fe4081a16e13cc308827f0c861d1415e895d02d500ce0ab81b103fe08cc04280e900661d040868655001100ce08b81a6803f06c40ff805701ba007c01f803302ae0472019c9b901d201b4004865501023c2a00fc1ff00ae037408e801f02ae01640629207032200cc040c741045500ce06e81b100b63ab404080330e8a240c07482eb02e50206a3e80a280b30054053823280af051c06e805b0362184410b8057016a0164040811b09f203cc000831f0bb6090c0cc408180b206c410b805700b61844040812101e603944ae858c810306c410b8057016a016c30880810bb603ca040c0590bee06c410b805b0c22020407985f70332000418f8243998e049202cc0dd00b21d0412140598362085c02b80b500b61844756804901e617dc02c85db0465090e02d801b0362085c02b80b50c22094c1328585048509960d8805b0c22085c02b801b04a617dc05a8081270203cc1329585048502060408281846603ca129c9d52a56048210bc0dd00b600dc0208ead13aa006c3a0952b2721015e02d821704a6233c30881b101ba032c47580ab003626343ba81f30426177407982330a8e15542ab816320c2015c08f84f90e7203a4162826105be0a4202bcb1b08aa015a129c6e3008608a6272801a842f037402d8147017e02dc05e84f701e6003c66789670362184400d85db033222b444389d4821b043479a4191995a07fa06ec0dd03fe06440d882ef03fd06460db82a5034a1b3a06ec1b100b6000c03080dd001201ec32881911e163ab40e2811b05c63cd413e82a71f71064608f81c481bb064406e80610362016c004867500f6073c0c487ab042e1f4c84b863905da001c05f84f50a2a275210bc07b0b7e07ae01e800683d315d4079419181ba19d404880f281bb50bc33a80dd006e04640488081032208ca06ed42f01ba01043ba8c6b20ce02d431b895d03d103760d8805b01ba151c0e7818913aa18e45a89097293a331c0cc40dd81ba055c0c8c163024d03760d8819112be016c00d89d52a5603740cf83430fd618d20c8ce39045237aa06ec5cf2a3e058cac2863c80b707ac06e81470322016c05f81b105c60182024c04902d63e8202dc475032200dc0d981b1023e037410b80f300b621bc03b8f730b1a087402c8f9e80b703cc03b886f016a047c01b858d0bb6020402d819927ca04b20d9c45d0196274436583d10d3e1f0c81a40dd832203740d9811f0122094c0d880e90ca619d40048ffd00f60bb426d819684a7024411cc001039d06ce0d881910365085e0c884750362085c4568d9f075e0d820d9c1ff04720bbc0d986ce842f085c756422b822e044478441eb88ea07ac0d882179a4a27520f5c4751d5a06c20d3c10d1e6506460d8873f0e761cc423a8ead032208ac7fe8117034e07fa0c8c73b08ea3ab4024873f0e623dcc7bc8f751eb6045c02c81ff02323c9414d819105be0a041298f6283231cc423a8f790e7e3dcc79284a30e763dd40c890911ec5064679281ff0e36411c485882f01b601ec0c88f6f066e085c72e81ea834f11d40d880490e36046408f81070456401c7fe8f351f42128c02c81a7051e424499d428f85360be414088631bb63ee20d3c29b05be0f4c1408fe91f720cdc838867f042e2184312952080df069c03742899e1e3fe4217900684c33bb47ce842f1f41096622c829f01d108ce43786c0839307240ae8f7e845b02240f3812f197601120ffc11d007a0a220fcc26103fa07e427081fe844300f40f2415180c20154a6c815081bf037c05281df869603ca0c2cfb51f6e) (q (ReplayFast.packedGroup 6 0xf435581d6805300f40144055807a0152071c1510011038615581ab0595036607b8240818f15d407440b5807a015a040c01b0a5a1f144e8828a80eb06cc7b64069807a0652031c03d004100b643780f2801f006c0558611001e255401b893310fe22b449a802d00c6333c0e6874512f603cc048808f2702054a016c00f12aa006c43f8061005a06d4070402d801e255400d887f060222b449980750036003c4aa887f1266333c00d800f12aa24cc4be8069005a16fc3d44075889604b407d8102801f019c00b800f04b901b609280d880d30d8406340298352001a007c067002e006c0558611113212840148069001e03240658043016a01b418087450e8e10ac3ff80e9039219ac5a4812680db019c00b801b0156003c0658043016a032401484f901d210bc27d8741018d003e033801b0052054c2f385df0dae005c4be86110426003c03a8975199e02d450e874101d210bc27d406980ce006c01486d702a625f43088213069206c4034800f12ea333c50e84f701d201b40ff40698696032400d88992b0a03ca014c029005b073c063402982a617bc2f385df0036226405588390c221a0401480810e9223a418b83248053031c0a985df0bde179c00d88990c221a0400480ab094220e44be82130f8e01a407186431db217540728029002e03f409084bd0d32061c2d681af0f1200b2072c2af05660d5c0798983028d038e0a985df0bde179c00d88990c221a0405584a1008a1d5415687fd0aae006c055819f01e653c48ed40b584f202d206ec54903e2487a05ac2751f01020e21884291e2e09cc77c405781be0022019c37f047d00be2aa85470dc61e0422a4017802e00cc02184970c320cb406488e7019602a4056803f005e2c6a01fc6cb041a157c150402f802e00cc2fa849709f200ba019c01700ae00cc028803f03a6010430d82130106056c009408393a2044c15f81210926182c46780cb0f8645cc119403f802e00cc028801301061f1405a8259092623a43ec81b3007e0d249a040c5866e067a05ac0172122005c019805101061f0c4e880570d3e0f44011820d118a09a4a28800900f600f40109085000d028e12f82570986021601e81d8810700cc0c4406f80822c6c065403380ae005c03780e909f22104019926904b2312406b405783fe08ac3b28016805f1cfc0174017802e07fc65680570082005c3b04057802e07fc0888954804307840bd401f8abe020200bc003002e007c03081c500420cfc02b405b80060c0413691c31f6d007e00b801f001e016c0a580d7006603a202dc017003e003c12c801324d2016a00fc017003e020c3a387450cd6004a041c0830036005c19f4083803e005c019875d0dc500ce12c92690ee9005e00b84f709f2007e00f8033009b035c8e18372803f010c8378228802f005c030808500a2004c10d8231003d005e00b800300c21a8c0268083002e13d4028823901e5020e06580ab00af232400d404d8006010405e803f0a4609dc26c40178236000c308804d09ea15d446788e900c20024351807b04ce005c01f864a809b000c02880130436020c00f806100ae1b6402640839192020c00d408580061c9c27d40838baa178202dc0330006016c784872900c1016e00180e904ee0212019c71b0026000c01984f704b21cd413b805b11923b8a02dc00304ee03a4041821b020e3fe47b882351f3a00f46ce403381d2000c019874104ee09b40c2805b010b020c4648f70810710ac464830080b709dc8e18ee2806703a4001827700b600ca040c5bf0fa501e62df88390fa5017e27980e8805f07fc78880d70216162479d401f803e046c0098245005e018418e835703da0c7c02f849109260d840e780718f561f4a02fc2130082470c06580a9009a000c4e88479281e0bc480c8bc0809b09b43938fb8805f041c13e8283017e000c03087271e163e847dc8f35009a19f49c582a72ad606b4410807900e2108c017906f1fe9015e38f8727200d007e38d80570e72007c083811b09ee13e400980e9048a41bc130828911e2017c1be8e491dad017e27c84f70026091483780e90e7e016e8e1800304da017c77a401f80b6091400f405b83fe020402d81111b223bd2040c05703fe1cfc00187390e3652cc04084230222020a02fcfb9085e3ed202dc057091e13cc07482610e720a2414a88f108ee1cfc001871b048e09b44ce805b00be181c7fa40839dda3c2c77a85fd04da1eda040c0e920de13f41308289093a19ec4788d4f1dea0a54a7c888d04da543a02fc67b0bfa013447088cd10a21f5c47190830249015e02b825900be018e00780be80bf0484009824504b2010c05380cb03cd015e12c81ff0e3a015c98082590e3a029c4d580030e3611dc007827d00b604547cf8ffd07de3eda02dceed1e160fbc77a4057848a004a024c31f07d50086394871f2001004e00f805701ba016c30881b1042e018c0098119023e01f400b82710042017c39a93d30092391c859405f8e8a3ce49f8817880431b6c3a28edd27e2070c0de821d05363c9a00bc1570465004e031801f0362085c02d861100ae03740408e470026008400b815521a2017c05f91cb04b2046c39c81a1046609c202fc6e311d213dc12c4021803e06c410b805b01ba0204009831f00c6391c308805700be1b8ca54831d0696438412c9159086e0084004811b0656) (ReplayFast.packedGroup 6 0x5bc033826f11be224c2e18054800700fc023800100061b6c370809729920072001c003003b0b740ff40038006246c32e803f008e0004052803d00ee0a1c0258757009e075452f802b03ae03b420b93bd09de278c2858571003a50f43f986648097000c01f8047006a1c6c143804b0057028c001891922aa00fc09e80a5010a3b9c29c929510ee00d40048779050e0a4c01583308097246443b80010012029401e80ed231e50f42cf801b13c60e0c11183810096024c1484003807e011c000803500121de4052871b0006013405180ed231e50f42cf801b207211a412887570c8606c4049804b216a088c8c5404b841e096c0c4401b807a00ba001c03f0012029401e8035009619440d8801b00a2000c3e6875720720d5c0f040038e360eb412d800280a3002402586510362190c01f80470002029401e8077006a1c6c14382dd05a207fc0498051009e075481c875702b2096c039820f0c7643a470f404f800201dc0a4401b8012012c32881b10c8600fc023800100ee00d438d828700360b740ff814900020d8400686a1007a01dc35d853d0f921f1400480a503aa40e402781d70a1615c487280a11329013e000809306c2003435d87c90f5604f42db80a50266079c0ac81f508be0534004856f00021de42e7802b066221e443e88ab0cba20dc28c83e5143e116c277853f010a02cc0e3401b808e1c6c1b087ab001a002402586510362190c01e803f027a000401a8779014a01dc14381e71c22075c393800305ba006c0ff8093035e05640ea81f5029a40e43ab87d3198e162c97a90e90706088c0668085066209bc7668fe308c621e40be83630f2d012e01f8009014a00f401a871b050e11a40f083570475011e01a80090ef200fc052871b007a030c0e789370dbe24ec49e88d5121e011c02580e900ba03fc2b5872d0f1a1a5c1d687570f99012e01e803f006a030c49b893b10f6235400481fb03620e9c1ab871b039e0024052803d03aa0e0423481f50c861c6c0a3809300a201640ac4047806a00fc01e80c3126e24ec46a800903f606c4052804706ae075481c875721c609ec8908055028e012600680be808f00d401f803d018624dc49d88d500121de488380e8807f059401f404386fe005a020c7570ebe015400685bf075e01c201fc0f303d6082408e808f007702fc01cc00d0066005a01ac03d04960a140d48068805b472c0238621267e012200ac7450c51003600a80ab005a003449a4015805a005401b800d003600d40649207007211bc50e8732806b00544c6803b005a003401a821f007e1eac167403f839e00ee00a87cd006a1f443d7831f02a50056016800d137600b401d8014805b005c02c800d02390056064800d801a00b400d831d002900be5fc81e0802b00340168015023e02740c58016802b0034016801b0082005406580a911d6233c47486111636016c01f8061001201ec01780e900861a3414684d104c5010e00d8041019608f44ee402f8eba1d640178280807f01749de80a2805b003400a91c3001d005600680b7001e00fc01684f700c213d4074800d001e005400b80090c9e2324286402d802a003400780bd0c22048428a802d057e056a016c00d001e14541ab802c807f0c7c03c402d801a003c4ae80f2802b003400780b70c22047c45685150bd6023c016400d802a02dc2438015001a00ee2168022802b003401b80cb08ba10b401a83d10d3e40d43e18f6c801b00541aa800c802b043c473400d807e17d400680150d86032c02080d70e761cfc01d4015807e03a4030801500460024327831d002e2324135818b1e8d0056030800d007e005c065820d008203a400494510c9e3da2006c00d016e005403a80b7002a2c6c05480a7015a00d423a861b042652bc48b80dd0d11005658d80a7016e003400a803f0bea03a400b80350e7e00247b6804b00f6010c027870d07ce0a32027c0b7007a0412021d1b5203a151c140403f809e125c19680430c32239c06580ad01522c6c27c803e809f0d5402780630f5e1eb43e18f6d03a615a423a4063809e232401a83d10d3e3db401188c50e7609a4032818f210a018a032c15b0f4d013e01a801700ca1164959811b092613e4467820d00de2504040804f008a085410c80c502b502062d087ab0abe066430d80e080df116424984f9041a4acc032909100de1f0c2af861b1ed901be24984f9041a1f6401a806f009f07c4027406f89f2046c032803507a21a7c7b688ed118a26e4079819f077e020202cc0a501f9013e020821311d9013601e81f8806b013c2df8035017216f48e5806f010600dc07d81d3097a032c02680e901260244017805901e501362df804f009a02e48e180350b7a472c0378083001208f40d8809b0025020e25e801708b203a48e180830a1901be07d85bf017200d43c084bd00dd03ee2df80c8809f02e430d87c90b7a16fc8e580350b1601048e1847511d603ec1a380e9047a013c00b40fb897a018442684b7014502e600787c907210176074813709a6095a01ac5bf007a03ec05c805b007a03ec05c85bf0f92400c02e8034817316fc06485bd0b1e047c08d8bf90332244c0f080b90f924244196801700963db408288c9256502e600b85bf001e470c05c816d013901768e1805c80b7016c18091c304f23f3207dc5bf019200f4004807b000d03de052802881cb)))) (q (q (ReplayFast.packedGroup 6 0x4164a5b874d049a400c75188a70c0a093c23d83dd1201003e3cd814505324642000c287007a127400081ff01a2003c00e802500560e0c01681010032029406186e704de1e94ac08537127224ec49e813d222a42ec46a88b32a9a12b436380e90062015412d8009028e47cc1a681d6806300f42df87d307f200243ab81d70ac24802016c02b0706009400e800f0e3600040ff80d1007a00b4052807701861b9c13787a52b0214dc49c893b127a04f488a865d11aa22ccaa684ad0d8e03a401980311e723cf412d83790b7e1f4c1fc86ad00121d5c0eb88ff0eee15843c685b3112a146c28b85fd026a0fb2019c8f904b63cea018c00f007a00b40158383003a030c00081ff014a000c13787a50a6e04f406886e72b0224f445984ad01d213cc49c91152a9a1b1c32e8163050e1cd4203858309e61b1c01e8077014a0664119859f199e21c41f281d70b2e29f40ea402b80020474015931d000500ae00e803d050e000424e810101861b9c0528003001e07fc06895330b3e09bc14c87a52b0214dc49c893d027a445432e88b32a9a12b436380e909e621c40198cce804b16842ce8799003a003c00081ff01a212740018287007a00ac1c180310202029406186e71b5a14dc1378939127a04f488a865d1166553425686c701d213cc43880250067075c1f28a7d06960752018c003274600b6000811c80570004001953302390076000811d001e000ca6c80a50002096caa181c0801f003c0ed80010039003e000802a80170d84aa240018002029401a40018016018401e800100aa0034137800f0276261c05f81fc801f00f4002800100aa000c10083bd001a1f7a002c009007a003a000c26f0f6a002401e820100160184370849d00060a1c1bc8ac9000a07f4000800f8246065a000c12b0001001638a80052021002e01e800b005a022c1378003007a08040048001001e015401881d7266a06bc0ea40318006003c02a8379077a00040b187850b9a0a1c2858571102a1e1c01880430746092404993fb08863ee47c88225036100c600183bd0fbd00b6005871b0169003e38d803d0f6a038a005c02d001616b400780e926ca235c8639155098e1b9c25584a70b020a5c06a400b807a022c01e813b006207f40248055017e1e6c00589290b2609ba018c03d0276003c074857f04dd003e0018031001e0154004802d0246098c0b1803d09f201240fe85b7001a05a43088287017609bc14c817d0f4a222406791d7046500c60078055001a029405f8028801f00f4007879b006a00249f089392176002c3da803101ca00cc01e80bf03fa118c12d879b0b721ed42e28009024a4f847518939114e05f4137403583be000a019c79b0dce00f405281a90a560814019883301e500c6018802c806704f413340318dce1ed400481250ac21d7c3bb93e1006224ec34b88d5239251d2016c03d001f030c06c4003800600f4016800f006900ae052811c801f002406f8165007e1de401685ad014a00ac007925f048220fc8ce826701d2024401d402d82ca00fc015800f050e00f41008263005a04ec1d380391276235401981b105aa07fc00491d1029203a2016c00f06ae05941318003013207fc01e800f005a00fc025802b01a212741438237008e1ffcacf8b471e55011e0b28263000602640ff8287007a08dc007802d007e012c015849d01a200042ba80090b9e015402381d70a16508c12d8b471e4d011e3bc8046809700f40048779000243148f9805503ae011e486826e80731b9cad4402d80060182015c00300c200b40748039005605940078d03036215d4143803d007e07dc023816124be3adc092800d023a02fc0034047801e340c0d8807703260b540ff4039801e00b40748575000600e427684171f5e45040b281eb0132542a01fc03d050a01a201cc003010a025c020402d805a108c01c803d007e022a022c08f03fd00fe016803f084600e40018041807a015c08e403f884600e401e80d8807300f400080c2805b00ac00780030fae254c0168077032600d60ff81dd00670d5c007402d82ca098c2b2802d0052003405f811c805b01a41d3877d04c600f43eb828702c2000c4a9800f00aa113c003811d097a11ac05f936d007200cc151808f1f3607dc0d8402b810a025c0d48220801f003c0798003007a030c04c8146801f03cc0158077012e053c0ff800f00aa000c3eb8953001a13c407682870176066c0c0400f81e600f40a781ff0fae0a141d3877d03c205343cd91cd06d224e449d81b12176235441a887b0016002428f856f207211a419781f50eae190c17f822c801716e43da806b24da1efc09e86970016003a015c0f3007a078407980a504961b9c00187d712a603cc3be83a70fc224ec49e88d510f622ccad281b1005601540068009036e11a41c081ff0c8607d405f813d23b203a49348093005a0112015c0f30fae1ed41d386e70efa1f8449e88b3050e00ac07491d91b8a04f40ff800b00da02fa015c0f300061f5c4a9802b0f360e9c373877d0fc224ec43d95a5036224e485d8287006a04f41c6926d128607fa01ad2f3028d00ae373800907d22f02001c0350e360a1c01f8077014a002402380010006007402081490055010601e87570082438c0eb402b814a00f40ea814d001215bc00084f500ee40e448d89230cba20dc52f81d70ae242941f990e3025e) (q (ReplayFast.packedGroup 5 0xcc0ec813f03fa04240084021803200f40104017803200f400b80218422008200bc03d002e075c2b98201000244240a1834b00aa0024091826302ae03c40bb825b006a00ac06180d303721d5c01b9123277d00ae0ab83bf028247b200bc03d014a005c2b981a90319005e05281a90e1a442400180a5005216ec0df805506f2012c00b80450766004c06b4001800200f40ce802a803306ec01d825b00b6002401d81b700a2014c03081890032193c0f1405380b600f402c81b700a23a8c0d18263007e3cec10d80090ade00ec02a82070416000438d8c4705f6030c433886310d61e6c40c882b01b601748c88ff1037224ec1dc81d110f60a148db805307010176000821b007a1c6c17d8867103200fc79d805d064e080c6ef8fa680bb00fc62380d280a301640d182630076014202dc1b70346098c02c8167007e04a2028c361024a1c04028403b801200f40d1826300b2059c0a7803f26960a14001803b018642bc49d887b106a1df4069814d001a15bc2a7838100b60cbc32181f505fe0224097816f00ce089c0ac81b0807700f40d1826300b2059c0a7800d040200ec8f6405b807a1d5c3b795af03ad0166000825480a300fc02883bf2301000e1378059014a000a02cc1a904dd00e60ab8050806b00e401a8157007e08ca02bc0c7009a05da028c3bf007e067a027c12103fd006600c81fe809b01fc0ff404b817e07fa024c4f703fd011e07781fe807f03ac0ff403b817607fa01cc07d03fd00d604381fe80670034057401f8036007a018c00d018100b60068904805700041384025801a025200ec00d04b9006e00683ae8033024c074400f87ea03a2005c08d01d1000e7348182800300d405280030002021403b800b001e05143c283bd045e1c24382800d061a178c2968cc71211003e0018019007a030c005800d00ee0004052808500060a1c137830d003600740f786df234e24e449e890f001d00760768e5d21b614d423885288037000c00580a500020214076830d001a01dc143801b12a6397437a85350a51006e052828700060004042829904de00f406186db2b0224f448789390016003e00480ed0e36197401e80c3014a09bc3d2817d001a02fc0fe85c700ee058c0e7800f0d2e16d400d93f721d226440eb401b81d20a74396400f814a00f476887cd0262006c3ab8a5f03ad002e01e80a50006015400781ef0012002c06186df232a24e485d87f1003a07fc1378a63017e04f200ec00f05ba07ba007c001014a0214001800f09e200661a58146801f0004052808500060514092800900aa00f4061879b0b8e1c6c2dc8287001e24e488a90bb04de0a6412d817d2a9a) (ReplayFast.packedGroup 4 0x18487b88d90cba42ec6268008801f00840df81a9014a00f4007809f0002481402481e5009e131c0258045003a004a008c1bf014a00f4007809f00220102009c013200500460058055002e16cc87b88d921760044a5a804a80231e7c001400f88ee03dc002800b00aa008400b8001007a00360ab819f00060e0c1df813b13ae0022005c0170002006401e8011005204ec00681fd001605941318003001e4d2c01780b1215e24e432e89a10eae00b2007c02902ca098c005803d001a07f400b800101f200fc08481d8801700a40028021007a003400880010032055c005803f00ae00bc190802c8017055c07880c7001605dc09f93be8017055c078800b277d0036014800d009606941318003004200f4014820100220034000815701e2003c01290f317f203d415980c1004e2574011400f805600f401482010002004409d87a502fa16fc00d85c7002e16cc283803100be00242a687070ac248f41c180b10fba24e449d80e7114e235432184611982005424d87570dfa003c00f402b807a0044014813b04020084000802b034a098c00187a5006200242a68707247a0e0c05887dd02e224ea012c1cf004900ae006804a805300340144011801a0044014c0a5037e012c01440118012048c0008021002e00f4100826302ae0efc8f2854d0072))) (q (ReplayFast.packedGroup 2 0x2c02a80170b6600f4091826303ca4d9446b88d922aa197485d897114b100360028017001601540108001007a06fc0d2826301f2000c12d81d90f3e132c004875f069a24c449788a511aa43ec0e54005802e002c02a8021000200f4007800d000a003e01e800b00aa005c2d980a5035200440bf879b001e) (q (ReplayFast.packedGroup 1 0x1d7c0108123000202940019059125e0d2c46a948304950006000800b00aa008401e8263000e06fc0268043009500060048001000a0034023803f019e) (ReplayFast.packedGroup 0 0x2c02a80170012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36838 : (runProg 6 (evenMask 217) (s36838,get4 s36838 0) p36838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 54] [40] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 29] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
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
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6691 := (m.poolC false [53, 54] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h64 h70 h78 h88 h90 h92 h93 h94 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36838 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3294,(R Z7784 u94 94),(R u1 Z3 1)⟩,⟨Z959,Z4476,Z959,Z959⟩,⟨Z1778,(R Z5230 u112 112),Z1778,Z1778⟩,⟨(R u49 Z2525 49),Z6116,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z174,Z3589,Z174,Z174⟩,⟨(R u70 Z1131 70),Z4720,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1966 u6 6),Z5389,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u49 Z2700 49),Z6504,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z350,Z3816,Z350,Z350⟩,⟨Z1266,(R (R Z4895 u112 112) u124 124),Z1266,Z1266⟩,⟨(R Z2100 u112 112),(R Z5661 u93 93),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2822,(R Z6830 u94 94),Z2822,Z2822⟩⟩,⟨⟨(R u45 Z637 45),Z4088,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1541 u26 26),Z5001,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2309 45),Z5777,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3041 107),Z7470,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,Z7835,(R u65 Z30 65)⟩,⟨Z993,Z4554,Z993,Z993⟩,⟨Z1833,Z5271,Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z6182,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z193,Z3654,Z193,Z193⟩,⟨Z1161,(R Z4748 u124 124),Z1161,Z1161⟩,⟨Z2000,Z5421,Z2000,Z2000⟩,⟨Z2749,(R Z6594 u94 94),Z2749,Z2749⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3862,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z4934 u124 124),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨Z2203,(R Z5700 u112 112),Z2203,Z2203⟩,⟨Z2846,(R Z6873 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z776,Z4200,Z776,Z776⟩,⟨Z1587,Z5017,Z1587,Z1587⟩,⟨(R u109 Z2327 109),(R Z5802 u112 112),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3117 45),(R Z7534 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3463,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1031,(R Z4580 u124 124),Z1031,Z1031⟩,⟨Z1870,(R Z5305 u112 112),Z1870,Z1870⟩,⟨Z2626,Z6334,Z2626,Z2626⟩⟩,⟨⟨(R u70 Z292 70),Z3715,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R Z1195 u88 88),(R Z4794 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2051,Z5472,Z2051,Z2051⟩,⟨Z2773,Z6662,Z2773,Z2773⟩⟩,⟨⟨Z500,Z3886,Z500,Z500⟩,⟨Z1399,Z4951,Z1399,Z1399⟩,⟨(R u107 Z2227 107),(R (R Z5733 u93 93) u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2883,(R Z7193 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4274,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1619 u93 93),Z5036,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5846 u112 112),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3184 u64 64),(R (R Z7604 u64 64) u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3525,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1091,Z4648,Z1091,Z1091⟩,⟨Z1890,(R Z5358 u112 112),Z1890,Z1890⟩,⟨Z2661,Z6394,Z2661,Z2661⟩⟩,⟨⟨Z329,Z3763,Z329,Z329⟩,⟨(R u24 Z1213 24),Z4859,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2069,Z5545,Z2069,Z2069⟩,⟨Z2797,Z6780,Z2797,Z2797⟩⟩,⟨⟨(R u107 Z556 107),Z4054,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1471,Z4969,Z1471,Z1471⟩,⟨(R u43 Z2245 43),Z5760,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2960,Z7407,Z2960,Z2960⟩⟩,⟨⟨Z906,Z4355,Z906,Z906⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5054 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),Z5976,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3236 u64 64),(R Z7722 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3312 u124 124),(R (R Z7790 u64 64) u94 94),(R u1 Z18 1)⟩,⟨Z972,(R Z4496 u112 112),Z972,Z972⟩,⟨Z1782,Z5248,Z1782,Z1782⟩,⟨(R u49 Z2529 49),(R Z6134 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z179,Z3596,Z179,Z179⟩,⟨(R u24 Z1149 24),Z4735,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u70 Z1976 70),Z5399,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2713 113),(R Z6570 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3823,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1279 u26 26),Z4921,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5666,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2830,(R Z6850 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u16 (R u14 Z674 14) 16),Z4100,(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨Z1575,(R Z5005 u93 93),Z1575,Z1575⟩,⟨(R u109 Z2314 109),(R Z5781 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u124 124),Z7479,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3359,Z7843,Z35⟩,⟨(R u24 Z1001 24),Z4562,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1849,Z5275,Z1849,Z1849⟩,⟨(R u49 Z2577 49),Z6214,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3671,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1165,Z4770,Z1165,Z1165⟩,⟨Z2018,(R Z5454 u93 93),Z2018,Z2018⟩,⟨Z2756,(R (R Z6600 u64 64) u94 94),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z443 65),Z3873,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1371,Z4938,Z1371,Z1371⟩,⟨(R u43 Z2210 43),(R Z5709 u93 93),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u24 Z2856 24),Z7087,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4215,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1591,Z5021,Z1591,Z1591⟩,⟨(R u45 Z2331 45),Z5816,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3125 45),Z7543,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨Z88,Z3491,Z88,Z88⟩,⟨Z1044,Z4588,Z1044,Z1044⟩,⟨Z1877,Z5312,Z1877,Z1877⟩,⟨Z2637,(R Z6348 u64 64),Z2637,Z2637⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),Z3722,(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨(R Z1199 u88 88),Z4803,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2055,(R Z5494 u112 112),Z2055,Z2055⟩,⟨Z2777,(R Z6688 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z512,Z3996,Z512,Z512⟩,⟨(R u92 (R u90 Z1441 90) 92),Z4956,(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u107 Z2232 107),(R (R (R Z5744 u93 93) u112 112) u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2891 u88 88),Z7223,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4294 u112 112),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1623,(R Z5042 u112 112),Z1623,Z1623⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5856 u112 112),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3198,(R Z7617 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z158,Z3550,Z158,Z158⟩,⟨(R u24 Z1096 24),Z4680,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1913,(R Z5369 u93 93),Z1913,Z1913⟩,⟨Z2670,(R Z6414 u94 94),Z2670,Z2670⟩⟩,⟨⟨Z333,Z3771,Z333,Z333⟩,⟨(R u24 Z1217 24),(R Z4863 u112 112),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2078,Z5550,Z2078,Z2078⟩,⟨Z2808,Z6789,Z2808,Z2808⟩⟩,⟨⟨Z567,Z4062,Z567,Z567⟩,⟨Z1488,Z4975,Z1488,Z1488⟩,⟨(R u43 Z2249 43),Z5764,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2982 90),Z7418,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z922,Z4366,Z922,Z922⟩,⟨Z1748,Z5198,Z1748,Z1748⟩,⟨(R u113 Z2512 113),(R Z5993 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3242,(R Z7771 u94 94),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3316 u112 112) u124 124),(R (R Z7795 u64 64) u94 94),(R u65 Z22 65)⟩,⟨Z983,(R Z4520 u93 93),Z983,Z983⟩,⟨(R u43 Z1793 43),(R Z5258 u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2550 113),Z6152,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z185,Z3632,Z185,Z185⟩,⟨(R u24 Z1153 24),(R Z4740 u93 93),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u70 Z1984 70),(R (R Z5409 u112 112) u124 124),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u113 Z2725 113),(R Z6574 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z3830,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R Z1306 u93 93),(R Z4926 u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5670,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2835,(R (R Z6855 u64 64) u94 94),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z732 16),(R Z4104 u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1579,(R (R Z5009 u93 93) u124 124),Z1579,Z1579⟩,⟨(R u109 Z2319 109),Z5785,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7492 u94 94),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3405,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1017 92),(R Z4569 u112 112),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1856,(R Z5282 u124 124),Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z6296,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3683,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1187,(R Z4779 u112 112),Z1187,Z1187⟩,⟨Z2032,Z5464,Z2032,Z2032⟩,⟨Z2760,Z6616,Z2760,Z2760⟩⟩,⟨⟨(R u14 Z466 14),Z3878,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1385 u28 28),Z4943,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2216 43),(R Z5713 u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2868,(R Z7138 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z785 16),(R Z4234 u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1605,(R Z5026 u124 124),Z1605,Z1605⟩,⟨(R u45 Z2335 45),(R Z5828 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3143 109),Z7584,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3500,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1057,Z4608,Z1057,Z1057⟩,⟨Z1882,(R Z5329 u93 93),Z1882,Z1882⟩,⟨Z2646,(R Z6366 u94 94),Z2646,Z2646⟩⟩,⟨⟨Z310,Z3739,Z310,Z310⟩,⟨(R u24 Z1205 24),Z4819,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2060,(R Z5502 u112 112),Z2060,Z2060⟩,⟨Z2782,(R Z6700 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u43 Z531 43),Z4011,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1447 92),Z4960,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2237 107),(R Z5752 u93 93),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2934 113),(R Z7262 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4300,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1628 16),Z5046,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2456 u64 64),(R (R Z5866 u112 112) u124 124),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3208 u94 94),Z7623,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨Z162,Z3557,Z162,Z162⟩,⟨Z1102,(R Z4696 u112 112),Z1102,Z1102⟩,⟨(R u109 Z1930 109),Z5376,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2677,Z6422,Z2677,Z2677⟩⟩,⟨⟨Z340,Z3794,Z340,Z340⟩,⟨(R u24 Z1221 24),Z4867,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2085,(R Z5567 u112 112),Z2085,Z2085⟩,⟨Z2812,Z6800,Z2812,Z2812⟩⟩,⟨⟨(R u92 Z599 92),Z4076,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u14 Z1522 14),(R Z4991 u93 93),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u107 Z2270 107),Z5768,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2992 90),(R Z7454 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u90 Z927 90),Z4392,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1756,(R Z5205 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6002,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3252,(R (R Z7775 u64 64) u94 94),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3322,(R Z7822 u64 64),(R u65 Z26 65)⟩,⟨Z988,(R Z4540 u93 93),Z988,Z988⟩,⟨(R u107 Z1818 107),(R Z5267 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),Z6162,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z189,Z3639,Z189,Z189⟩,⟨(R u24 Z1157 24),Z4744,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u70 Z1989 70),Z5413,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2737,(R Z6585 u94 94),Z2737,Z2737⟩⟩,⟨⟨(R u70 Z380 70),Z3858,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u90 Z1341 90),Z4930,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2177,(R Z5688 u112 112),Z2177,Z2177⟩,⟨Z2839,Z6869,Z2839,Z2839⟩⟩,⟨⟨(R Z772 u80 80),(R Z4112 u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1583,Z5013,Z1583,Z1583⟩,⟨(R u109 Z2323 109),(R Z5791 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,(R Z7521 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1024 92),Z4574,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1862,(R Z5293 u112 112),Z1862,Z1862⟩,⟨(R u113 Z2605 113),(R Z6314 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 Z283 70),Z3707,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1191,Z4785,Z1191,Z1191⟩,⟨Z2047,(R Z5468 u112 112),Z2047,Z2047⟩,⟨Z2768,(R Z6628 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u90 Z488 90),Z3882,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u92 Z1393 92),(R Z4947 u112 112),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2223 43),(R Z5718 u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2874,(R Z7142 u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4244 u124 124),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1615,(R Z5031 u112 112),Z1615,Z1615⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5838 u112 112),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3179 u64 64),(R Z7600 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1071,Z4628,Z1071,Z1071⟩,⟨Z1886,Z5336,Z1886,Z1886⟩,⟨Z2651,Z6384,Z2651,Z2651⟩⟩,⟨⟨Z323,Z3759,Z323,Z323⟩,⟨(R u24 Z1209 24),(R Z4844 u112 112),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2065,Z5531,Z2065,Z2065⟩,⟨Z2786,Z6742,Z2786,Z2786⟩⟩,⟨⟨(R u107 Z547 107),(R Z4031 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1456 92),Z4964,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u107 Z2241 107),(R Z5756 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2947,Z7398,Z2947,Z2947⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4330,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),(R Z5050 u112 112),(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨(R u49 Z2499 49),Z5903,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3229,(R Z7700 u94 94),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z166,Z3574,Z166,Z166⟩,⟨(R u24 Z1110 24),(R Z4706 u112 112),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1944,Z5380,Z1944,Z1944⟩,⟨Z2681,Z6438,Z2681,Z2681⟩⟩,⟨⟨Z346,Z3803,Z346,Z346⟩,⟨(R u24 Z1225 24),(R Z4878 u112 112),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2094,(R Z5579 u112 112),Z2094,Z2094⟩,⟨Z2818,Z6811,Z2818,Z2818⟩⟩,⟨⟨Z618,Z4081,Z618,Z618⟩,⟨(R u14 Z1529 14),(R Z4997 u112 112),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u45 Z2299 45),Z5772,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3009 43),(R Z7458 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z944,Z4408,Z944,Z944⟩,⟨Z1771,Z5223,Z1771,Z1771⟩,⟨(R u113 Z2521 113),Z6022,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3261,(R Z7779 u94 94),Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3299,(R (R Z7786 u64 64) u94 94),(R u1 Z4 1)⟩,⟨Z967,Z4484,Z967,Z967⟩,⟨Z1779,Z5233,Z1779,Z1779⟩,⟨(R u49 Z2526 49),Z6118,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z175,Z3591,Z175,Z175⟩,⟨(R u70 Z1140 70),(R Z4724 u124 124),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1967 u6 6),(R Z5392 u112 112),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2705,Z6518,Z2705,Z2705⟩⟩,⟨⟨Z351,Z3817,Z351,Z351⟩,⟨Z1267,(R Z4896 u112 112),Z1267,Z1267⟩,⟨(R Z2101 u112 112),(R Z5662 u93 93),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2823,Z6833,Z2823,Z2823⟩⟩,⟨⟨(R u109 Z657 109),Z4092,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,(R Z5002 u93 93),Z1572,Z1572⟩,⟨(R u45 Z2311 45),Z5778,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3042 107),Z7474,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,(R Z7836 u64 64),(R u65 Z31 65)⟩,⟨(R u24 Z995 24),Z4556,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1837,(R Z5272 u112 112),Z1837,Z1837⟩,⟨Z2574,(R Z6198 u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z206 1),Z3656,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1162,Z4749,Z1162,Z1162⟩,⟨Z2006,(R Z5426 u112 112),Z2006,Z2006⟩,⟨Z2750,(R (R Z6597 u64 64) u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1353 90),Z4935,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2204,(R Z5701 u112 112),Z2204,Z2204⟩,⟨(R u24 Z2847 24),Z6874,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4212 u93 93),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1588,(R Z5018 u124 124),Z1588,Z1588⟩,⟨(R u109 Z2328 109),(R Z5807 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3119 45),(R Z7535 u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3465,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u92 Z1035 92),Z4582,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1873,(R Z5306 u112 112),Z1873,Z1873⟩,⟨Z2628,Z6336,Z2628,Z2628⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),Z3716,(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨(R Z1196 u88 88),Z4795,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2052,(R Z5476 u112 112),Z2052,Z2052⟩,⟨Z2774,Z6666,Z2774,Z2774⟩⟩,⟨⟨(R u90 Z501 90),Z3974,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1404,Z4952,Z1404,Z1404⟩,⟨(R u107 Z2228 107),(R Z5734 u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2888 u88 88),Z7207,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z794 16),Z4276,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1620 u93 93),(R Z5037 u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5853 u112 112),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3186,Z7607,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3545,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1093 u93 93),(R Z4656 u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u45 Z1892 45),Z5362,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2664,Z6396,Z2664,Z2664⟩⟩,⟨⟨Z330,Z3765,Z330,Z330⟩,⟨(R u24 Z1214 24),Z4860,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2074,(R Z5546 u112 112),Z2074,Z2074⟩,⟨Z2801,(R Z6784 u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z557 107),Z4056,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1473,Z4971,Z1473,Z1473⟩,⟨(R u43 Z2246 43),Z5761,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2971 u26 26),(R Z7414 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4358 u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5055 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),Z5978,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3237,Z7727,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3313 u112 112) u124 124),(R Z7791 u94 94),(R u65 Z19 65)⟩,⟨Z979,(R Z4504 u124 124),Z979,Z979⟩,⟨Z1784,(R Z5253 u112 112),Z1784,Z1784⟩,⟨(R u49 Z2530 49),(R Z6136 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z180,Z3598,Z180,Z180⟩,⟨(R u24 Z1150 24),Z4736,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u70 Z1979 70),(R Z5403 u112 112),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2714 113),(R Z6571 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3824,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u90 Z1283 90),Z4922,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5667 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2831,(R Z6851 u94 94),Z2831,Z2831⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R Z4101 u112 112),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1576,(R Z5006 u93 93),Z1576,Z1576⟩,⟨(R u109 Z2315 109),(R Z5782 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3054,Z7483,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3382,Z7844,(R u1 Z37 1)⟩,⟨(R u24 Z1002 24),Z4564,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1850,Z5276,Z1850,Z1850⟩,⟨(R u49 Z2578 49),Z6218,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3672,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1167,Z4772,Z1167,Z1167⟩,⟨Z2020,(R (R Z5459 u93 93) u112 112),Z2020,Z2020⟩,⟨Z2757,Z6604,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z449 65),Z3874,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1381 u28 28),Z4940,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2212 43),(R Z5710 u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u24 Z2859 24),(R Z7094 u64 64),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u16 Z782 16),Z4216,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1592,Z5023,Z1592,Z1592⟩,⟨(R u45 Z2332 45),(R Z5818 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3134 109),(R Z7545 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1050,Z4592,Z1050,Z1050⟩,⟨Z1879,Z5317,Z1879,Z1879⟩,⟨Z2639,Z6350,Z2639,Z2639⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),Z3733,(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨(R u24 Z1202 24),(R Z4808 u112 112),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2056,(R Z5499 u112 112),Z2056,Z2056⟩,⟨Z2778,Z6690,Z2778,Z2778⟩⟩,⟨⟨(R u43 Z521 43),(R Z4008 u93 93),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 (R u90 Z1442 90) 92),Z4957,(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u107 Z2234 107),(R (R Z5745 u93 93) u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2892 u88 88),(R Z7257 u94 94),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4295 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1624 u93 93),Z5043,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5863 u112 112) u124 124),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3205,Z7618,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z159,Z3551,Z159,Z159⟩,⟨(R u24 Z1097 24),(R Z4684 u124 124),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u109 Z1918 109),(R Z5372 u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2673,(R Z6416 u94 94),Z2673,Z2673⟩⟩,⟨⟨Z334,Z3773,Z334,Z334⟩,⟨(R u24 Z1218 24),Z4864,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2079,(R Z5554 u112 112),Z2079,Z2079⟩,⟨Z2809,Z6793,Z2809,Z2809⟩⟩,⟨⟨(R u16 Z570 16),Z4064,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1489,(R Z4976 u124 124),Z1489,Z1489⟩,⟨(R u43 Z2250 43),(R Z5765 u124 124),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2989,Z7419,Z2989,Z2989⟩⟩,⟨⟨(R u90 Z923 90),(R Z4380 u93 93),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1749,Z5199,Z1749,Z1749⟩,⟨(R u113 Z2513 113),(R Z5994 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3244,(R Z7772 u94 94),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,(R (R Z7796 u64 64) u94 94),(R u65 Z23 65)⟩,⟨Z984,(R Z4532 u93 93),Z984,Z984⟩,⟨(R u43 Z1801 43),(R (R Z5263 u93 93) u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2551 113),Z6154,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z186,Z3633,Z186,Z186⟩,⟨(R u24 Z1154 24),Z4741,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u70 Z1985 70),(R Z5410 u112 112),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2726 113),(R Z6577 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3842,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 (R u90 Z1335 90) 92),Z4927,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨Z2155,Z5671,Z2155,Z2155⟩,⟨Z2836,Z6857,Z2836,Z2836⟩⟩,⟨⟨Z750,Z4106,Z750,Z750⟩,⟨Z1580,(R Z5010 u93 93),Z1580,Z1580⟩,⟨(R u109 Z2320 109),(R Z5786 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3076 u28 28),Z7493,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,(R Z4570 u112 112),Z1018,Z1018⟩,⟨Z1857,(R Z5287 u112 112),Z1857,Z1857⟩,⟨(R u113 Z2602 113),Z6298,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3684,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1188,Z4780,Z1188,Z1188⟩,⟨Z2043,Z5465,Z2043,Z2043⟩,⟨Z2762,Z6620,Z2762,Z2762⟩⟩,⟨⟨(R u14 Z472 14),Z3879,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u92 Z1387 92),Z4944,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2217 43),(R (R Z5714 u93 93) u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2869,(R Z7139 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z786 16),(R Z4236 u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1606,Z5028,Z1606,Z1606⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5829 u112 112) u124 124),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u109 Z3145 109),(R Z7597 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,(R Z4612 u124 124),Z1063,Z1063⟩,⟨Z1883,Z5330,Z1883,Z1883⟩,⟨Z2647,(R Z6368 u94 94),Z2647,Z2647⟩⟩,⟨⟨Z316,Z3741,Z316,Z316⟩,⟨(R u24 Z1206 24),(R Z4821 u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2061,(R Z5521 u93 93),Z2061,Z2061⟩,⟨Z2783,(R Z6708 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u43 Z532 43),Z4012,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 (R u90 Z1450 90) 92),(R Z4961 u112 112),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u107 Z2238 107),Z5753,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2937 113),(R (R Z7264 u64 64) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4304 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u24 (R u16 Z1633 16) 24),(R Z5047 u112 112),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u49 Z2490 49),(R (R Z5867 u112 112) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3209 u94 94),(R Z7626 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z163,Z3559,Z163,Z163⟩,⟨Z1104,(R (R Z4698 u112 112) u124 124),Z1104,Z1104⟩,⟨(R u109 Z1931 109),(R Z5377 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2678 u124 124),Z6426,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z341,Z3795,Z341,Z341⟩,⟨(R u24 Z1222 24),(R Z4871 u112 112),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2087,(R Z5572 u112 112),Z2087,Z2087⟩,⟨Z2815,Z6801,Z2815,Z2815⟩⟩,⟨⟨(R u92 Z605 92),(R Z4077 u93 93),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1523,Z4992,Z1523,Z1523⟩,⟨(R u107 Z2272 107),(R Z5769 u112 112),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2993 u124 124),(R Z7455 u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z932,Z4400,Z932,Z932⟩,⟨Z1768,Z5207,Z1768,Z1768⟩,⟨(R u113 Z2517 113),Z6012,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3255,(R Z7776 u94 94),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3324,(R Z7826 u64 64),(R u65 Z27 65)⟩,⟨Z989,(R (R Z4544 u93 93) u124 124),Z989,Z989⟩,⟨(R u107 Z1819 107),Z5268,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),(R Z6168 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z190,Z3641,Z190,Z190⟩,⟨(R u24 Z1158 24),Z4745,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1990,Z5414,Z1990,Z1990⟩,⟨Z2742,(R Z6586 u94 94),Z2742,Z2742⟩⟩,⟨⟨(R u70 Z383 70),Z3859,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u90 Z1342 90),Z4931,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2178,(R Z5693 u112 112),Z2178,Z2178⟩,⟨Z2840,Z6870,Z2840,Z2840⟩⟩,⟨⟨(R Z773 u80 80),Z4114,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1584,Z5014,Z1584,Z1584⟩,⟨(R u109 Z2324 109),Z5792,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3108 45),(R Z7531 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z4575,Z1025,Z1025⟩,⟨Z1863,(R Z5298 u112 112),Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R Z6316 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3708,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1192,Z4789,Z1192,Z1192⟩,⟨Z2048,Z5469,Z2048,Z2048⟩,⟨Z2769,Z6638,Z2769,Z2769⟩⟩,⟨⟨Z489,Z3883,Z489,Z489⟩,⟨(R u92 Z1394 92),Z4948,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2224 43),(R (R Z5720 u93 93) u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2877,(R (R Z7144 u64 64) u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4246,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1616,Z5032,Z1616,Z1616⟩,⟨(R u109 Z2360 109),(R Z5843 u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3180 u64 64),(R Z7601 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1072,(R Z4632 u112 112),Z1072,Z1072⟩,⟨Z1887,Z5339,Z1887,Z1887⟩,⟨Z2653,Z6386,Z2653,Z2653⟩⟩,⟨⟨Z324,Z3760,Z324,Z324⟩,⟨(R u24 Z1210 24),(R Z4849 u93 93),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2066,(R Z5532 u93 93),Z2066,Z2066⟩,⟨Z2787,(R Z6755 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z548 107),(R Z4032 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R u92 Z1464 92) u124 124),Z4965,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨Z2242,Z5757,Z2242,Z2242⟩,⟨Z2949,(R Z7402 u94 94),Z2949,Z2949⟩⟩,⟨⟨Z883,Z4332,Z883,Z883⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5051 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),Z5960,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3232 u64 64),(R Z7701 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z167,Z3575,Z167,Z167⟩,⟨Z1113,(R Z4708 u112 112),Z1113,Z1113⟩,⟨Z1946,Z5381,Z1946,Z1946⟩,⟨(R u49 Z2682 49),Z6440,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z347,Z3810,Z347,Z347⟩,⟨(R u24 Z1226 24),Z4885,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R Z2096 u112 112),(R Z5580 u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2819,Z6812,Z2819,Z2819⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4082,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u14 Z1533 14),Z4998,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u45 Z2300 45),(R Z5774 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3015 43),(R Z7459 u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z945,(R Z4412 u124 124),Z945,Z945⟩,⟨Z1772,(R Z5224 u93 93),Z1772,Z1772⟩,⟨Z2522,Z6024,Z2522,Z2522⟩,⟨Z3262,(R (R Z7781 u64 64) u94 94),Z3262,Z3262⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3305,(R Z7787 u94 94),(R u1 Z8 1)⟩,⟨Z968,Z4492,Z968,Z968⟩,⟨Z1780,Z5234,Z1780,Z1780⟩,⟨(R u49 Z2527 49),Z6120,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z176,Z3593,Z176,Z176⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4728 u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R Z1968 u6 6),Z5393,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u113 Z2708 113),Z6526,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z352,Z3818,Z352,Z352⟩,⟨(R Z1275 u26 26),(R Z4897 u112 112),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2102,Z5663,Z2102,Z2102⟩,⟨Z2827,(R Z6848 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u109 Z659 109),Z4096,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1573,(R Z5003 u93 93),Z1573,Z1573⟩,⟨(R u45 Z2312 45),(R Z5779 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3044 107),Z7475,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,Z7837,(R u65 Z32 65)⟩,⟨(R u24 Z996 24),Z4558,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1840,Z5273,Z1840,Z1840⟩,⟨Z2575,Z6204,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z213 1),Z3658,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1163,Z4750,Z1163,Z1163⟩,⟨Z2012,Z5444,Z2012,Z2012⟩,⟨Z2754,(R (R Z6598 u64 64) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z429,Z3866,Z429,Z429⟩,⟨(R (R u90 Z1358 90) u94 94),Z4936,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2205,Z5707,Z2205,Z2205⟩,⟨(R u24 Z2850 24),(R Z7073 u94 94),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4213,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1589,Z5019,Z1589,Z1589⟩,⟨Z2329,(R Z5809 u112 112),Z2329,Z2329⟩,⟨(R u45 Z3121 45),(R Z7536 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1038 u88 88),Z4584,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1875,(R Z5307 u124 124),Z1875,Z1875⟩,⟨Z2633,Z6340,Z2633,Z2633⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z3718,(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨(R Z1197 u88 88),Z4797,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2053,(R Z5483 u112 112),Z2053,Z2053⟩,⟨Z2775,Z6676,Z2775,Z2775⟩⟩,⟨⟨(R u90 Z505 90),Z3976,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1412,Z4954,Z1412,Z1412⟩,⟨(R u107 Z2229 107),(R (R Z5738 u93 93) u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2889 u88 88),(R Z7218 u94 94),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 Z795 16),Z4284,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1621 u93 93),Z5038,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5854 u112 112) u124 124),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3195,Z7608,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z139,Z3546,Z139,Z139⟩,⟨(R Z1094 u93 93),(R Z4674 u112 112),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨(R u45 Z1898 45),(R Z5363 u93 93),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2666,(R Z6400 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z331,Z3767,Z331,Z331⟩,⟨(R u24 Z1215 24),Z4861,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2075,Z5547,Z2075,Z2075⟩,⟨Z2804,Z6787,Z2804,Z2804⟩⟩,⟨⟨(R u107 Z558 107),Z4058,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1477,Z4973,Z1477,Z1477⟩,⟨(R u43 Z2247 43),Z5762,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2978,Z7415,Z2978,Z2978⟩⟩,⟨⟨(R Z908 u26 26),(R Z4360 u124 124),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1731,Z5056,Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z5980,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3239,(R Z7769 u94 94),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3314 u112 112),(R Z7792 u94 94),(R u65 Z20 65)⟩,⟨Z980,(R Z4514 u93 93),Z980,Z980⟩,⟨(R u43 Z1789 43),Z5256,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),Z6140,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z182,Z3613,Z182,Z182⟩,⟨(R u24 Z1151 24),Z4737,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1981,Z5404,Z1981,Z1981⟩,⟨(R u113 Z2718 113),(R Z6572 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z3825,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u90 Z1284 90),Z4923,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5668,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2833,(R Z6852 u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u14 (R Z696 u6 6) 14),(R Z4102 u112 112),(R u14 (R Z696 u6 6) 14),(R u14 (R Z696 u6 6) 14)⟩,⟨Z1577,(R (R Z5007 u93 93) u112 112),Z1577,Z1577⟩,⟨(R u109 Z2316 109),(R Z5783 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3073 u64 64),Z7484,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3385,(R Z7845 u64 64),(R u1 Z38 1)⟩,⟨Z1005,Z4566,Z1005,Z1005⟩,⟨Z1851,(R Z5280 u112 112),Z1851,Z1851⟩,⟨(R u49 Z2579 49),Z6226,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3680,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1185,(R Z4773 u93 93),Z1185,Z1185⟩,⟨Z2021,(R Z5460 u93 93),Z2021,Z2021⟩,⟨Z2758,Z6608,Z2758,Z2758⟩⟩,⟨⟨Z455,Z3875,Z455,Z455⟩,⟨(R Z1382 u28 28),(R Z4941 u93 93),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2213 43),(R Z5711 u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2861 u64 64),(R Z7098 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z783 16),Z4220,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1603,(R Z5024 u112 112),Z1603,Z1603⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5819,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u109 Z3137 109),Z7547,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1051,Z4600,Z1051,Z1051⟩,⟨Z1880,(R Z5322 u112 112),Z1880,Z1880⟩,⟨Z2643,Z6352,Z2643,Z2643⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),Z3735,(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨(R u24 Z1203 24),Z4809,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2057,(R (R Z5500 u112 112) u124 124),Z2057,Z2057⟩,⟨Z2780,Z6691,Z2780,Z2780⟩⟩,⟨⟨(R u43 Z522 43),Z4009,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1444 92),Z4958,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2235 107),(R (R Z5746 u93 93) u112 112),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2902 49),(R Z7260 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4296 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,(R Z5044 u124 124),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5864 u112 112),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3206 u94 94),Z7619,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨Z160,Z3553,Z160,Z160⟩,⟨(R u24 Z1099 24),Z4692,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 Z1924 109),Z5373,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2675 u124 124),Z6418,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z335,Z3774,Z335,Z335⟩,⟨(R u24 Z1219 24),(R Z4865 u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2081,Z5555,Z2081,Z2081⟩,⟨Z2810,(R Z6797 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R u16 Z576 16),Z4066,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1490,Z4977,Z1490,Z1490⟩,⟨(R u43 Z2251 43),Z5766,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2990 90),(R Z7422 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u90 Z924 90),Z4382,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1754,(R Z5203 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2514 113),(R Z5996 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3246,(R Z7773 u94 94),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3320,Z7803,(R u65 Z24 65)⟩,⟨Z985,(R (R Z4534 u93 93) u112 112),Z985,Z985⟩,⟨(R u43 Z1802 43),(R Z5264 u93 93),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2552 113),Z6157,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z187,Z3635,Z187,Z187⟩,⟨(R u24 Z1155 24),Z4742,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u70 Z1987 70),(R Z5411 u112 112),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2731,(R Z6578 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u24 Z372 24),Z3847,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u92 (R u90 Z1336 90) 92),Z4928,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨Z2175,(R Z5675 u112 112),Z2175,Z2175⟩,⟨Z2837,Z6863,Z2837,Z2837⟩⟩,⟨⟨Z764,Z4108,Z764,Z764⟩,⟨Z1581,(R Z5011 u93 93),Z1581,Z1581⟩,⟨(R u109 Z2321 109),(R Z5787 u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7500 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1019,(R Z4571 u112 112),Z1019,Z1019⟩,⟨Z1858,(R Z5289 u124 124),Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z6300,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3694,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1189,(R Z4781 u124 124),Z1189,Z1189⟩,⟨Z2044,Z5466,Z2044,Z2044⟩,⟨Z2763,Z6624,Z2763,Z2763⟩⟩,⟨⟨(R u14 Z477 14),Z3880,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u92 Z1388 92),Z4945,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2218 43),(R Z5715 u93 93),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2871,(R Z7140 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u16 Z787 16),Z4240,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1607,Z5029,Z1607,Z1607⟩,⟨(R u45 Z2337 45),(R Z5830 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,(R Z7598 u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1064,Z4620,Z1064,Z1064⟩,⟨Z1884,Z5333,Z1884,Z1884⟩,⟨Z2648,Z6372,Z2648,Z2648⟩⟩,⟨⟨Z319,Z3756,Z319,Z319⟩,⟨(R u24 Z1207 24),Z4822,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2063,Z5522,Z2063,Z2063⟩,⟨Z2784,(R Z6712 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u107 Z542 107),(R Z4029 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 (R u90 Z1451 90) 92),Z4962,(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u107 Z2239 107),Z5754,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2942,Z7278,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4314,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u24 (R u16 Z1639 16) 24),(R (R Z5048 u112 112) u124 124),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u49 Z2491 49),(R Z5868 u112 112),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3210 u94 94),(R Z7629 u64 64),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨Z164,Z3561,Z164,Z164⟩,⟨(R u24 Z1106 24),(R (R Z4700 u112 112) u124 124),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1939,Z5378,Z1939,Z1939⟩,⟨(R Z2679 u124 124),Z6430,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z343,Z3799,Z343,Z343⟩,⟨(R u24 Z1223 24),(R Z4873 u124 124),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2088,(R Z5577 u112 112),Z2088,Z2088⟩,⟨Z2816,(R Z6809 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u92 Z611 92),(R Z4079 u93 93),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u14 Z1527 14),Z4995,(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u107 Z2277 107),Z5770,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2999,(R Z7456 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z936,(R Z4402 u112 112),Z936,Z936⟩,⟨Z1769,Z5212,Z1769,Z1769⟩,⟨(R u113 Z2518 113),Z6014,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3258,(R Z7777 u94 94),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3325,Z7833,(R u65 Z28 65)⟩,⟨(R u24 Z990 24),(R Z4548 u93 93),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u107 Z1827 107),Z5269,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),Z6178,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z191,Z3652,Z191,Z191⟩,⟨Z1159,(R Z4746 u112 112),Z1159,Z1159⟩,⟨Z1996,Z5417,Z1996,Z1996⟩,⟨Z2746,(R Z6587 u94 94),Z2746,Z2746⟩⟩,⟨⟨Z386,Z3860,Z386,Z386⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z4932 u112 112),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨Z2201,(R Z5698 u112 112),Z2201,Z2201⟩,⟨Z2841,Z6871,Z2841,Z2841⟩⟩,⟨⟨(R Z774 u80 80),Z4116,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1585,Z5015,Z1585,Z1585⟩,⟨(R u109 Z2325 109),(R Z5797 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3111 45),(R Z7532 u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1029 92),Z4576,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1866,(R Z5303 u112 112),Z1866,Z1866⟩,⟨(R u113 Z2616 113),Z6320,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u70 Z286 70),Z3710,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1193,Z4791,Z1193,Z1193⟩,⟨Z2049,(R Z5470 u124 124),Z2049,Z2049⟩,⟨Z2771,Z6646,Z2771,Z2771⟩⟩,⟨⟨(R u90 Z495 90),Z3884,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 Z1395 92),(R Z4949 u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2225 43),(R Z5721 u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2878,Z7167,Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4248,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1617,(R Z5033 u124 124),Z1617,Z1617⟩,⟨(R u109 Z2361 109),(R (R Z5844 u112 112) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3181 u64 64),(R Z7602 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1089 u93 93),Z4636,(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1888,(R Z5352 u93 93),Z1888,Z1888⟩,⟨Z2654,Z6388,Z2654,Z2654⟩⟩,⟨⟨Z325,Z3761,Z325,Z325⟩,⟨(R u24 Z1211 24),(R (R Z4854 u93 93) u112 112),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2067,(R (R Z5537 u93 93) u112 112),Z2067,Z2067⟩,⟨Z2795,Z6758,Z2795,Z2795⟩⟩,⟨⟨(R u107 Z551 107),Z4036,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1467,Z4967,Z1467,Z1467⟩,⟨(R u43 Z2243 43),(R Z5758 u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2957,Z7405,Z2957,Z2957⟩⟩,⟨⟨(R Z904 u26 26),(R Z4350 u112 112),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5052,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2506 113),Z5962,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3234 u64 64),(R (R Z7704 u64 64) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z172,Z3578,Z172,Z172⟩,⟨(R u70 Z1127 70),(R Z4712 u124 124),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1955,(R Z5385 u112 112),Z1955,Z1955⟩,⟨(R u49 Z2688 49),(R Z6446 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z348,Z3811,Z348,Z348⟩,⟨(R u24 Z1227 24),(R Z4889 u112 112),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R Z2097 u112 112),(R Z5653 u93 93),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2820,Z6814,Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4083,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u14 Z1535 14),(R Z4999 u124 124),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u45 Z2306 45),Z5775,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3018 43),(R (R Z7460 u64 64) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z957,(R Z4472 u93 93),Z957,Z957⟩,⟨Z1774,Z5225,Z1774,Z1774⟩,⟨(R u49 Z2523 49),(R Z6028 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3263,(R Z7782 u94 94),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3311 u112 112) u124 124),(R Z7788 u94 94),(R u1 Z12 1)⟩,⟨Z969,(R Z4494 u112 112),Z969,Z969⟩,⟨Z1781,(R Z5247 u93 93),Z1781,Z1781⟩,⟨(R u49 Z2528 49),(R Z6133 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z178,Z3595,Z178,Z178⟩,⟨Z1148,Z4734,Z1148,Z1148⟩,⟨(R Z1969 u6 6),(R Z5398 u112 112),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2712 113),(R Z6569 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z353,Z3821,Z353,Z353⟩,⟨(R Z1278 u26 26),Z4899,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5664,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2828,(R Z6849 u94 94),Z2828,Z2828⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4098,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1574,(R Z5004 u93 93),Z1574,Z1574⟩,⟨(R u109 Z2313 109),(R (R Z5780 u112 112) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3045 107),(R Z7478 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,(R Z7841 u64 64),(R u65 Z34 65)⟩,⟨Z999,Z4560,Z999,Z999⟩,⟨Z1847,(R Z5274 u124 124),Z1847,Z1847⟩,⟨(R u49 Z2576 49),Z6210,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3668,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1164,Z4768,Z1164,Z1164⟩,⟨Z2017,(R Z5449 u112 112),Z2017,Z2017⟩,⟨Z2755,(R (R Z6599 u64 64) u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1360,Z4937,Z1360,Z1360⟩,⟨Z2206,(R Z5708 u93 93),Z2206,Z2206⟩,⟨(R u24 Z2853 24),(R Z7086 u94 94),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4214,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1590,Z5020,Z1590,Z1590⟩,⟨(R u45 Z2330 45),(R Z5810 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3124 45),(R (R Z7538 u64 64) u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,Z4586,Z1042,Z1042⟩,⟨Z1876,Z5309,Z1876,Z1876⟩,⟨Z2636,Z6344,Z2636,Z2636⟩⟩,⟨⟨(R u70 Z296 70),Z3719,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R Z1198 u88 88),Z4798,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2054,(R Z5489 u112 112),Z2054,Z2054⟩,⟨Z2776,Z6684,Z2776,Z2776⟩⟩,⟨⟨(R Z507 u78 78),Z3983,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 (R u90 Z1440 90) 92),(R Z4955 u93 93),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u107 Z2230 107),(R (R Z5743 u93 93) u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2890 u88 88),Z7222,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4293 u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1622 u93 93),Z5040,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5855 u112 112),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3196,(R Z7611 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z141,Z3547,Z141,Z141⟩,⟨Z1095,(R Z4676 u112 112),Z1095,Z1095⟩,⟨(R u45 Z1899 45),(R (R Z5368 u93 93) u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2667,(R Z6413 u94 94),Z2667,Z2667⟩⟩,⟨⟨Z332,Z3769,Z332,Z332⟩,⟨(R u24 Z1216 24),Z4862,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2076,(R Z5548 u124 124),Z2076,Z2076⟩,⟨Z2807,Z6788,Z2807,Z2807⟩⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,⟨Z1487,(R Z4974 u112 112),Z1487,Z1487⟩,⟨(R u43 Z2248 43),(R Z5763 u112 112),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2979 90),Z7417,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u90 Z920 90),Z4364,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1742,(R Z5197 u93 93),Z1742,Z1742⟩,⟨(R u113 Z2511 113),Z5988,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3241,(R Z7770 u94 94),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3315 u112 112) u124 124),(R (R Z7793 u64 64) u94 94),(R u65 Z21 65)⟩,⟨Z981,(R Z4516 u93 93),Z981,Z981⟩,⟨(R u43 Z1792 43),Z5257,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2549 113),Z6142,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z184,Z3620,Z184,Z184⟩,⟨(R u24 Z1152 24),Z4739,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u70 Z1982 70),(R Z5408 u112 112),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2720 113),(R Z6573 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3829,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u90 Z1290 90),Z4925,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5669 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2834,(R Z6853 u94 94),Z2834,Z2834⟩⟩,⟨⟨Z724,(R Z4103 u112 112),Z724,Z724⟩,⟨Z1578,(R Z5008 u93 93),Z1578,Z1578⟩,⟨(R u109 Z2317 109),Z5784,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7485 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3388,(R Z7847 u64 64),(R u1 Z39 1)⟩,⟨(R u24 Z1008 24),Z4568,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1853,Z5281,Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R Z6230 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3682,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,Z4774,Z1186,Z1186⟩,⟨Z2022,(R Z5463 u93 93),Z2022,Z2022⟩,⟨Z2759,Z6612,Z2759,Z2759⟩⟩,⟨⟨Z459,Z3876,Z459,Z459⟩,⟨(R Z1383 u28 28),Z4942,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2214 43),(R (R Z5712 u93 93) u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2867,(R Z7137 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z784 16),Z4224,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1604,Z5025,Z1604,Z1604⟩,⟨(R u45 Z2334 45),(R Z5823 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3139 109),Z7552,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1056,(R Z4604 u112 112),Z1056,Z1056⟩,⟨Z1881,Z5328,Z1881,Z1881⟩,⟨Z2645,Z6360,Z2645,Z2645⟩⟩,⟨⟨Z300,Z3737,Z300,Z300⟩,⟨(R u24 Z1204 24),Z4816,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2058,(R Z5501 u112 112),Z2058,Z2058⟩,⟨Z2781,Z6694,Z2781,Z2781⟩⟩,⟨⟨(R u43 Z528 43),Z4010,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u92 Z1445 92),Z4959,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2236 107),(R Z5749 u93 93),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2921 113),(R Z7261 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4299,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u24 Z1627 24),Z5045,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5865 u112 112),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3207 u94 94),(R Z7622 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨Z161,Z3555,Z161,Z161⟩,⟨Z1100,(R Z4694 u112 112),Z1100,Z1100⟩,⟨(R u109 Z1925 109),Z5374,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2676 u124 124),Z6420,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z336,Z3793,Z336,Z336⟩,⟨(R u24 Z1220 24),Z4866,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2082,(R Z5561 u112 112),Z2082,Z2082⟩,⟨Z2811,Z6798,Z2811,Z2811⟩⟩,⟨⟨(R Z589 u28 28),Z4068,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1521,Z4978,Z1521,Z1521⟩,⟨(R u43 Z2252 43),Z5767,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u90 Z2991 90),(R Z7453 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u90 Z926 90),Z4384,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1755,Z5204,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6000,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3250,(R Z7774 u94 94),Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3321,Z7818,(R u65 Z25 65)⟩,⟨Z986,(R (R Z4536 u93 93) u112 112),Z986,Z986⟩,⟨(R u107 Z1815 107),(R Z5266 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),Z6160,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z188,Z3637,Z188,Z188⟩,⟨(R u24 Z1156 24),Z4743,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u70 Z1988 70),(R Z5412 u124 124),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2734,(R Z6584 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z3854,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R u92 (R u90 Z1337 90) 92),Z4929,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨Z2176,(R Z5682 u112 112),Z2176,Z2176⟩,⟨Z2838,Z6865,Z2838,Z2838⟩⟩,⟨⟨Z767,(R Z4110 u124 124),Z767,Z767⟩,⟨Z1582,Z5012,Z1582,Z1582⟩,⟨(R u109 Z2322 109),Z5789,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7514,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3437,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u92 Z1023 92),(R Z4572 u112 112),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1859,Z5291,Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z6308,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3696,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1190,Z4782,Z1190,Z1190⟩,⟨Z2046,Z5467,Z2046,Z2046⟩,⟨Z2764,(R Z6626 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R Z483 u26 26),Z3881,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 Z1391 92),Z4946,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2222 43),(R Z5716 u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2872,(R Z7141 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4242 u124 124),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1608,Z5030,Z1608,Z1608⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5831 u112 112),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3176,(R Z7599 u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1065,Z4626,Z1065,Z1065⟩,⟨Z1885,(R Z5335 u112 112),Z1885,Z1885⟩,⟨Z2650,Z6374,Z2650,Z2650⟩⟩,⟨⟨Z321,Z3758,Z321,Z321⟩,⟨(R u24 Z1208 24),Z4839,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2064,(R Z5527 u112 112),Z2064,Z2064⟩,⟨Z2785,(R Z6739 u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u107 Z545 107),(R Z4030 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 (R u90 Z1453 90) 92),(R Z4963 u124 124),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u107 Z2240 107),Z5755,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,(R Z7286 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4326 u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1658 92),(R Z5049 u112 112),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u49 Z2495 49),(R Z5872 u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3211,(R Z7697 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z165,Z3572,Z165,Z165⟩,⟨(R u24 Z1108 24),(R Z4704 u112 112),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1943,(R Z5379 u124 124),Z1943,Z1943⟩,⟨(R Z2680 u124 124),Z6434,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z344,Z3800,Z344,Z344⟩,⟨(R u24 Z1224 24),Z4875,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2091,(R (R Z5578 u112 112) u124 124),Z2091,Z2091⟩,⟨Z2817,Z6810,Z2817,Z2817⟩⟩,⟨⟨(R Z613 u80 80),(R Z4080 u93 93),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1528,Z4996,Z1528,Z1528⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5771 u124 124),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u43 Z3005 43),(R Z7457 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z941,(R Z4404 u112 112),Z941,Z941⟩,⟨Z1770,(R Z5217 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2520 113),Z6016,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3260,(R Z7778 u94 94),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3328,Z7834,(R u65 Z29 65)⟩,⟨Z992,(R Z4552 u93 93),Z992,Z992⟩,⟨(R u107 Z1828 107),Z5270,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),Z6180,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z192,Z3653,Z192,Z192⟩,⟨Z1160,Z4747,Z1160,Z1160⟩,⟨Z1999,(R Z5420 u93 93),Z1999,Z1999⟩,⟨Z2748,(R Z6588 u94 94),Z2748,Z2748⟩⟩,⟨⟨(R u70 Z392 70),Z3861,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z4933,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨Z2202,(R (R Z5699 u112 112) u124 124),Z2202,Z2202⟩,⟨(R u24 Z2844 24),Z6872,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z775 u80 80),Z4120,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1586,(R Z5016 u112 112),Z1586,Z1586⟩,⟨(R u109 Z2326 109),Z5798,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3115 45),(R Z7533 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3460,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u92 Z1030 92),(R Z4578 u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1869,(R (R Z5304 u112 112) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2617 113),Z6332,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 Z289 70),Z3713,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1194,Z4792,Z1194,Z1194⟩,⟨Z2050,Z5471,Z2050,Z2050⟩,⟨Z2772,Z6658,Z2772,Z2772⟩⟩,⟨⟨(R u90 Z499 90),Z3885,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1397,Z4950,Z1397,Z1397⟩,⟨(R u107 Z2226 107),(R (R Z5727 u93 93) u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2880,Z7189,Z2880,Z2880⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4252,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1618,Z5035,Z1618,Z1618⟩,⟨(R u109 Z2363 109),(R Z5845 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3182 u64 64),(R Z7603 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1090 u93 93),(R Z4640 u124 124),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1889,Z5353,Z1889,Z1889⟩,⟨Z2660,Z6392,Z2660,Z2660⟩⟩,⟨⟨Z328,Z3762,Z328,Z328⟩,⟨(R u24 Z1212 24),(R Z4858 u93 93),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2068,(R Z5541 u93 93),Z2068,Z2068⟩,⟨Z2796,Z6779,Z2796,Z2796⟩⟩,⟨⟨(R u107 Z554 107),(R Z4040 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1468,(R Z4968 u93 93),Z1468,Z1468⟩,⟨(R u43 Z2244 43),Z5759,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2958,Z7406,Z2958,Z2958⟩⟩,⟨⟨(R Z905 u26 26),(R Z4352 u112 112),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5053,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),Z5972,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3235 u64 64),Z7708,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z173,Z3579,Z173,Z173⟩,⟨Z1128,Z4716,Z1128,Z1128⟩,⟨(R Z1965 u6 6),Z5386,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u49 Z2694 49),(R Z6448 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z349,Z3813,Z349,Z349⟩,⟨Z1254,(R Z4894 u112 112),Z1254,Z1254⟩,⟨(R Z2099 u112 112),(R (R Z5658 u93 93) u112 112),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2821,(R Z6817 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u45 Z634 45),Z4084,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u14 Z1539 14),Z5000,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u45 Z2307 45),(R Z5776 u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3037 107),Z7464,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z958,Z4474,Z958,Z958⟩,⟨Z1775,Z5229,Z1775,Z1775⟩,⟨(R u49 Z2524 49),Z6102,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3292,(R Z7783 u94 94),Z3292,Z3292⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36838 ok36838)
