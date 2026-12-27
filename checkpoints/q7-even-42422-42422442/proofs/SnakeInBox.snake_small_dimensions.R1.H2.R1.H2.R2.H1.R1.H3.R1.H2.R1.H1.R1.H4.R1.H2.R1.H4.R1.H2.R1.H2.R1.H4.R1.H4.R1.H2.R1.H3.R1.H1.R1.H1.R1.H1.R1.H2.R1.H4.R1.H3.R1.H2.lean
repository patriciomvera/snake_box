import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s42025 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 12617809956) (lf 90117)) (node (lf 8412490009117514285188) (lf 1144016568389681187) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6778626117) (lf 9298167911833444024360) (lf 6778626117) (lf 6778626117)) (node (lf 66528037642281) (lf 1310803) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 756683911430455428) (lf 3391835) (lf 1062957276816310340) (lf 756683911430455428)) (node (lf 97318390292621) (lf 92368640737296) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465229) (lf 105565599039546) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735783) (lf 882808890184990728) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44531361882121) (lf 774708755769425936) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213598867) (lf 9298275985030361579536) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728663) (lf 8265069186607118663734) (lf 1728663) (lf 1728663)) (node (lf 16980582645) (lf 8781587004781436207116) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 1008913530458210348) (lf 1269787) (lf 1269787)) (node (lf 106115557187757) (lf 8265096195010743402526) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709622460577) (lf 9371900858127027437632) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139548161054703836) (lf 1044926383753330726) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597587) (lf 3277107) (lf 12617826342) (lf 1597587)) (node (lf 57727649128485) (lf 1144021520621748288) (lf 57727649128485) (lf 57727649128485)) (node (lf 4765294601) (lf 138550008840236) (lf 4765294601) (lf 4765294601)) (node (lf 7315742795) (lf 116011631607876) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476885643) (lf 3260771) (lf 8560226106682844512324) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 8855211853688846254096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7584096337) (lf 139650862661696) (lf 7584096337) (lf 7584096337)) (node (lf 62129856913457) (lf 720654015100207116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114909770817679) (lf 1135014318145765392) (lf 114909770817679) (lf 114909770817679)) (node (lf 12684927125) (lf 774706002426953758) (lf 12684927125) (lf 12684927125)) (node (lf 679963) (lf 7600923351756606799930) (lf 679963) (lf 679963)) (node (lf 16712130803) (lf 846773496498749454) (lf 16712130803) (lf 16712130803))) (node (node (lf 1279072873453092876) (lf 15033172003) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 69823350956063) (lf 100066832859176) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990887) (lf 1144037459110920268) (lf 1990887) (lf 1990887)) (node (lf 1148555359906676926) (lf 104466222415934) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 8560145027595900534826) (lf 13221601413)) (node (lf 15637749925) (lf 1080980471888609364) (lf 15637749925) (lf 15637749925)) (node (lf 1053955576127045770) (lf 9150422824656682041388) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68726792478797) (lf 720654014831771656) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 774698310208405636) (lf 3506545) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124835161333661712) (lf 819734302119346192) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1745107) (lf 136353669906516) (lf 1745107) (lf 1745107)) (node (lf 132507057856721) (lf 6272631652368769122316) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7674638256168252850312) (lf 1134996726899245086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16577388711) (lf 6863008537417445982238) (lf 16577388711) (lf 16577388711)) (node (lf 1663131) (lf 9371873833230728282170) (lf 1663131) (lf 1663131)) (node (lf 206716307144808) (lf 1071944682177413140) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 8191210140627843104918) (lf 837769597188259894) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864796144299327646) (lf 8264961092519480180776) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7852564517) (lf 9371954912317672259668) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 1062977066146562152) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 104465416306736) (lf 13355835527)) (node (lf 1053936882281627786) (lf 1135043458626453624) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 61028331806735) (lf 9371954890327439704108) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590573) (lf 10738532360) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113810124955787) (lf 3416479) (lf 113810124955787) (lf 113810124955787)) (node (lf 1080969475564863632) (lf 9298023783451228373008) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9003002017000365523092) (lf 7822257256844736544822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867123) (lf 8707655913298387664908) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 253975) (lf 1080956277062393896) (lf 253975) (lf 253975)) (node (lf 11585104751532957843482) (lf 9371783745845017919518) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353237) (lf 927847081589702720) (lf 16980353237) (lf 16980353237)) (node (lf 16980598971) (lf 107762072190996) (lf 16980598971) (lf 16980598971))) (node (node (lf 352291) (lf 864793393975787578) (lf 352291) (lf 352291)) (node (lf 12953575585) (lf 8265006128515753967656) (lf 12953575585) (lf 12953575585)) (node (lf 7449927719) (lf 950356287525617672) (lf 7449927719) (lf 7449927719)) (node (lf 3375389) (lf 93469494558756) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 114360215797796) (lf 1138821)) (node (lf 1035927981128999074) (lf 107215269232704) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 116561454579844) (lf 9298275998224501112872) (lf 116561454579844) (lf 116561454579844)) (node (lf 136905372803303) (lf 1004399484933111844) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 92368641532038) (lf 3539291) (lf 1071971073140834384) (lf 92368641532038)) (node (lf 130303739125901) (lf 7822176171160722800656) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223439) (lf 123157785346106) (lf 6510223439) (lf 6510223439)) (node (lf 140203773452495) (lf 7231979435594699227144) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10035389073414974177288) (lf 9664225296) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1466517) (lf 6715371534432717832222) (lf 1466517) (lf 1466517)) (node (lf 2023575) (lf 8855392018564662329398) (lf 2023575) (lf 2023575)) (node (lf 139104664461525) (lf 8781713105571002810380) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 483355) (lf 13087719478) (lf 483355) (lf 483355)) (node (lf 139100906021037) (lf 9371900839435329765406) (lf 139100906021037) (lf 139100906021037)) (node (lf 1013431976714698912) (lf 9298239982621621616704) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9335178535360133824700) (lf 103365502828586) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 846773498377797674) (lf 4630585349)) (node (lf 11342766245) (lf 123158389325900) (lf 11342766245) (lf 11342766245)) (node (lf 7046995977) (lf 7600878308063751618604) (lf 7046995977) (lf 7046995977)) (node (lf 16040960235) (lf 1728700) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020005387) (lf 3211625) (lf 127556503011396) (lf 3020005387)) (node (lf 35737416605737) (lf 100065222246416) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353743) (lf 16107044940) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722499121) (lf 7674485122781442850828) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114908697043081) (lf 819744752982736926) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098981675118133396) (lf 9297933719155262193694) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 104576584825608356753915930) (lf 9150449853951027707962) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783987) (lf 936852086116188174) (lf 17114783987) (lf 17114783987))) (node (node (lf 156136825323532) (lf 16107044899) (lf 156136825323532) (lf 156136825323532)) (node (lf 69823216672799) (lf 113260972589096) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925283) (lf 1144050653250650188) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 129754989854828) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 107763548586026) (lf 7231862348606289805445)) (node (lf 128104984289417) (lf 1144030866671910996) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551710733) (lf 1080958476085723180) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 6124985639985762959368) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 97318390276241) (lf 9371765723749927010320) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 136354475212896) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587536) (lf 7010501415318493364236) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2039991) (lf 7822239229252087496734) (lf 2039991) (lf 2039991)) (node (lf 6510321749) (lf 9298113878533520130106) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933528) (lf 846767999343181844) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 106113677910161) (lf 864791188510081078) (lf 106113677910161) (lf 106113677910161)) (node (lf 1144019871287656606) (lf 7084387486198430908456) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15638241477) (lf 9298276022413756923988) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 15973220462) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3490127) (lf 127555160834096) (lf 1122313)) (node (lf 26941055131685) (lf 6346391609265000529936) (lf 26941055131685) (lf 26941055131685)) (node (lf 100948774286038799349235726) (lf 9372062976718496792620) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135039063399415980) (lf 8560027915313891016712) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 927820697673220230) (lf 3539325) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 32439284424723) (lf 1080943082922934288) (lf 32439284424723) (lf 32439284424723)) (node (lf 778263) (lf 9297996782744185028662) (lf 778263) (lf 778263)) (node (lf 68727597867093) (lf 882808890453426188) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691175943) (lf 1144021519011135528) (lf 3691175943) (lf 3691175943)) (node (lf 103916399583387) (lf 8855301933377975222302) (lf 103916399583387) (lf 103916399583387)) (node (lf 1040479) (lf 1116998268757835840) (lf 1040479) (lf 1040479)) (node (lf 16846315707) (lf 765702107344224292) (lf 16846315707) (lf 16846315707))) (node (node (lf 1400995) (lf 107214866579514) (lf 1400995) (lf 1400995)) (node (lf 106115557105825) (lf 9371810772940340330536) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638257863) (lf 1044951121154342920) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 7674638258362913259556) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 7674638259462424887334) (lf 1138823)) (node (lf 1384489) (lf 1008911880586788928) (lf 1384489) (lf 1384489)) (node (lf 647239) (lf 102266124582956) (lf 647239) (lf 647239)) (node (lf 136905372803241) (lf 1044957720103157796) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5033271307) (lf 3440993) (lf 15570796648) (lf 5033271307)) (node (lf 103915728511117) (lf 9297915697060171284496) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412305) (lf 139650460008506) (lf 53331750412305) (lf 53331750412305)) (node (lf 1144046262788374734) (lf 8560172030501967134728) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 79724190736521) (lf 864780748316999696) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443220147) (lf 8264898036627138740254) (lf 16443220147) (lf 16443220147)) (node (lf 16711950553) (lf 9150593966940080570422) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040563618513108) (lf 792721504877281294) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671579275) (lf 12885426211) (lf 10671579275) (lf 10671579275)) (node (lf 16980091053) (lf 9150666011339979096094) (lf 16980091053) (lf 16980091053)) (node (lf 876647) (lf 9372081002112122585152) (lf 876647) (lf 876647)) (node (lf 14093884496544902398014) (lf 936845490254381104) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 8707664936990316838954) (lf 2483200005)) (node (lf 128104984289447) (lf 139651063988300) (lf 128104984289447) (lf 128104984289447)) (node (lf 1477237857080344584) (lf 9150404810258172526636) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 16846282987) (lf 13154017348) (lf 16846282987) (lf 16846282987))) (node (node (lf 5167521805) (lf 3244397) (lf 127557308317776) (lf 5167521805)) (node (lf 62125695672337) (lf 116557896908816) (lf 62125695672337) (lf 62125695672337)) (node (lf 131956429430990) (lf 116562057658446) (lf 131956429430990) (lf 131956429430990)) (node (lf 13577312605488510795824) (lf 81373255860236) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 97317584773257) (lf 864780749256523806) (lf 97317584773257) (lf 97317584773257)) (node (lf 30239992635415) (lf 105563719991326) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056413) (lf 1008908577555447866) (lf 2056413) (lf 2056413)) (node (lf 16577781943) (lf 107761669537806) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613777399822) (lf 16643981379) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117051) (lf 136350717116456) (lf 140200686117051) (lf 140200686117051)) (node (lf 7315726437) (lf 9298113889528636407886) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 12751994942) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 855787295105073200) (lf 4764803079)) (node (lf 10994520700901422022666) (lf 1135030259721961507) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 59928551661581) (lf 8265069181109560524844) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 81372987424776) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 43432789794823) (lf 3449251) (lf 43432789794823) (lf 43432789794823)) (node (lf 132503030833297) (lf 8855274904083629555728) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308438262509879316) (lf 138554572243056) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1085498367650955440) (lf 6494019602851450667020) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 172037) (lf 878304193193394216) (lf 172037) (lf 172037)) (node (lf 1581225) (lf 9371765731446508404766) (lf 1581225) (lf 1581225)) (node (lf 6241820749) (lf 9298167921729048674362) (lf 6241820749) (lf 6241820749)) (node (lf 8389615723) (lf 96766955749396) (lf 8389615723) (lf 8389615723))) (node (node (lf 105563922088080) (lf 1008906383028650038) (lf 105563922088080) (lf 105563922088080)) (node (lf 21475369022) (lf 8264979106917989695528) (lf 21475369022) (lf 21475369022)) (node (lf 15906676901) (lf 9372063005305799114848) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 7674593222366639472676) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1140924421) (lf 3424597) (lf 12617924658) (lf 1140924421)) (node (lf 59926403964965) (lf 7084261372214724771856) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717199) (lf 12214435894) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574823) (lf 8560036922513145774088) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 11289920815357025861650) (lf 8855364976076177129488) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12618104422855913029654) (lf 7822284278442500816950) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 13724936101522781798484) (lf 1098981672567603212) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282224791) (lf 878304193461829676) (lf 12282224791) (lf 12282224791)) (node (lf 138001528610987) (lf 954849988058906654) (lf 138001528610987) (lf 138001528610987)) (node (lf 2089183) (lf 8855365002464456196160) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675347548) (lf 936838893184614436) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88255274378863047984037892) (lf 1008908582051905594) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 1134999473396219944) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 936825693877698572) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 846774597486788644) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 8560090982201348735014) (lf 1204363)) (node (lf 26940786663433) (lf 1116998271643877440) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503843527) (lf 116559775957036) (lf 15503843527) (lf 15503843527)) (node (lf 1117020816129425576) (lf 116011094638640) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476770955) (lf 3539297) (lf 15973449838) (lf 11476770955)) (node (lf 130304812884109) (lf 6862963493724590800912) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436448785) (lf 123158187999296) (lf 5436448785) (lf 5436448785)) (node (lf 62129856946281) (lf 114358336749576) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520417992841) (lf 954870333050617872) (lf 88520417992841) (lf 88520417992841)) (node (lf 2007229) (lf 9371702681051725103134) (lf 2007229) (lf 2007229)) (node (lf 1007709) (lf 9298276005921082507318) (lf 1007709) (lf 1007709)) (node (lf 8121147447) (lf 1071944681774759950) (lf 8121147447) (lf 8121147447))) (node (node (lf 837756402512576650) (lf 13826023502) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244511) (lf 9372062969021915398174) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990885) (lf 1117009263874179148) (lf 1990885) (lf 1990885)) (node (lf 140204578889919) (lf 11812470832) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 1044938479052324906) (lf 11074084997)) (node (lf 11879653541) (lf 1008922871206674499) (lf 11879653541) (lf 11879653541)) (node (lf 7181279307) (lf 7600896322462261133356) (lf 7181279307) (lf 7181279307)) (node (lf 15772246187) (lf 6493884492663606050824) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743115) (lf 3342703) (lf 130857722298476) (lf 95117487743115)) (node (lf 62126769446929) (lf 138548129792016) (lf 62126769446929) (lf 62126769446929)) (node (lf 696403) (lf 138552290541646) (lf 696403) (lf 696403)) (node (lf 132507192107185) (lf 103364831576076) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6493974569610265067656) (lf 927831144039825438) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12282388647) (lf 131951999451166) (lf 12282388647) (lf 12282388647)) (node (lf 1728715) (lf 1144016568389828666) (lf 1728715) (lf 1728715)) (node (lf 1693419988264583272) (lf 792721505279934484) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88521357582479) (lf 17046683683) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911309471) (lf 7084369471799921393704) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852630117) (lf 9372026966613175435342) (lf 7852630117) (lf 7852630117)) (node (lf 3514795) (lf 1044949473497514064) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3440973) (lf 1062952877964492848) (lf 11208302727)) (node (lf 102815948431499) (lf 1144037463741677664) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114947084) (lf 9371900847131911159852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 855771899257929736) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113809185431691) (lf 3187075) (lf 113809185431691) (lf 113809185431691)) (node (lf 132504104607889) (lf 864770298393133072) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002018649834406084) (lf 139654889193596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 8707628891700623392780) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 1008898686447255592) (lf 14295408773) (lf 14295408773)) (node (lf 136352328237224) (lf 8264979101420431556638) (lf 136352328237224) (lf 136352328237224)) (node (lf 761933) (lf 9372026955618059157562) (lf 761933) (lf 761933)) (node (lf 8523833403) (lf 12617678868) (lf 8523833403) (lf 8523833403))) (node (node (lf 1008911880453079184) (lf 1116992771199623222) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953575613) (lf 9371783751342576058408) (lf 12953575613) (lf 12953575613)) (node (lf 9003074085041038983332) (lf 9372081028500401651824) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424537) (lf 6567806592340562624548) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2751602697) (lf 3359063) (lf 1098982775300456510) (lf 2751602697)) (node (lf 59926672416781) (lf 8855148803294062952464) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297806) (lf 131953610063926) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503584177088541573222) (lf 8560081958509419560968) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 26939175854089) (lf 107213658325027) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308953267) (lf 9298167898639304491024) (lf 16308953267) (lf 16308953267)) (node (lf 2023641) (lf 1008906378532192310) (lf 2023641) (lf 2023641)) (node (lf 16980549875) (lf 104463000387596) (lf 16980549875) (lf 16980549875))) (node (node (lf 18790662164) (lf 107213927055404) (lf 18790662164) (lf 18790662164)) (node (lf 9224227824150619963546) (lf 1144001175227039774) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457348688) (lf 8265096213702441074752) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347548) (lf 11007164452) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 95119098552453) (lf 1080966172667043898) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 9298113868637915480104) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 12617777235) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 936852087592583204) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 8707718976887310499876) (lf 90119)) (node (lf 1368103) (lf 1144016568389754938) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 9371954888128416448552) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584161833) (lf 1310815) (lf 7584161833) (lf 7584161833))) (node (node (lf 79174032212100) (lf 3440987) (lf 13154877508) (lf 79174032212100)) (node (lf 130304007577771) (lf 6715371526736136437776) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412365) (lf 12482871354) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058063) (lf 936852085713534984) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44533509398541) (lf 878296495001272336) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929061901273685835922) (lf 9372062961325334003728) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023647) (lf 9150512902146787754038) (lf 2023647) (lf 2023647)) (node (lf 136905641205973) (lf 114358605185036) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 253979) (lf 12214255651) (lf 253979) (lf 253979)) (node (lf 139101174472891) (lf 8855392005370522796062) (lf 139101174472891) (lf 139101174472891)) (node (lf 1013431976714764496) (lf 8855446067257749012544) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1139548161054703804) (lf 1062940782262845478) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 7158066364012550996100) (lf 3309875) (lf 8560226090190170095654) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 113262784528460) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047012361) (lf 139649520484396) (lf 7047012361) (lf 7047012361)) (node (lf 7315742763) (lf 114361826435152) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3309923) (lf 8707800059272789360708) (lf 13624500363)) (node (lf 8707709974640019669132) (lf 9150359758868735950864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223377) (lf 13825065036) (lf 6510223377) (lf 6510223377)) (node (lf 62129856716849) (lf 6493893502061884063756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114910844559503) (lf 1144021517400522768) (lf 114910844559503) (lf 114910844559503)) (node (lf 16443220133) (lf 8264916051025648255006) (lf 16443220133) (lf 16443220133)) (node (lf 1007691) (lf 7822284280641524072506) (lf 1007691) (lf 1007691)) (node (lf 17114800375) (lf 7674638246268285353998) (lf 17114800375) (lf 17114800375))) (node (node (lf 156136825372692) (lf 15033720928) (lf 156136825372692) (lf 156136825372692)) (node (lf 34638576148511) (lf 102265856147496) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892547) (lf 1135039055815114828) (lf 1892547) (lf 1892547)) (node (lf 1148553160883421374) (lf 107764757299268) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 8707718980185845383210) (lf 11074183301)) (node (lf 128104447385737) (lf 1117009268907638868) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388921869) (lf 9371783753541599313964) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727060930661) (lf 6493893499862860808200) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 94567664820362) (lf 3178869) (lf 94567664820362) (lf 94567664820362)) (node (lf 11216124835161333628944) (lf 8264961079325340647440) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1728707) (lf 138552693194836) (lf 1728707) (lf 1728707)) (node (lf 132507057856689) (lf 6493992581253686394892) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7674638256168252833928) (lf 1135014319085289502) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653868811560468630) (lf 7084369466302363254814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056347) (lf 8265096210403906191418) (lf 2056347) (lf 2056347)) (node (lf 16712130793) (lf 1098966279941685268) (lf 16712130793) (lf 16712130793))) (node (node (lf 8191210140627843104910) (lf 878304194132918326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1144019871287689398) (lf 9150404808059149271080) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6778560549) (lf 9150666041026793046100) (lf 6778560549) (lf 6778560549)) (node (lf 3162383) (lf 1071984265401319528) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 107763951239216) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 1144050657881211000) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028197556239) (lf 9150666019036560490540) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135039063399416036) (lf 6125057697579801018376) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 113810124955783) (lf 3441021) (lf 113810124955783) (lf 113810124955783)) (node (lf 1080969475564830864) (lf 9371810759746200797200) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 680007) (lf 8264979114614571089974) (lf 680007) (lf 680007)) (node (lf 66528306159701) (lf 96766418878476) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 188423) (lf 1080971124227833896) (lf 188423) (lf 188423)) (node (lf 11585104749883086422042) (lf 864777994974527518) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 138553499295956) (lf 954868679756578880) (lf 138553499295956) (lf 138553499295956)) (node (lf 17114816755) (lf 127553281785876) (lf 17114816755) (lf 17114816755))) (node (node (lf 417827) (lf 878307492936286266) (lf 417827) (lf 417827)) (node (lf 106115691323553) (lf 8855301938875533361192) (lf 106115691323553) (lf 106115691323553)) (node (lf 6912794663) (lf 1004399483054063624) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 6567833613938326896676) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 127554355527716) (lf 1204357)) (node (lf 1035920284480454790) (lf 927847087293972544) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125357547602052) (lf 9372062974519473537064) (lf 125357547602052) (lf 125357547602052)) (node (lf 132506789404841) (lf 116011094540324) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92368641532036) (lf 3318163) (lf 13960183888) (lf 92368641532036)) (node (lf 103915728511141) (lf 8264898028930557345808) (lf 103915728511141) (lf 103915728511141)) (node (lf 7583965263) (lf 131953878499386) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762366017742) (lf 8560145008904202862600) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10035389090457605750796) (lf 13087408144) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 2007219) (lf 6862945487022662680606) (lf 2007219) (lf 2007219)) (node (lf 9076798002143725928598) (lf 9150539923744552026166) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549861) (lf 129751768203276) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080595987) (lf 12483584058) (lf 2080595987) (lf 2080595987)) (node (lf 12953559213) (lf 8855446048566051340318) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976446263456) (lf 9372026958916594040896) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1139544861982818492) (lf 1062942981286101034) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 8707655929791062081578) (lf 1409392645)) (node (lf 92919941079177) (lf 131954482479180) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047094281) (lf 7822239236948668891180) (lf 7047094281) (lf 7047094281)) (node (lf 16846266603) (lf 1540191) (lf 16846266603) (lf 16846266603))) (node (node (lf 5167489035) (lf 3342697) (lf 8781713136357328388164) (lf 5167489035)) (node (lf 26941055115281) (lf 102264245534736) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085573265) (lf 16643981388) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992464) (lf 78074720927756) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 97317584773261) (lf 878301993499017246) (lf 97317584773261) (lf 97317584773261)) (node (lf 1499191) (lf 9371720695450234617886) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 9298023806540972556346) (lf 1827037) (lf 1827037)) (node (lf 16577880247) (lf 1044938477173276686) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302559) (lf 16107044931) (lf 1302559) (lf 1302559)) (node (lf 11732696719070832541726) (lf 116559507521576) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1990851) (lf 1144052852273938508) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 134153036365940) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3375433) (lf 127554758180906) (lf 1105927)) (node (lf 15637749897) (lf 1080987066810892384) (lf 15637749897) (lf 15637749897)) (node (lf 59928820162629) (lf 1116987273641558060) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429645) (lf 6493920521460625080328) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 43431850270731) (lf 3375481) (lf 43431850270731) (lf 43431850270731)) (node (lf 132503030833321) (lf 7084387473004291375120) (lf 132503030833321) (lf 132503030833321)) (node (lf 64327135043605) (lf 138553498501216) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587504) (lf 8707601870102859120652) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1220629) (lf 819747502097350696) (lf 1220629) (lf 1220629)) (node (lf 12953510057) (lf 8264961087021922041886) (lf 12953510057) (lf 12953510057)) (node (lf 6510321741) (lf 9371900854828492554298) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 846770198366470164) (lf 2056315) (lf 2056315))) (node (node (lf 123705863954577) (lf 878307492667850806) (lf 123705863954577) (lf 123705863954577)) (node (lf 1581121) (lf 837761894768394280) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 9372081013107238862932) (lf 15638241445) (lf 15638241445)) (node (lf 3408145) (lf 16375873652) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1140924423) (lf 3539279) (lf 129754184122416) (lf 1140924423)) (node (lf 26941055131661) (lf 86871082516496) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465358) (lf 9372080991117006307372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413930598572) (lf 90169080578056) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 927828394321764490) (lf 3359103) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 63225878470707) (lf 1116971880478769168) (lf 63225878470707) (lf 63225878470707)) (node (lf 974919) (lf 9371783759039157452854) (lf 974919) (lf 974919)) (node (lf 66528306045013) (lf 936852085981970444) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671546515) (lf 11544059948) (lf 10671546515) (lf 10671546515)) (node (lf 138001394393259) (lf 9150449838557864919070) (lf 138001394393259) (lf 138001394393259)) (node (lf 778271) (lf 1135012667535753280) (lf 778271) (lf 778271)) (node (lf 16846250171) (lf 792723705108496420) (lf 16846250171) (lf 16846250171))) (node (node (lf 1466531) (lf 954865381221548067) (lf 1466531) (lf 1466531)) (node (lf 12953460897) (lf 1008898681950797864) (lf 12953460897) (lf 12953460897)) (node (lf 15638257831) (lf 1044957718224109576) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 8560081973902582349860) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 8560081975002093977638) (lf 1204359)) (node (lf 26940786663461) (lf 1008913531800387648) (lf 26940786663461) (lf 26940786663461)) (node (lf 843847) (lf 105564659515436) (lf 843847) (lf 843847)) (node (lf 1117024664621465828) (lf 1004399485067329574) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2885804043) (lf 3473761) (lf 1071986466303623276) (lf 2885804043)) (node (lf 130304812916909) (lf 9371702673355143708688) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843434513) (lf 12885524544) (lf 62127843434513) (lf 62127843434513)) (node (lf 1144046262788341966) (lf 107761266884616) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 88520417992845) (lf 864770297789153296) (lf 88520417992845) (lf 88520417992845)) (node (lf 16443138213) (lf 8855193846986918133790) (lf 16443138213) (lf 16443138213)) (node (lf 136354476007636) (lf 9298167919530025418806) (lf 136354476007636) (lf 136354476007636)) (node (lf 2023543) (lf 103364831592462) (lf 2023543) (lf 2023543))) (node (node (lf 12550660251) (lf 12886237248) (lf 12550660251) (lf 12550660251)) (node (lf 1135012671898730668) (lf 9298239963929923944478) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 106994141370981130044981282) (lf 1008919572671742028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544365527102) (lf 1044931881311469616) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 855787294702420010) (lf 4630814725)) (node (lf 11342766217) (lf 954876383787122766) (lf 11342766217) (lf 11342766217)) (node (lf 1477237857751449608) (lf 9297978762848117375020) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16040943819) (lf 15972810835) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217707533) (lf 3309933) (lf 129756331606096) (lf 42334217707533)) (node (lf 35737416572945) (lf 123154966773776) (lf 35737416572945) (lf 35737416572945)) (node (lf 123159329751184) (lf 123159127523406) (lf 123159329751184) (lf 123159329751184)) (node (lf 13577312605488242360368) (lf 738678309214519308) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 114909770817673) (lf 864777994370547742) (lf 114909770817673) (lf 114909770817673)) (node (lf 11437512784544503578646) (lf 10603823134) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810587) (lf 1080966172667117626) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363702) (lf 130851414065166) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10551960982613777367054) (lf 16644595832) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691372703) (lf 138549740404776) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852597349) (lf 9371900865823608832078) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 936856485370658884) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3539273) (lf 882808892869345328) (lf 2617368583)) (node (lf 10994736881380184383522) (lf 1135030259721961539) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100344827939109294114947140) (lf 8265096202707324796972) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824881924623227781164) (lf 738678308946083848) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 9961376916589078724614) (lf 3473785) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 106114751733905) (lf 9150422809263519252496) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308434414017740820) (lf 139654083887216) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085497268139327664) (lf 6567806579146423091212) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 696341) (lf 107213658619944) (lf 696341) (lf 696341)) (node (lf 2040001) (lf 7084387480700872769566) (lf 2040001) (lf 2040001)) (node (lf 8389369941) (lf 9371954898024021098554) (lf 8389369941) (lf 8389369941)) (node (lf 8389615675) (lf 855787293226024980) (lf 8389615675) (lf 8389615675))) (node (node (lf 123156108132496) (lf 1008913531129298998) (lf 123156108132496) (lf 123156108132496)) (node (lf 175926223028272) (lf 8855274917277769089064) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547845) (lf 9372081019704308629600) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 8560036937906308562980) (lf 3522833) (lf 3522833)))) (node (node (node (lf 73733) (lf 3473749) (lf 882809993186279486) (lf 73733)) (node (lf 59926403964941) (lf 711647911062257680) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532684431) (lf 113261912113206) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574799) (lf 91268592222216) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9346855575561) (lf 3473791) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031319406406267060242) (lf 9298113855443775946768) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1777875) (lf 9150449851752004452406) (lf 1777875) (lf 1777875)) (node (lf 139104933028083) (lf 12617613324) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 819742003734659206) (lf 94563100622883) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010609527555859234970) (lf 1008893184392658974) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826975) (lf 9150512907644345892928) (lf 1826975) (lf 1826975)) (node (lf 1711436586065756268) (lf 1044925284241702948) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10773348921001831055364) (lf 1008913531397734458) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 581699) (lf 8265096200508301541416) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 1062926485121818636) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 8707664933691781955620) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335435) (lf 3162419) (lf 855787294433984550) (lf 1335435)) (node (lf 57727649128487) (lf 1116999922857476160) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893165191) (lf 123156845821996) (lf 13893165191) (lf 13893165191)) (node (lf 1117024664621465768) (lf 1044957720908464176) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13624254603) (lf 3162467) (lf 16376103028) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 774698305845559312) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192781) (lf 131954281152576) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 127552476479496) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97316511015049) (lf 1008895936393117712) (lf 97316511015049) (lf 97316511015049)) (node (lf 1351829) (lf 94568603549726) (lf 1351829) (lf 1351829)) (node (lf 761883) (lf 9372062982216054931510) (lf 761883) (lf 761883)) (node (lf 8523800691) (lf 10738581518) (lf 8523800691) (lf 8523800691))) (node (node (lf 1812111373) (lf 14227767331) (lf 1812111373) (lf 1812111373)) (node (lf 69823350956091) (lf 9372080983420424912926) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876163) (lf 1080987063388209228) (lf 1876163) (lf 1876163)) (node (lf 140204578824383) (lf 103366039699506) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 1062952877561839658) (lf 13221568645)) (node (lf 97318121808009) (lf 1008922877850550356) (lf 97318121808009) (lf 97318121808009)) (node (lf 5167996939) (lf 7822257251347178405932) (lf 5167996939) (lf 5167996939)) (node (lf 1941613) (lf 846753704886501384) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743109) (lf 3408241) (lf 95117487743109) (lf 95117487743109)) (node (lf 11215908654132547092496) (lf 139647641436176) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 680003) (lf 139651802185806) (lf 680003) (lf 680003)) (node (lf 132507192074449) (lf 936836692819181580) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7674566190327676371080) (lf 954870333990141982) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819292327) (lf 136350046027806) (lf 12819292327) (lf 12819292327)) (node (lf 2056403) (lf 7822347331036307374138) (lf 2056403) (lf 2056403)) (node (lf 206716307161204) (lf 103364831641620) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 105014166282391) (lf 17046986878) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866551) (lf 819747496258879528) (lf 140200551866551) (lf 140200551866551)) (node (lf 7315693637) (lf 9372062995410194464846) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 1062963872007028816) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3457357) (lf 1071960077219250224) (lf 13355786375)) (node (lf 129205167038635) (lf 1117024662070427760) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939107644646129676) (lf 8855446056262632734764) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091621) (lf 936836692550746120) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87420906365063) (lf 3219847) (lf 87420906365063) (lf 87420906365063)) (node (lf 864788446778294416) (lf 8265006115321614434320) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8117540287063797563540) (lf 7084387493895012302902) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 93467883945996) (lf 16577880243) (lf 16577880243))) (node (node (lf 116558232961156) (lf 1008898681950724136) (lf 116558232961156) (lf 116558232961156)) (node (lf 1531963) (lf 8855274911780210950174) (lf 1531963) (lf 1531963)) (node (lf 1024093) (lf 9298276008120105762874) (lf 1024093) (lf 1024093)) (node (lf 17114833147) (lf 104463537258516) (lf 17114833147) (lf 17114833147))) (node (node (lf 123158188531856) (lf 1116999922186387510) (lf 123158188531856) (lf 123158188531856)) (node (lf 106115691421873) (lf 864783492532666408) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449944167) (lf 630578720192692232) (lf 7449944167) (lf 7449944167)) (node (lf 3473689) (lf 846770199440212004) (lf 3473689) (lf 3473689)))) (node (node (node (lf 335881) (lf 3424599) (lf 12752224318) (lf 335881)) (node (lf 59926403915789) (lf 9150296708473952649232) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125265038) (lf 136351656640566) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503521126143666995278) (lf 96766150443016) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 44531361898505) (lf 1597475) (lf 44531361898505) (lf 44531361898505)) (node (lf 12550824083) (lf 9371954874934276915216) (lf 12550824083) (lf 12550824083)) (node (lf 1777815) (lf 1116992771199696950) (lf 1777815) (lf 1777815)) (node (lf 16443662549) (lf 7674728317161321299980) (lf 16443662549) (lf 16443662549))) (node (node (lf 153933104447496) (lf 954857689941966892) (lf 153933104447496) (lf 153933104447496)) (node (lf 9224218816401005428890) (lf 7822347315643144585246) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 193520556818524) (lf 8855392024062220468288) (lf 193520556818524) (lf 193520556818524)) (node (lf 1711436585663037532) (lf 792724804620124198) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 15369314469) (lf 1080971125435793466) (lf 15369314469) (lf 15369314469)) (node (lf 1663171) (lf 9371900844932887904296) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 104464342736958) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195173) (lf 1044938478649671716) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 8560172045895129923620) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 1144021520219095098) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125908377182341) (lf 9298239969427482083368) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032745) (lf 1826976) (lf 8121032745) (lf 8121032745))) (node (node (lf 756683911430455428) (lf 3473755) (lf 1044949475376562256) (lf 756683911430455428)) (node (lf 95119232770189) (lf 6862945479326081286160) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 113262180548666) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735759) (lf 1044938476770623496) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44533509398537) (lf 9663963152) (lf 44533509398537) (lf 44533509398537)) (node (lf 1548467) (lf 9372080975723843518480) (lf 1548467) (lf 1548467)) (node (lf 2023623) (lf 9371873831031705026614) (lf 2023623) (lf 2023623)) (node (lf 16712114405) (lf 8707908114877520871436) (lf 16712114405) (lf 16712114405))) (node (node (lf 221203) (lf 12215148598) (lf 221203) (lf 221203)) (node (lf 12685107373) (lf 9150539910550412492830) (lf 12685107373) (lf 12685107373)) (node (lf 8302034753247350751392) (lf 9371954901322555981888) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1139548161054572732) (lf 11141382182) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 872488965) (lf 3326259) (lf 127554489745446) (lf 872488965)) (node (lf 57727649128457) (lf 116559171977292) (lf 57727649128457) (lf 57727649128457)) (node (lf 7047094341) (lf 6863008545114027376684) (lf 7047094341) (lf 7047094341)) (node (lf 7449960523) (lf 127557510332520) (lf 7449960523) (lf 7449960523))) (node (node (lf 1155085) (lf 3342691) (lf 114362363281476) (lf 1155085)) (node (lf 8707709976289488437388) (lf 9297933711458680799248) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965201) (lf 14227767372) (lf 7583965201) (lf 7583965201)) (node (lf 62129722695761) (lf 846754804666581004) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520417976457) (lf 756694358199435294) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443220117) (lf 8855211861385427648542) (lf 16443220117) (lf 16443220117)) (node (lf 614427) (lf 8265006138411358617658) (lf 614427) (lf 614427)) (node (lf 16712130791) (lf 855787292823371790) (lf 16712130791) (lf 16712130791))) (node (node (lf 156136825372684) (lf 15033172035) (lf 156136825372684) (lf 156136825372684)) (node (lf 69823216705591) (lf 105564391079976) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990891) (lf 1144046255204073548) (lf 1990891) (lf 1990891)) (node (lf 9408965512754617893054) (lf 114361827065936) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 104465013653546) (lf 13221666949)) (node (lf 11879653513) (lf 1135023665269669972) (lf 11879653513) (lf 11879653513)) (node (lf 59928551710789) (lf 927836086473424940) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 846754804398145544) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 94567463469188) (lf 3228021) (lf 94567463469188) (lf 94567463469188)) (node (lf 91882494649641645356941328) (lf 9150404794865009737744) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1990867) (lf 139652204838996) (lf 1990867) (lf 1990867)) (node (lf 132507057660081) (lf 6567779557548658819084) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422724115) (lf 1144021518340046878) (lf 3422724115) (lf 3422724115)) (node (lf 1581239) (lf 819741998700740638) (lf 1581239) (lf 1581239)) (node (lf 9224371956932425629850) (lf 8855392020763685584954) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712114409) (lf 10738630676) (lf 16712114409) (lf 16712114409))) (node (node (lf 8191210140627843072142) (lf 864791188308672547) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9371810785588751548574) (lf 9297978760649094119464) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15906709733) (lf 9298239993616737894484) (lf 15906709733) (lf 15906709733)) (node (lf 3293455) (lf 15570567272) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 8560226095687728234544) (lf 13356032135)) (node (lf 1053944578863022218) (lf 1144052856904466556) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028197523471) (lf 9372026947921477763116) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167084) (lf 6493992579054663139336) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 711647915559436422) (lf 3473789) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8855301943827363070096) (lf 927820693310636048) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 974931) (lf 8855274924974350483510) (lf 974931) (lf 974931)) (node (lf 68727329415253) (lf 846774595876175884) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 450583) (lf 1116985077504344104) (lf 450583) (lf 450583)) (node (lf 94905178124557991190806554) (lf 7600923336363444011038) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 794719) (lf 1008911876090331200) (lf 794719) (lf 794719)) (node (lf 17114816747) (lf 130851816718356) (lf 17114816747) (lf 17114816747))) (node (node (lf 1351843) (lf 102259682132003) (lf 1351843) (lf 1351843)) (node (lf 12953559217) (lf 9150449844055423057960) (lf 12953559217) (lf 12953559217)) (node (lf 16040927463) (lf 116011094310920) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 846773497975144484) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 846770199574429734) (lf 1335429)) (node (lf 8486322021408760414342) (lf 954868685058244672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026937276495052932) (lf 9372080988917983051816) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803301) (lf 1004407181514620964) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1006739467) (lf 3375457) (lf 1062977068025610344) (lf 1006739467)) (node (lf 97318390243469) (lf 8855193839290336739344) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465169) (lf 136351925076026) (lf 5436465169) (lf 5436465169)) (node (lf 1144046262788374758) (lf 104462731952136) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10035389090457605750792) (lf 878301992559493136) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12685041829) (lf 7084306415907579953182) (lf 12685041829) (lf 12685041829)) (node (lf 15101272277) (lf 9298113876334496874550) (lf 15101272277) (lf 15101272277)) (node (lf 16980549845) (lf 134149814779916) (lf 16980549845) (lf 16980549845))) (node (node (lf 3959676955) (lf 12482797626) (lf 3959676955) (lf 3959676955)) (node (lf 16980123837) (lf 9298167906335885885470) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 9298276011418640646208) (lf 843877) (lf 843877)) (node (lf 2089087) (lf 11409817642) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 96768432144426) (lf 2483134469)) (node (lf 128104447402149) (lf 136352529055820) (lf 128104447402149) (lf 128104447402149)) (node (lf 1477237857751449668) (lf 8264961094718503436332) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 15906726091) (lf 1827004) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140957189) (lf 3178861) (lf 129755526299716) (lf 1140957189)) (node (lf 35737416605713) (lf 105562780467216) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178595473) (lf 16912449612) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510992432) (lf 846758103201513484) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 114909770817677) (lf 878304192522305566) (lf 114909770817677) (lf 114909770817677)) (node (lf 34638307680295) (lf 100066161770526) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810643) (lf 9371810782835944980538) (lf 1810643) (lf 1810643)) (node (lf 17114783975) (lf 12617629710) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960965571011592206) (lf 16107724912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691405495) (lf 123156577386536) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990819) (lf 8855392031758801862734) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 1540256) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 3408201) (lf 134151828045866) (lf 1006706695)) (node (lf 8560081976655523119240) (lf 1080987068958376032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535388872717) (lf 1144008871808434220) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 6567707497755597504520) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43432789811215) (lf 3408249) (lf 43432789811215) (lf 43432789811215)) (node (lf 106114751766673) (lf 837748700628860944) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308438262509879364) (lf 139653010145376) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8892402629997261095088) (lf 90169349013516) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 172051) (lf 878301994170105896) (lf 172051) (lf 172051)) (node (lf 16711688375) (lf 9150404802561591132190) (lf 16711688375) (lf 16711688375)) (node (lf 8389402717) (lf 8855446063959214129210) (lf 8389402717) (lf 8389402717)) (node (lf 8523849851) (lf 93468420816916) (lf 8523849851) (lf 8523849851))) (node (node (lf 123708011454623) (lf 107214598144054) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926223028272) (lf 7600896320263237877800) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443613413) (lf 9372026976508780085344) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 6494001601647080685604) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2751537159) (lf 3375445) (lf 134152230699056) (lf 2751537159)) (node (lf 59926672416811) (lf 6715326490739862650896) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929432590) (lf 102266795671606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399366828) (lf 6494001586253917896712) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 927828394321764486) (lf 3383707) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11289668611578869858322) (lf 1134986279256686608) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 581655) (lf 864791189114060854) (lf 581655) (lf 581655)) (node (lf 13724936103172250681444) (lf 1044938477039058956) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159251) (lf 13087637548) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276715) (lf 9298023791147809767454) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843423) (lf 1144019866924712000) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 103365100175396) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 954865381221621818) (lf 1351717) (lf 1351717)) (node (lf 869299194305052832) (lf 1080956277062467624) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16577847527) (lf 116011094343692) (lf 16577847527) (lf 16577847527)) (node (lf 3359007) (lf 8707655926492527198244) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 96768163708966) (lf 1335431)) (node (lf 22542605918217) (lf 1080969474624847936) (lf 22542605918217) (lf 22542605918217)) (node (lf 581639) (lf 11543347244) (lf 581639) (lf 581639)) (node (lf 9150666052579048063144) (lf 1044957720237375526) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9597722763) (lf 3490145) (lf 1099008064067895404) (lf 9597722763)) (node (lf 130304007577741) (lf 94567664025616) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223437) (lf 113262583201856) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983758) (lf 8560226073697495678984) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 97316511015053) (lf 878307490117713936) (lf 97316511015053) (lf 97316511015053)) (node (lf 1548453) (lf 9150341752166807830558) (lf 1548453) (lf 1548453)) (node (lf 778333) (lf 9371954895824997842998) (lf 778333) (lf 778333)) (node (lf 8523817079) (lf 936836692953399310) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550627475) (lf 13087801408) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 9372026940224896368670) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1080977167783411788) (lf 1892581) (lf 1892581)) (node (lf 14093884494345342271550) (lf 1062946279820984368) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9463472261) (lf 3162431) (lf 882808892466692138) (lf 9463472261)) (node (lf 15637749927) (lf 1008919579315667022) (lf 15637749927) (lf 15637749927)) (node (lf 1477237857751433224) (lf 9371765739143089799212) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16040943787) (lf 5239505895649074839560) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167751181) (lf 3342701) (lf 130855843250256) (lf 5167751181)) (node (lf 62126769446953) (lf 131951059927056) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670224) (lf 131955220676686) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192107241) (lf 765699906978791436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114910844559497) (lf 89620801486878) (lf 114910844559497) (lf 114910844559497)) (node (lf 11437512780695877238806) (lf 116558836432926) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827019) (lf 1116994970222952506) (lf 1827019) (lf 1827019)) (node (lf 2039929) (lf 738678309751390228) (lf 2039929) (lf 2039929))) (node (node (lf 88521357615247) (lf 16912769148) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200686117047) (lf 139649252048936) (lf 140200686117047) (lf 140200686117047)) (node (lf 7047258181) (lf 8855446074954330406990) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 1062957274937262148) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3375437) (lf 936852088397889584) (lf 9597689991)) (node (lf 10994736873683535806474) (lf 1135030264486920288) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344237589254090412032012) (lf 8855392013067104190508) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091627) (lf 792721504474628104) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961593089371192508422) (lf 3506553) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 132504104607913) (lf 9297996761853464100880) (lf 132504104607913) (lf 132504104607913)) (node (lf 134704738771141) (lf 138555109113976) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679219) (lf 846770197829599244) (lf 7852679219) (lf 7852679219))) (node (node (lf 5704425477) (lf 954870334661230632) (lf 5704425477) (lf 5704425477)) (node (lf 2039977) (lf 837756397210255390) (lf 2039977) (lf 2039977)) (node (lf 761941) (lf 9150666026733141884986) (lf 761941) (lf 761941)) (node (lf 8523833459) (lf 1044938477575929876) (lf 8523833459) (lf 8523833459))) (node (node (lf 123158188531870) (lf 1080971125167358006) (lf 123158188531870) (lf 123158188531870)) (node (lf 175926223028272) (lf 9150422822457658785832) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547813) (lf 9298276037806919712880) (lf 16443547813) (lf 16443547813)) (node (lf 3375385) (lf 91270471270436) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2751602697) (lf 3490133) (lf 1044939579771912254) (lf 2751602697)) (node (lf 26941055082509) (lf 7600770206279531741200) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 116560447045686) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438324303) (lf 846770197561163784) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 26939175854093) (lf 3506559) (lf 26939175854093) (lf 26939175854093)) (node (lf 12550856883) (lf 8855446040869469945872) (lf 12550856883) (lf 12550856883)) (node (lf 1827033) (lf 9298023804341949300790) (lf 1827033) (lf 1827033)) (node (lf 16712114419) (lf 7231979437793722482700) (lf 16712114419) (lf 16712114419))) (node (node (lf 1543675913) (lf 94568939356204) (lf 1543675913) (lf 1543675913)) (node (lf 9224227824150620029098) (lf 1116979577060163614) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 9298086860234290741312) (lf 1843297) (lf 1843297)) (node (lf 1711436586065756252) (lf 1062939682751217700) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10773348923200854310916) (lf 1080966172666970147) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 614467) (lf 8855392010868080934952) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 9395920908) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 97867541135396) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597579) (lf 3195187) (lf 1044938478783889446) (lf 1597579)) (node (lf 57727112241161) (lf 1135012670153392192) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035941177349128326) (lf 131952938975276) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621449384) (lf 1004407182454145074) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 11476787339) (lf 3195235) (lf 8560172060188781084734) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 7822194185559232315408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395921) (lf 136352327729216) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946225) (lf 129751499767816) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114908697059465) (lf 1080971122617221136) (lf 114908697059465) (lf 114908697059465)) (node (lf 2007205) (lf 6715389548831227346974) (lf 2007205) (lf 2007205)) (node (lf 680011) (lf 9372080996614564446262) (lf 680011) (lf 680011)) (node (lf 8523800679) (lf 846766899428884494) (lf 8523800679) (lf 8523800679))) (node (node (lf 6241296397) (lf 14227767363) (lf 6241296397) (lf 6241296397)) (node (lf 35738356211743) (lf 94569274638376) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876131) (lf 1117015860944044108) (lf 1876131) (lf 1876131)) (node (lf 1148555360443678942) (lf 1062947379332612146) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 1098981674580869162) (lf 10000375941)) (node (lf 128104984289445) (lf 1080980466318344227) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772278987) (lf 8264979109117012951084) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 8559919828922833928200) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 774698310208405636) (lf 3457393) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124835161333661736) (lf 6863008529720864587792) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 942163) (lf 123159530176596) (lf 942163) (lf 942163)) (node (lf 132507192074417) (lf 1062937482385784844) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7674638247921714299016) (lf 1008895937332641822) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12819292311) (lf 138549069316126) (lf 12819292311) (lf 12819292311)) (node (lf 1728667) (lf 8855364999165921312826) (lf 1728667) (lf 1728667)) (node (lf 1693419988264583272) (lf 882793497827508244) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 105014166282383) (lf 17046683715) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866527) (lf 7600878305864728363048) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315693605) (lf 9150593983432754987092) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 1098992669026058320) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134610055) (lf 3490125) (lf 1098981674983522352) (lf 10134610055)) (node (lf 837764100167843978) (lf 1135039060579942512) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939109294114897932) (lf 9150593961442522431532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 1044923083607834632) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113809185431687) (lf 3375485) (lf 113809185431687) (lf 113809185431687)) (node (lf 1080969475564863656) (lf 8855301925681393827856) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9003002018649834406036) (lf 837769591349788726) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 846773496364531724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 1008913530189774888) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 9150422816960100646942) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 9372062984415078187066) (lf 15101305045) (lf 15101305045)) (node (lf 16980599027) (lf 7674728321559367811092) (lf 16980599027) (lf 16980599027))) (node (node (lf 303139) (lf 1135014320695902262) (lf 303139) (lf 303139)) (node (lf 106115691421857) (lf 7600923341861002149928) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047274567) (lf 950349690455752712) (lf 7047274567) (lf 7047274567)) (node (lf 3490073) (lf 7010528450110397169700) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92918464454791) (lf 3490135) (lf 936856487249707076) (lf 92918464454791)) (node (lf 97318390292645) (lf 9297870661063897497616) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092016033906830) (lf 138550679928886) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 8560090965708674318344) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44533509398543) (lf 136352529055779) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308986035) (lf 9150666003643397701648) (lf 16308986035) (lf 16308986035)) (node (lf 1728711) (lf 1144014369366573110) (lf 1728711) (lf 1728711)) (node (lf 139104933028069) (lf 8707745985290935238668) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 18790662152) (lf 954870334929666092) (lf 18790662152) (lf 18790662152)) (node (lf 9224227823600260169882) (lf 8265069173412979130398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520556818512) (lf 9150539929242110165056) (lf 193520556818512) (lf 193520556818512)) (node (lf 139105067245805) (lf 103365234393126) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11611185285) (lf 1116999922454822970) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 8855446054063609479208) (lf 1613893) (lf 1613893)) (node (lf 7584161893) (lf 130852622024787) (lf 7584161893) (lf 7584161893)) (node (lf 3227941) (lf 1062952877159186468) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 1106053) (lf 3309863) (lf 8560226089090658467876) (lf 1106053)) (node (lf 819747502366670982) (lf 105564055633984) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 125358554259650) (lf 9372026945722454507560) (lf 125358554259650) (lf 125358554259650)) (node (lf 108807751488355205487820840) (lf 1004393987374891044) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 92368171745412) (lf 3490139) (lf 1062963873886077008) (lf 92368171745412)) (node (lf 130303739125925) (lf 7084306408210998558736) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523155985) (lf 116560715481146) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773485263) (lf 12617580552) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10035244958226898321416) (lf 10939924496) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1466533) (lf 92369580261406) (lf 1466533) (lf 1466533)) (node (lf 1630359) (lf 8265096208204882935862) (lf 1630359) (lf 1630359)) (node (lf 16712114389) (lf 127552744914956) (lf 16712114389) (lf 16712114389))) (node (node (lf 221195) (lf 12214362166) (lf 221195) (lf 221195)) (node (lf 16980091067) (lf 9298113863140357341214) (lf 16980091067) (lf 16980091067)) (node (lf 1013431976714764448) (lf 9150666030031676768320) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548160517701820) (lf 792727003643379754) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 6567833617236861780010) (lf 2483101701)) (node (lf 97318121824421) (lf 116561319460940) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436383241) (lf 819749695282135084) (lf 5436383241) (lf 5436383241)) (node (lf 7449960491) (lf 1540179) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140957195) (lf 3178857) (lf 8707908145663846449220) (lf 1140957195)) (node (lf 1450033) (lf 9371720687753653223440) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 15033172044) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 7231763265011608305676) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 97316510998665) (lf 13087522846) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443023509) (lf 9150359766565317345310) (lf 16443023509) (lf 16443023509)) (node (lf 1007643) (lf 8855301948771138011194) (lf 1007643) (lf 1007643)) (node (lf 16712130743) (lf 882808890587643918) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279072873453092876) (lf 15033983072) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 69823216705567) (lf 11274911784) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925315) (lf 1135043453861691468) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 127555966599272) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 8560172049193664806954) (lf 13221798021)) (node (lf 15637815465) (lf 1135023667417153620) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 1008900880974053420) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 6051198663690790535176) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 94567664820356) (lf 3342709) (lf 94567664820356) (lf 94567664820356)) (node (lf 106114751766697) (lf 9297978747454954586128) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728659) (lf 131956428636256) (lf 1728659) (lf 1728659)) (node (lf 132506789224625) (lf 846766899294666764) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3422773267) (lf 11275624488) (lf 3422773267) (lf 3422773267)) (node (lf 1499305) (lf 7600878300367170224158) (lf 1499305) (lf 1499305)) (node (lf 1810525) (lf 9150539925943575281722) (lf 1810525) (lf 1810525)) (node (lf 16712016089) (lf 846766899831537684) (lf 16712016089) (lf 16712016089))) (node (node (lf 8191210140077751713934) (lf 864791194952532022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1144019871287689374) (lf 9371765736944066543656) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 16443580645) (lf 9372026969911710318676) (lf 16443580645) (lf 16443580645)) (node (lf 3326223) (lf 15839002732) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 114361021104176) (lf 7305658333200028598407)) (node (lf 1417261) (lf 6198817656675055681552) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 9298276000423524368428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152620) (lf 846766899026231304) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7600770206283894702214) (lf 3506557) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 1008885487811264528) (lf 1466419) (lf 1466419)) (node (lf 679959) (lf 9150422830154240180278) (lf 679959) (lf 679959)) (node (lf 68727597867109) (lf 8707664920497642422284) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3691241495) (lf 1135014319756378152) (lf 3691241495) (lf 3691241495)) (node (lf 105016045559963) (lf 7822284265248361283614) (lf 105016045559963) (lf 105016045559963)) (node (lf 778319) (lf 1080969471202000960) (lf 778319) (lf 778319)) (node (lf 17114816699) (lf 134150351650836) (lf 17114816699) (lf 17114816699))) (node (node (lf 1368227) (lf 102259682205754) (lf 1368227) (lf 1368227)) (node (lf 12953559201) (lf 9298023796645367906344) (lf 12953559201) (lf 12953559201)) (node (lf 16577798375) (lf 855758701561626632) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 7010555471708161441828) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 846773498109362214) (lf 1597573)) (node (lf 1035927981061849222) (lf 954870336271843392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026937276495052932) (lf 100067101294636) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789388457) (lf 1044951123033391140) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2885787659) (lf 3408225) (lf 1071984267280367720) (lf 2885787659)) (node (lf 130304007577765) (lf 9150341744470226436112) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 138550948364346) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796814) (lf 7674728314962298044424) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10035389090457605734408) (lf 864770297587589136) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12685041813) (lf 7822176178857304195102) (lf 12685041813) (lf 12685041813)) (node (lf 16711885013) (lf 9371900852629469298742) (lf 16711885013) (lf 16711885013)) (node (lf 16443547861) (lf 81373390077966) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671579283) (lf 13087752250) (lf 10671579283) (lf 10671579283)) (node (lf 139101174472877) (lf 9371954882630858309662) (lf 139101174472877) (lf 139101174472877)) (node (lf 876645) (lf 9372062987713613070400) (lf 876645) (lf 876645)) (node (lf 14093884496544902529118) (lf 103365905481776) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 846774597889441834) (lf 4630618117)) (node (lf 97318121824393) (lf 138551552344140) (lf 97318121824393) (lf 97318121824393)) (node (lf 1477224662940811272) (lf 8855256905078282829868) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 15906726059) (lf 1099000917376532542) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020038157) (lf 3195245) (lf 8707908152260916215888) (lf 3020038157)) (node (lf 62126769446957) (lf 9664299024) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 17046683724) (lf 132506252353681) (lf 132506252353681)) (node (lf 111225344864161882050265136) (lf 7231790286609372577804) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 114910844559501) (lf 864777994168983582) (lf 114910844559501) (lf 114910844559501)) (node (lf 34638307680279) (lf 102265185058846) (lf 34638307680279) (lf 34638307680279)) (node (lf 1810635) (lf 927843783054819386) (lf 1810635) (lf 1810635)) (node (lf 17114783927) (lf 7674728318260832927758) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960982613777399830) (lf 16643981347) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691405471) (lf 131952670539816) (lf 106115691405471) (lf 106115691405471)) (node (lf 8929278100447367282850) (lf 9150539936938691559502) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 1062953976402378814) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 8707664940288851722288) (lf 2617319431)) (node (lf 1400875) (lf 1117015865977405536) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 7822347323339725979692) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630956) (lf 9002677715489687502856) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 43432789794827) (lf 3424633) (lf 43432789794827) (lf 43432789794827)) (node (lf 132504104607917) (lf 8264979093723850162192) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544200348022960848916) (lf 136355548954736) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1085498367919390896) (lf 846767998806310924) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5704425491) (lf 837761900606865448) (lf 5704425491) (lf 5704425491)) (node (lf 16711606441) (lf 9297978755151535980574) (lf 16711606441) (lf 16711606441)) (node (lf 794717) (lf 9150593969139103825978) (lf 794717) (lf 794717)) (node (lf 8389615731) (lf 846773496901402644) (lf 8389615731) (lf 8389615731))) (node (node (lf 123708011454609) (lf 954870335600754742) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223028272) (lf 7822257249148155150376) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676933) (lf 9298276029010826690656) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 846768000416923684) (lf 3457297) (lf 3457297)))) (node (node (node (lf 73735) (lf 3391829) (lf 1044938479589195826) (lf 73735)) (node (lf 24741897609229) (lf 6862900443329807499280) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967695) (lf 105565330604086) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 6567788562548890320904) (lf 1957999) (lf 1957999))) (node (node (lf 927828394254614662) (lf 3408255) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11289920813158002606098) (lf 1143993478645645328) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 974871) (lf 7600923349557583544374) (lf 974871) (lf 974871)) (node (lf 13724918087124272316500) (lf 1062952875548573708) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10671546503) (lf 837764099630121004) (lf 10671546503) (lf 10671546503)) (node (lf 105015911211163) (lf 9371810767442782191646) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827023) (lf 7822347334334842257472) (lf 1827023) (lf 1827023)) (node (lf 68727732084845) (lf 882795697656070180) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10773348923201055662114) (lf 954870335869190202) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1597507) (lf 1116985074618302504) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 882782498349154316) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 96768029491236) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 846774597621006374) (lf 1597575)) (node (lf 57727112241189) (lf 1080971125838446656) (lf 57727112241189) (lf 57727112241189)) (node (lf 6912794631) (lf 113261241024556) (lf 6912794631) (lf 6912794631)) (node (lf 1080992019110461608) (lf 103365904850992) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10403029131) (lf 3514795) (lf 15839232108) (lf 10403029131)) (node (lf 130303739076749) (lf 6715389541134645952528) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965261) (lf 116561118134336) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 8707800026287440527368) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059469) (lf 107212048007184) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548437) (lf 9297915704756752678942) (lf 1548437) (lf 1548437)) (node (lf 761931) (lf 9372026953419035902006) (lf 761931) (lf 761931)) (node (lf 8121147495) (lf 1044923084010487822) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 1597516) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244535) (lf 9298275992726942973982) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925349) (lf 1144027563506122828) (lf 1925349) (lf 1925349)) (node (lf 115457101795695841518534718) (lf 1098975076840013872) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000343173) (lf 3244351) (lf 936852087995236394) (lf 10000343173)) (node (lf 128104447402121) (lf 1008922871206674467) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 837764093791649836) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 720652915320127496) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 130857453863016) (lf 81000834017446539126980612)) (node (lf 62125695639569) (lf 136349106503696) (lf 62125695639569) (lf 62125695639569)) (node (lf 131956429430928) (lf 136353267253326) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507192107217) (lf 792721504743063564) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114910844690577) (lf 107212987531294) (lf 114910844690577) (lf 114910844690577)) (node (lf 11437512784544503480342) (lf 123155906297886) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056415) (lf 1135009369000869946) (lf 2056415) (lf 2056415)) (node (lf 66528440393833) (lf 765699907515662356) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 105014166282395) (lf 16913031292) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200686117023) (lf 6863008542915004121128) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258149) (lf 9150593980134220103758) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 13154648132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 1044938479454978096) (lf 10134560903)) (node (lf 10994736881380117200906) (lf 1144037459110920259) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344827885064449117683724) (lf 9150539918246993887276) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873069) (lf 103364831543304) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87420906365067) (lf 3539321) (lf 87420906365067) (lf 87420906365067)) (node (lf 132503030800529) (lf 9371783738148436525072) (lf 132503030800529) (lf 132503030800529)) (node (lf 134704470204565) (lf 139654620758136) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 7010528436916257636364) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408787) (lf 1008898681950502947) (lf 14295408787) (lf 14295408787)) (node (lf 16711688361) (lf 7822257243650597011486) (lf 16711688361) (lf 16711688361)) (node (lf 8389369933) (lf 9298239979323086733370) (lf 8389369933) (lf 8389369933)) (node (lf 8523833451) (lf 1062952876085444628) (lf 8523833451) (lf 8523833451))) (node (node (lf 1008911880453079184) (lf 1116992771199516707) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 21475369008) (lf 9297996775047603634216) (lf 21475369008) (lf 21475369008)) (node (lf 15369543845) (lf 9372063014101892137072) (lf 15369543845) (lf 15369543845)) (node (lf 3408153) (lf 6494019616045590200356) (lf 3408153) (lf 3408153)))) (node (node (node (lf 139273) (lf 3539285) (lf 1062953978281427006) (lf 139273)) (node (lf 59926672416805) (lf 8264852992934283558928) (lf 59926672416805) (lf 59926672416805)) (node (lf 8191291231262545068174) (lf 123157516910646) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438291535) (lf 846773496096096264) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 44531361898509) (lf 3539327) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282388627) (lf 9150593946049359642640) (lf 12282388627) (lf 12282388627)) (node (lf 1777863) (lf 9371810780636921724982) (lf 1777863) (lf 1777863)) (node (lf 139104664576213) (lf 8707718963693170966540) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 153933104447496) (lf 94563100811308) (lf 153933104447496) (lf 153933104447496)) (node (lf 9224227824150620029082) (lf 1134993975838081054) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401457348688) (lf 9371873836529263165504) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1711436586065690716) (lf 1098968479770247204) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 11611218085) (lf 1080966176089964602) (lf 11611218085) (lf 11611218085)) (node (lf 1614019) (lf 9150539916047970631720) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 1004407180440879124) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 882808892064038948) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335443) (lf 3227955) (lf 1062952877293404198) (lf 1335443)) (node (lf 26940786647049) (lf 1135014321366990912) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047012421) (lf 136350985551916) (lf 7047012421) (lf 7047012421)) (node (lf 7449976939) (lf 116011228954686) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 3228003) (lf 130854635290686) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 8264916043329066860560) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418129) (lf 138551351017536) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 134149546344456) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 97317584773263) (lf 1116999919636250640) (lf 97317584773263) (lf 97317584773263)) (node (lf 2007189) (lf 6862963501421172195358) (lf 2007189) (lf 2007189)) (node (lf 1007699) (lf 864793388137316410) (lf 1007699) (lf 1007699)) (node (lf 8523800631) (lf 846770197963816974) (lf 8523800631) (lf 8523800631))) (node (node (lf 156132396138508) (lf 14228676692) (lf 156132396138508) (lf 156132396138508)) (node (lf 69823350956087) (lf 9150359772062875484200) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925351) (lf 1135030259721961548) (lf 1925351) (lf 1925351)) (node (lf 1148555360443547838) (lf 11946688562) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 12617859114) (lf 11074117765)) (node (lf 11342749833) (lf 1080980466318344259) (lf 11342749833) (lf 11342749833)) (node (lf 13893197963) (lf 8855274919476792344620) (lf 13893197963) (lf 13893197963)) (node (lf 62129722712141) (lf 76974940848136) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 79174300680324) (lf 3482023) (lf 79174300680324) (lf 79174300680324)) (node (lf 11216124826914660876304) (lf 7084369458605781860368) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 679955) (lf 131955623329876) (lf 679955) (lf 679955)) (node (lf 132507191877809) (lf 10738565132) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638256168252850316) (lf 1008913529518686238) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12282290327) (lf 139648580960286) (lf 12282290327) (lf 12282290327)) (node (lf 2056395) (lf 9298086856935755857978) (lf 2056395) (lf 2056395)) (node (lf 206716307161192) (lf 1062937482922655764) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 8191075032088930599054) (lf 17047249022) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551833759) (lf 7822239234749645635624) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564549) (lf 9298167936022699835476) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 13959954512) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3539277) (lf 12617908272) (lf 11208351879)) (node (lf 1053944578930204834) (lf 1144046259834699888) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1695823) (lf 9298167914032467279916) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 1098966279136378888) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113810124972175) (lf 3391869) (lf 113810124972175) (lf 113810124972175)) (node (lf 1080961228892078224) (lf 9150449830861283524624) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9002984002601856041108) (lf 7600896327959819272246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 7674638245168773726220) (lf 2007157) (lf 2007157))) (node (node (lf 188435) (lf 1080956280485314600) (lf 188435) (lf 188435)) (node (lf 11585104751532957909018) (lf 9297996769550045495326) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980386013) (lf 9372080998813587701818) (lf 16980386013) (lf 16980386013)) (node (lf 16980599019) (lf 9002893894868871446548) (lf 16980599019) (lf 16980599019))) (node (node (lf 319523) (lf 1144021519950659638) (lf 319523) (lf 319523)) (node (lf 12953575601) (lf 7822284270745919422504) (lf 12953575601) (lf 12953575601)) (node (lf 7047274535) (lf 1004392885984198664) (lf 7047274535) (lf 7047274535)) (node (lf 3522841) (lf 8707628904894762926116) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92918464454789) (lf 3359067) (lf 1044942878306795588) (lf 92918464454789)) (node (lf 103915728511147) (lf 9371657637358869921808) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712209) (lf 139650191573046) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 855787292420718600) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 26939175837705) (lf 139651063988259) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213631667) (lf 9372026932528314974224) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023635) (lf 7822347328837284118582) (lf 2023635) (lf 2023635)) (node (lf 139104933028053) (lf 107761535320076) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 18790645768) (lf 1008900885470511148) (lf 18790645768) (lf 18790645768)) (node (lf 12953559227) (lf 9298086841542593069086) (lf 12953559227) (lf 12953559227)) (node (lf 123709890896033) (lf 9298113881832055013440) (lf 123709890896033) (lf 123709890896033)) (node (lf 139104664527069) (lf 936839992696242214) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15369347237) (lf 1135014320964337722) (lf 15369347237) (lf 15369347237)) (node (lf 5704884293) (lf 9150593959243499175976) (lf 5704884293) (lf 5704884293)) (node (lf 8121098345) (lf 134151156957267) (lf 8121098345) (lf 8121098345)) (node (lf 3326245) (lf 1098981674178215972) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p42025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46b68d681aea49b238446f8776a4971d3492052498eb24902923c7610f09491605880770822376c0be924389e21f544768878a4830e7c8f9d1f323f546a68d488ea918b2324462523f8ad248f62a79228a47715c41db81c10a861e7a909d2130fd948e63b287630b5d48de00c80c4a40713143b186dca267130489947f58fea480c1e952358ae21d9c1de87a4a467130426e5231814a0692917c1a5014a04e2916c4c109b148ae44b8894a30f18a435a9186a453481c2bd52278312068a912c1a3244746dc3eb5221830605848d281aea43f43840bc408b82c247b2044c089000e022a90bc55f0f09470630691c0a2c317942e291608e0b030c0588ef28dfb1bd438285ae8de71c8c2b886f30dfa1d6c90b51cb82a612e48e5521d85ea0dca90dc7530ee9486617a8376a42f1e7490ac67d0d0216ba906c5692419484e476888ca3ab15a48ea52118ae60ecc907c171038148362bd888d11da47563f688eb23a9470e2b491c2a3af156c8eb520b8322035c0df51db8972476a904d0c7240f0f44902c8952407225c42151dda3ba21ba900c88d23ff23b447551fd81e606828fdc5690e3e0e7c3c851f98ad21c7c1d48790a3ef0ee40b890caa3af0e848eb51f58f2247ce47588ed23e320ec1e851c38a9a470c8d351cd8ada47328f7c8e111bd47b62b58399031a06ba8f5c0b100ee38da8f4c43523cf21bc8f2c8e1109921c64688870a3c7155425c84d121f2431a8f0c5690e9a469c3c891df91be477647088eea3b713440bc91d990de23843eb51d78ad21d348d388df11c21fbc47791d5835e13bc3c851d38ece1c8c8e8c57107621e7a8e7c86f11c21fba8e6c5112369472e26891c990e223443f281a2a38f17943ce51c58eea470e2bd90e9a1d2237a8e0c7230ae218242d787650cfa1e728dfc6df0ee946f637986fd0b5d46ee44b87f4a37343ac0d151b791c21f8a8dac55f0b0d46ce44a889711a946c61ce91afa19e46b61e891ab8fda46a6476883aa34f1d343ba51a58346468e3f691a191da1f82336c56d0cd9467e0c881c083e300cc0f8519d8132447a2fac5f50be6142a8cdc6350d1946663b391978e5e1e7a463c1e70bea231a8cac5a90b3e0164105519391aa464644b87dca31f026405e518d90361fe28c5c5c50c2946262e48618a30f17143335185822a02f28c1c62f01320a241315181973a0e2c5d2517f857645268a487faa2fb17c4346517b81421512063c5cd0f09030e0618009018d44ae2f886352256083a8bcc62f04bd45de313916ea2eb17ac118914aa2e706ac1e0510f89ee13e488751718bca1a328b7c09304a945b62ae84dca2d7027413051698ac21e128b3c00701c945961ef82e28c9f1a6432751638ff6452415e51618d6a185a463c06504191ede37687b7118d06560cb81950045012e0258022a2bf203c3d6911a8f4f1e9c002515d81ea0aea8adc19506ed200640088d910260aea8acc5d10cc9455e89e82c29037236440d515582fa1eee3dd87de8f17207c464880e8c9f187c2ed864f0b2622b446c889a8f071e0c298878a881f0fdc207515380ca142a8a8c5e50c2d453e32782bd229b452445747a98c4607843d4514b80be082a8a4c8db102944a610382090022167c13247a9811e114432888ad0f5244a245ac7b71169451e46c8800900b22b432847ad8f5a20128a2c811114b164c3db88a4a2870fe403084730bde10728a0c6630c5618b42a2513f857a44f640088d9102544ee401880d91b62032896c22703ca44ec10085950b2e44b289dc0070012082c2cf8260a27318bc1304821828a0bb23d8c7b1104144de40587bca26b0fdc02385d7081510361fb80470bae1032899c50f09bd202e46c880aa26318bc333512f9006207646d881ca25b082c895c01104c11f0644587c0a253202c12a512783ca011c2eb8200a24b22c43fec8c90ff9448e31c80a304c5227e3d6889f0b25448604e911f8c6a098288ec80b11b222b2336c55d0a1a1612334c6690b2e19b288dc1e100a60812578c8ed0fd903b62e7878081d703ac00880ec95cb446c572849709022bc288dc4a5093212346ca50af892e17fc8574ae595ca122c5745119809e177c1024b9f8c062e7a88bc0a30a8944562d786830ccd444e04e862f04c9444646788d1107d443e2b685810f3a14fc23a510d89da05ea885c8bf10a1187630e8b150bfe2c4a30ec6030c0a2e4230dc61d0b2a186a884c56d098214342854e698436084c73451078ada14442c3510581320a0405e51038c6a1a3a880c63704c143fe3b587690b5d43f686a81c721f7064401146318c6618c42a250f9911e43de470886ea1eb155426790f3834243c643890ef91a21f92876c54f034215e4875c7e321d323844474869886e11523dcc7b910d113a627784e90f21439e3b387a0a1cb15742af8b868d2718d413246918d26167c34850e382fa43863f688ed0fa9437e3c890dd8fea225c47a50db83120d7a86cc6390a890dd61b480a104c50dce1ba854306e5435e2ed86270cf543560b5818f038d434e2e38612a1a30ae424f80b10215433e2b581832191433632c86610b5d432e0c981c0a1930e74862469f8d3e1a6c84645158972145426850c78aca15242bd50c582ce06ba861c54b093a1152860c565094e15f285fc54b0aca12742bb409b812e026c2a250bd83ba07c285dc03d017d) (q (ReplayFast.packedGroup 6 0x4db49b9872f18624dd61cb923ca6e715c43cf9371872a48f29b7c56524bd4db62b885651882497c302888d112a23b444b87ed11aa1cfc9aa871309de30943cf9197072a2c7c0c181aea6d7153c914c565073648a240fc8c9103d4da62b28c411886497c302871526cf46cc39f53658fca494c0bf53638faa4d8647688eb26b94d7e0588e3ea6bb1d642b483a50e3e1e429adc54f26af1d640c49356a4f315b40e59278821b01e408653598ae21a143ce87a10e5e0f029abc3a724194d5638c873ea32f15cc1df9196a6a715cc34280df0f3a1414936484b90c2212a9a6c4b9099d4b8605881a4904f4b842af930f104d466698083d6904f4d34609882725c215b40c1935326aa46646345355a69a4b844138c1303064d4c9aa856d05ba186c5ce92fb233231929aad2ef17394d4e5ce83a126a60ad40b087f4a6a74aec631534d904e4b842af856d03561d849a8850d269a0e1c3c286df26a646668cc8358a6a74acc62c534da5c2209c0d5855f269a4d462b685870b064d3e25781d0a69b4b84286855f104e304c3b08b9d070e1e1436f92bb2566315a9a5c5552693054c8ed53478abe4c3a3fac56b0fe94d162b583d5107620fc47688d10fda233c0d7934389de1cfa9a0d1b710794bee3009068821b4bec086884f11a21f3299fc41108654cde2ac92bca5c3209c9708c13266e058499f87ed11da1f5499e533f830615ac86781af185a0e8498b8c60a67b4a0c0bc8c532677052c99cc50f24c54cde9708349104e4b84609876126664cdc99092e8a66f30d499ac39d26514cce1d09328a6634c5c607532f856a0f52996c3ff08594c962998788a5c34c9460d52bb87421c542b5816125c24aea995c8230f67001444587b2a653153c0c1925b8ad6496a88fc1e9223d4c9e0b08178a64b209c60981ab03aa209c702835923324c847d883a118454c8e03a817ca64315ac92f888d11da1fb40c18395263f05840d7531d954e02c4626531b952e02c461353198296068a862c56b0752431298bc57123314c568db87caa62710cc985d10b0fb5209e413930b163521d644b8874a623030c0588ee28fa7211c3e9530b8abe4c3c985486191da2182987c761070e1c043c2530b83264c2c1ac92198ec20e1c90c530d856a0acc550530b87720d62984c035017944e60f49138a60f1c8c37993058e92480c8e04827870e209a981c5270a32068a980c17925ff494c41f52638982498a97ec0b1090e042a97dc60500f210442468432a5f321141eb52f7873e0f4291ec56524794bd645f88bca5e702c40d452f18e4a18243a452ed883a142a82dc16524ad209e82d882716354b7e300873ea243159496f482798361d841de819306ee07ac89088270ec24ba460f482785ce159492f889111a21f6444a889711aa22344768827173a303c38c92db0e7d4ba62b887230f3d448639791212469416e6118c1320b62c6a931c6ff24c5416e97492ed0ec2064c1bc837703d64b0404e91f7173a076c06f811f0242098431a862f0d9e4bbc60b8c1d0ce6416a977c2b518394bb660d8c0f25d70e7c91f52e998360e5491f52e7a4be4b9644a889725c7210c1eb52e191da20ec46587d507aa1cfc112817ca5bf4a5492f52dda4be225444b88d50c0a1cfa96dc165066a08740be52d98ea61c5496652d782a6068a8d6c56b23594ade39d88dfa56e237a96ac39902c20f448d591eca5a747bc41e52d1a44605e2890c7670776064c89092c0a59f1d64966c3a721bf15a486f52cb82ee4b262ac80b121df1f6487781a0a58f156c25c81530dd21344962d2a10e7547d62b491f4a587052c0bb52ab8972054c955415782b2055c01152c18ae605c40c981c6a57f15843c452bd8162068293dc5650a9a1d3493d52bb8fda23ac0d785270f2121be2a9886ea57305e48c9873aa56f238446652b58fd2225c473486f8e9a1c5425c86e910dd4ace2aa815302c2476a935d26b0e71437e86f81aea5631cbc943c571250d4abe298853306ed4ab625c92ab8dd2134226ec4c10e1a13728fbc57323ed46661dd9198a553156c37491caa54f1c541cd91f48feb1fd40d74fc18bfe19147e052a588de03aa8d4d1a907a5483e299852b241d4a8e2b6927890df1344437887511c2225c46688ef11ce1ce43c786990ee14a8687b88cca3c31c548f051c58aca15348e2482986660d7c414883191c220c294fc8ed104d4a76466873aa53747fc4655299882221e6476887909e14a5e394872d0b5d4a5690283d4a527149c8fc52918dbe1cea422c84710894a3e4798867917e219a946c1530dd2476a945d0c3251314940d252878eb61e7a942c07702f945a63869168a507054c0bc528181623afa86ec56b0752437293fc4c10e1a498a93ec5650e321d641d2927b8f2248042bd5279895e1622890d12106f149de1cb83d0a4eb15cc1de90caa4e717fc39f5271898a1512937c5eb0c2d49b6256847aa4d713ac21952478706491a934c07702ed47560c1874d074e46860d191a123a9499e0d191a111d549962b99264a1bb1d3486e90c48a07140c2849265875e432a931c56109b9498647688eb23f5497e2a7857aa4bb210c44b88950af545b6260916ca4b715ec0b08899035e1fde42387f6a4b3150c3c2482b91a220aa92bc54f0af605e492ac89124a723443ec52518e4a1c842d7524f91da475286ed0dd23f1) (ReplayFast.packedGroup 6 0x479643a88e690a31044434842f0fdb479442b47dd8b96185a2bdd1e7085913662b293830af510c6260807b0fda13bc275817d0fb61f7445f889710a22354218874107fa1b7c26c52d9917e13ac4288432a5571ba492f927fa5421cf2931c0d701b6008a92fc55b255547b603d8605270143962b2857a9c7b1c6439d497b8ea6471245ed22502fd209e0b092d88fdb130430287e30e7e13b446988d5117e225c42887dd086205fc1fe814b09b51f8e03d86050fbf05f43ecd1930e7d13765ce882712f61fb426e850f0a224e6226ec7df09ba1d6c3f692e90e4615c43ce866f072a25ec6098827173a439415a83cd108222fc45e87d90abe160c23f87010d5f1d243c085f70c761aba3eccb9d18261fb426e875b25d20e5441387df12f6439415a87d9079a20f447087e3260e314c37f856124c60c5c3c247d99c7a0f3441f88d10fb2497a872cc5b261a30fa3f6c97b09ba1f7c6098827173a4b9c8f6927f056a4bbc1eb883b107a20fc42088ed11c2234445f87ed0fc6233c45e930721c94bbe62e850d274149fe62d850d24fd47b66098b9d104e1f7c26e897b25ce062497782b507ae47b441e88e10fc64c1c42088bf117a20fc46888cf107623b43f690e5267a2c9a8f6c161073246b2872cb9d056a1d6c2b8876d0c021cfc3a0871309de1b7c3ce91ed0cde1ab431d83590f02465c8728b22a63f15ac98f533da71e1372983c55502a6489a977cb9d104e304c3ef84dd12f64b9c3ad857118b646d499e938d03a14b9e3ad8571188230fc61e8601056a157c1eb883f25ba234423f88cf0fb2160c39f850d09de4a0c61d52dd8ae220fc42088d1117e233c45e873f0d661c4c337879c92f71f7c609897b173949fe9ce8c5492f74bbc44ac56525cd13763ef8c13104e2e7426e88950a1e14449839398912b304c5ce88270fbe137493f889525ba319463082b512f60f341cb8349186925ee9b6883b107e23b446887ed0fb20d2461a90cf1656072c5538075273625ec0bf52dd8eb20e6c96e930d056a0f348fa883f09de4e2646887d926f301ec0be530da6da4cf49868aa1079a01d441f939b11a231543ec926326d3052c0bf533d83964e5c59252dd98b60ad41e691f5107e13bc46887d9267949fe26e8c3f056a0f5c41f88d10fb238f492fc07b02fd2256608856526d6319415a92e689bb4da444a8c1126f2157c26e8c6918ca0ad430083d7107e234446787d90e7e1d0427786df250605e462c8a9d829648ca26ec55f0eb20e6c9538c63056a0f348fa883f09de23443ec928302f2315c0a584dc912b225493f8c4092fb1d7c3ae85ae92f7052c96e48958aca497c44a8897108623544bd936b07ae0ad4632497b987e310c30087150e7d211e29985430f111f7e4238a9d0a1e304c2888b9d104e4e64983875b09f213d43ce87df27122e74287875b09f213d43ce854f274a0ff433e8681031225f44bd84f3273e1d1c18283150dba485432d85d8a74b153c2678c18909f234442744cf8972054c91390f1099d4e7e4be875b0f06196c35a86b9242a1b741848c1902a64e6c7aa82251e9d25ee36f91bd239625ea9cccc3d273a314a983c565260e30ec03d815324be4e4e92a817ea60f4dac9cf4a9d908e2a7439193070e021d22983c827108e2a745ce93070eb61c8c2b8879d0c1a1ad438087830f020c1429685610dba25f490a9389a73a25ea4bed39d12f94c1e3ad87230ae21e74340867d12de25c48de93070e921ad41828782a6ff196c9bf52dda4c6316254ec8471826209c5ce92dd27122a74630939f00f64e4c9c592630112030c98e83171c752a766098847173a0e6c9cc93930abe304c5ce88470ae6160c9c5847f06922a741598079079a20fc42088d1117e1f643e7810f26364e8e0b2817c953b2a6c54b807b0ab205949cd817d153a1f5c93188e102961f8c9135399873601ec9cd8c5324c6052c0bf93918fb2234441f83d0a713304c4238b9d104e4b7461e807b27124e4a96ed2dd0a9e4dac9cf807b24c6052c9cc52dd8aca01ec92f889111a21f640bf8e3d8296054c9318c3a98734d041e64847973a209c6098e3d26d21d6c27c84f50f3a4b7460d850d0fbe01ec9cd8c188fbf1a1461d8c3900f6054c2088c3702fe12041ff87df085e211c4295387909610b29bcd38718c11fae42387eaa6d34da49c893790a1a4e7c95393a1a73a315a9cfcc59273b01ec9cdc55502a64e660bf9223244d4e469b48c41188630f438a807b0c0a143439f8c3b11aa054c44b87dd02fd4e1e9538c5ca4ff4e1c2a7856524be4a9c44788e10fc6489c0a5815324fe316271ecb9d1826209c71e939125ba4e4c61e8b23272f01ec9cac16102fa43848f65391a6d24e449bc93938abe4d429c8cc4118864aec58f4e3d9c7a4e3e3ad938da32e0d629c5c55f24f138f65ce882718264da42b9938b26f2157c2c192790112030c71e8aa318960acc03a80b105b638e271ec0c3254e2a9c98e807b0c0a0acc71e86c71c714e2e5ce9369187a01ec9c4c55f24f2022454c80c326be30da9b4d369270a4e1e9b58c68a70b159492f9383912a224444b88d100f6181446a87d927034d0c0be537f8caa16ba9bec66f0bee1b429bdc481188d4a9e2b48759254d4de662e8c610c0a1c543ac839b26ef1cfc46588eb91da15a44758790a6db15b48da52dd8eb615949b9871325ba))) (q (ReplayFast.packedGroup 6 0x15448f4934ca58b4b14268544d874e4c7aa25c6df09a15126020840aa88f15a40b2871f0f6a23d43c7528f88ce4a3c3c7511582c203340bb9253222951163dd88e88183025406054438a120702a20d3b709a1443621a843309964432a1fc3fd0296136aa1ec6df09c20ff4a02d405085d4a469489232a8771164a1cc85b0fcd50de3a694258e2a5092a17c645285d50d61ff815327ce14944685433877a50c63b3879ea85f02c4785542d90ce1fcaa15c74d0f1d50a60bc942789de1ceaa12c6730f1d508e2ac91b710ae0684a10c52508a91cae8ec817e85f31cac17c84c6a83f149c3c8541d95e247fc949d293218944662869118a83710f433f8474a83323bc8f793baa82f064ca0ac2f525820ddc1b9876b22d5504e3a694118e2a1e3aa07c41f0e7150369d1919326a9502e0c981c6a3cf479c26642f7804605b60b682f6a813027488f51158fe2219488a5407a746464c71e53f58f4e1fe28fcc3a927ea47e2a02c4ed02f9500e276842e953b1c543c846318dbe2a72238c63108e21102a00d2f112fa1e129ffc4510d6122a638a927a910b181c44288a8a7fb00ec204526b8bfe49aa9fdc5cd0cc94fe604a80c4a7ef14442c553f591ea46ec0d953eba7d621b29f9c5110b0543ce2ad815321e6497a9f8c161030606b29f7d0f909994fb62a790e5030622349f5caf103594fa690090e4a7cf0ffc9a6845327cb216c43953e3a69a43dc460c88f0af115ee2a883ff0af64d323dcc4670d561ee446047ed885a1fb422953e18e2a4f7e3a68790a7bb0e8c0d753db8e1a138217bc2f702914f662e9840aa5434a8426653d7882211b29eac6e90aa64a7626891db21ee13bc94e5149a17a452416253d3886e11a29e8c52508d14f3e2bc90f909a14f360b58148a797479c21753c990f221b29e3c5f1041d4c4e989817ca78b1d6c3d051d58ab2054c94183ff23a9221e3d98886a7871cbc3cf53c1884621e29dfc5c908154ef634c8466a687494c44e934325054eee2ad921aa773054c92f93b7a3b205da9dac11900fe23629d8c6450d554e9644e93a527620ff436f84e0a76746cc2be53b18bfe1d029d2c84f113a17fc9acc42d09d61cfa97dc75b0f3949b69c1879ca4bb10dc2335257a45a48cc0ac840aa443011420551d5a3b24d328e5c67308cd45e62e48406a2df00dc01d84da80b7016c285512b8dbe44a60a584dea23315742c1485588a6119c4308854a22b159c9d250fd8c524452086c48d021943d69a99358a1db156c8ea4e698aca495a476c56b244123862aa91ca91b7159492e48d98ae643f2468c4b921e9233e2b290ec904f063441348c9856a4bea3d4c2730f51170e2b7926c83e3170c0f848bf8ab6469a45cc1e9225122de0f49178915f077c8b748ab83d244aa451c2191cd120860f18820912f087488c41b18ad606c22bec5650af90bce0f182f285df078c17742f183c60bc2176c1e305d908160ef820484ab078412a425183c20942129c1e104a5095e0f0825688070fc420144d38972134a0f7c1dd03dd07d60ee81f488d3159c23444d189721342266c4b909991e462b48790835b15ac0d641b38ad606ca3c9c5690f251e3e2b4878e8f2f15a43cb446d8ace11b2233c56708cd11ae2b3846a83e707740f9487f912e21fa3dac8970f691f4644b87d08fd3225c3f447ab91921eaa442c8db11091fee46d87fa9143236c457485b917e216a3e7c8bf0f9d13c646884f0913b2344467487b91c221ea42bc8e110ad21f6476887c905f23b44174839907222e2445c83911551f1644587c49113236444447a791b21e9a44dc8d9116d20d646c88348f8723643e145939142164a444c89b0b25221e4518592910b22742c94529911214a2441c8850a512206441852890ff221c294487d90fe14a243dc8810a5113c643d84f08f6b21f427840058f6a00123d7c7af00091eae3d58004a75f1c54966c759031a4b329d6c167035f15ac0d745798aca15e23cac5690f2943262b590c8a38f15c48e3519f8ae6467a9d5c1cf254546d62b891b4a2ef07848bb516b83d245aa8a5c1e7229546760f4919ca22707a488951018be2440a873c1e922011b762b890e68d2707a4349440787ee101a263c4c50db90dd60f483748293131c0a4420183ca0802106c1e70419083e0f3820e84bb07a412e45898ada16222c3c56d0b0d16162b685848b0715b42c1420b83ce082a104c1e70411081e0f3820689c3130427044db8982136a26fc4c109bd11061fd844088130fdc204440b87ee102a23bc56f08ed162e2b6858a883b0fe420e426583d2099212fc1e904bd098e0f4826284c307a413044798ade11e223ac56f08e911ee2b7847a88fb15bc23e47a58ae21e923cec5710f391e862b887a0860707ac18141c58ae607120dfc573037d432e2b990ca838315cc0e041c38ae6070a3cfc5710f3d1e8e2b887a2a5830ee496053a98eb64ba29d3c3b52561480e3949202a30707a48c1517583ce45d2891c1e9224544b613e912ca1ab15cc86a41c78ae6071a9d2c1ad0a4a11a29d0c6690c8a3f1a9cfc1650aef15940be92550aed4e668aa8898a72f00d4040538f82660222907c3bf241d4e360b28336a38f1cb48e353838e121bdc90a53818eb6465a218c60508614cf632a9296a41715cc905505b8aca416a986c55b244d4bbe0c190dca5cf239c42ec89710b9) (q (ReplayFast.packedGroup 6 0x2cae03a817e96530624a7d4b259642513461b497f982625fc616931b1646072454f816502a6155494187d7236e4bcc623497f92fe304a58ec49d0162233a4bfc1532a1a52d4863889124a60d44a63817e920330cc5948c13164a2cac1a281530aaa24044c0897f185a317463081650e3251443ad91db0faa1b7c94f838d0f06196c99e92870f3a0e5490a833305ce480a480cb1d0392054c2aa83e107ce24046178165181d30be0a985552506476c92986df11221e0c2bc849d185d24061f383e11202240ca5a8aa723b64a1c36f933d0f052c760a9855529fa2c74a2887d721ee4d341ff8b20985f31344ba8979267a4a1a595cc13186630bc1a68b2a985f537c6304b2b982630cc0a9855507c24ea461a816525061f5c92991b721ee2244626934d0af212742268aa7034207240c18b2a964b054c2aa8c5b18ca4e9c61794510fae494c8db90f711224d342bc8c49093a113455081a10392060c5924c339866304a62fc6e90e7530ce610815306a630cc62f93d518b94c763f5930c98bf431ca7e9417111d30ce60f8c5f185a43e46194c5f82ca317a967c1870f6543e686390f924bd317e0a993d51cd2317a594cb2918314a4e9dd91ef0fdd309e0a9855f02c22a548fe86df248e0d34620949128992ca66098c2724ce2ca28fec1610306054c2aa944109a221b443b8af10fd647f40d65267868a304a635c87d0fc12ca65948a97839a073c6358a97163a054c2af85552526499c58f529382ca54049234a9782a6157c2aa818302c22a5c98d8077288205dc36f9253248e1fc4a654a97952e1c7c86292cf0fde2a6487b944b248d31ae0a9855f0aaa07346358b1d1656537c593871929b64b140c486df248e2c7a635c1530abe15540e7816118d64fac98e87610eb630d4a8592930fa94c760b081530abe155403b931d2881536e0a98555285f4894a2853eb952e2a9c38c92c50eb64c7636f838d0f0931ae0b081530abe1554635931d186201dca2081770dbe1f549238af128ca310298ec18302a6073ca6f931d189a0ffc4684c6b839e2a8ca6f8aa698cf47bc3ba4b2982a607340e78c67154b2a946358b28a6375144879d0e1294d2ca69ea8b2898d730840b0818321e6497c9dc80f327d52a969ea8aa498cf07340e78c6718d629a459486970cd2030ca178b2098d7054c2aa818302c231ac96881a098d7060c63581612636529ca48c7f124a649a2635caa521ba2a5a633c1530aaa07340e78c6706a62c9c61894f51881319e34b8c6b18ce2a8c33480c3285e312a635c69723a631ac334931d018652446264c27984e3062a6bd4db0fc152ce01f80bc984f304c1a295072966535c6098c1b218e15540a9888f21ee134436f889124a6215c0e4817902ca52d4253931b184e233aa6bcc1303a653fc6168c5d28a2464446a871906a2535aa7fc0f129fe304aa86c1531cd1542ea288c34aa0717143c155018dbe476a933c18924ce4d72613c525031230941c187830c764c6c22c8c26a9ff054ca8154b3aa02541ca598c18800b22940358004a967304ca7f94b318be31740a994170dd223343eb9428a967304c863888f11222274a0b94b318cd505e87b91b702a6497c9868b2718820ecc1bf9416a9ff53fc62f8c5d2a13054c9ea54ffa18e224492994ff218e2244929888f21ee054c92f8b27186207240b292691545451638e9144aa0f0d4c609550582a6416aa81d4b51cd1540660c94fd183545663179158a9ff514461954fd82a615548dcc18323724dbaa7dd1b7034553e698694f7a1d64dbaa7ac3a311d953ce3628582a9e314bc2c154efa74e308aa76c89d1c7953ae04c8260a9d3507444654e780b24e5aa72c3fb0a89538e2a48578a9c31a1423a54df87c24ea2a6ec3ff20f9536e5789464a9b314240e353dd80ee17fca065293a3fe2bc49498c43031a4f72a6bd2df1739535631c80a304c120b6416882b2376534e4789292a9a3064c90c54cf8e2a1ceaa66c59704c1532ea268c24a99346cc71e54c780ea2e72a62c0750aed530e17a94c18ece0ddaa5fc74d0e2a1dc439c86990f1d518e066946308d552f60668108a9770b9ca5cc203066951360c6944ca96f0804003820aa96b05940b08a9703922c72a59c34506a22e74300874126aa1ba461954b186a22e72a57c075273d418e83184cb1ea152b634486870b5d52ae2e7840aa9531c6439e54a783064312a52c183035d107620e850aa9470ffc85653e5899a4f9422e54a18aa221a49f284cca93f217447a549da4fe1332a4dc75310f9526644e873e8f6b1ce43da88d4a92f1f84578886128d351a40d652fda5fa1a7422c549587fe3beaa49c5d3080d52463228f0aa91f1fdc46b548d8ece1e92a45c52308b152260c181a2a67b196c99e5487886e21f2a42c0410811520e3d388aca903174c207547f88224972a3ec549092a0ffc9f1547b80be083aa3cc761070e1e22402c889100951de310887ca8eb044c23b5473a42615e2a38c75b28df1c8c3ce546d81623bea7bfcfb91efe085c7b8546b90ce224aa34c4ed08d1519e241925ca8cb0e8c0c693aca8c714940d65461872a1e7aa2fd1ff10c21d34339878f09d611b2a2ec3950cde1e92a2dc6290ccd51661fe86df2459514ea2987d6a8af46dc0d05455a4aa15f2a29c0b1284551460b29282a89f0efc0e048f390ce23cc3ca51e987fe) (ReplayFast.packedGroup 6 0x1c4c9d48783051e0a1c32f918b063627f4ae395cf2baa0d74814900d065a086c4a655d5a03641447a990730436132c4aa55cfa0f20d7481e49fd92a227ec4fe8ed313e556de2b082e7071a1d6c3d092872baa18a43bf86612b6a56dcae755d5871a0b9cae9855f250e1ca43ad87a10f061c2caeb800f2b6a4854a568635053a0b34aea55d7871a0b9c957875b0f42575c14e82a50c6a02641324a35946a128424a8a2a946b29342458a34abbb25344ea8ed313b5576e4e789ef28ca24eaaebc38d0f061c2c17395d3255e1d6c3d09287059e0b34aeb82a30c6a1a4caecc01d252d575e943838d0f061c2c2af87290eb61e8405f801d295a575625a8ae507d63e92ae9c561003600340f281e92ba21dfc14e82a3059a02faae8c1e5003e0034ae7c15b06513dfe24e8f7eab9b0e3483d55cb86ba40faae4c2cd07d9571e83a835d20715716058810eab87153c76955c184ce54a404d80c4ab7f3bcc137903eab7b02d40578accab77540c30a55b984f63f6a534ca690fdd545e07a81030e1351cc0d640ed8ac21c24076922ca2471f5c8db819ea09f15e487581a4918346dc46050319f8e09cc7c6502786ba3e321bad1230c6a0dd42a24ff3aa2e1cfa7ecc63504bd3f3611182251dcf08747e64ed38c024d9c8724ec59da63b14138826f1dcd3b167f982731d893b4e8188fd904f63b4a7f1d0271fc6413c1348ff29fc709b41388fe2a04f40c481382771fb156de00f8021252d56d6006800f252d51ee2ac80b5034d06a62f8947a833f067c28d81a8ab67158432d87090f0156c623585170af156be2a58578ab5b0edc93155ab8a96126c2bc55a981c6038401155a78082568aad2d59b0381568e04a80bea517223c42b91b70a9e4a2aad0c099017d567e25180770afa49549d1559d8da611bc365559b87b23eb2accc043008e136aacbc5a30b4e1a3aacac5970d1d564e107872d0be21e92a7ac1670e320ea4a7a94e9a9d24392936c78724da1e12ac8d067025a3b8aac1c89d24a6560a9d9c4a1276649caac7c1df03c60cd2a92d525111d56361b98377032e0982ac5c54d0af110d62ff807702fa4c2c21a55898a3a11a2a2bd4570fdd561e286855d0b0d560eac18e3c88cf148c2335585913a49caac1c63102f1527e21b867308b2527c3c7558187ce161a948c5310a660de290fc71928ca06343f8921f113a052c948529b8e764a6c3c74de78ace059438c841100ee54e46f39242a1ab4354ac081c711b2150420d8476ab03141c0b784772aff10fc011557d84c218d431786ceaaf7167c3095579807a010426d50b78bfe42da931d56524c549b63ad933d24d955de2e2824ca4c7498c87dd565038a070c0b790faaaeb4a5c3d1557380fe01f40115571812a03a2a2ad455250547463b391d0aadf07241d783ecaadb0ffc2a4886910ae2302ab5c3af03260ddaab4c193038546ce71e91b326dd559e20d80dd08ed55960c7816b03814f360c793ccaac70ebc0e155618e76237c3bd555f911e4dbaaaec46f0969556e04c9559806a02faaabc4832aab10dc2355289a5121162aa9c0b107fe3abaaa8c6df2571553e32f8786aa0f0594a83554d80ee05fa8e5c497086e10448e553bd892e10dc9de93e6aa97054c0c1921eaa9312ac2c45547a886161c91dc4f909f648eaa21c5330a620edca2183b70f3d4b3631d92ccaa8b13e43cf52ab8e324aaa93fd27f09a1550e2ff8fc4a69315540b29348aa83060c98f553f8cbe1e0aa9ec6452a771d4c3bb553980ee4e8aa9bc715258d4f2620893c8a7cb169433353ad8aa20ffc9f2521f82ce487c9d65115882244523dfc7fd0f7d54d634280e8aa6719343bb553189f6161aa97c65f054954a6a9495312a5e40a2a98c26904ea3b52a97c26f1db954a67f295291fb554b61348277207554ae1389058aa5309ac763540fa81e2cb41d38c6ca81f0e941d48b2e884312e4210886d10ee43dc43c87bb119a05ec211873c8f6b197c14e451582c2487c98f44d3808a103a210c4b90a2a134c210817b0faa1eec43c88d7281d108621084290f69445603b9114aa4f48042bc45e78bd2179c285552590ae1162a81c5c72a0525fe4bf8578aa471c5438c8ac8aa4305940bc551f87fe4d328d3d1e5234d54761d48c74aa371c5438c8d0eaa331ceca8bd1b30af1545638a87191a29544e44e92530e7e13bc0bc5511819a512aa87c37721ce0dcaa85c00904c1541e0b08b4ca9430ffca50550181260942a7fc4a90b1153ee1449138a99b0264a6654f58a36146486f54ef819a3cb2a65c25b0b5d531e71e94b5a5364d72406c80d1029524638c92c6a91306242ad81a4a8973a8472080ff1e2150d62538578a82f153ca4451b98a9e46e2480c90118314fae27b8582a7ab022471f52f38f3e1e84394933d242a4af63858782a23b22d43284c278c4616e4328911d04a92c964058254954b0ea49944a97875a0dfc17a92ae94d346dc0d24901982624040e681cf0aaa054c5528a97164a29a403b8c27257a1cac26852cd8cde1b2a95ec6df23b70e343c14c278aaa18ec59080b1093250d2592c55f29de309c95981610306054c2aa86df248e30d454c807702ee1f543eb8af1236e4af45924c358e2a30ce0b092cc985f494c9414c2da44a05da552cc13154a0d4c60f4aa582a62a924bfc8eb111920ce3f488329203304c480834512fd)))) (q (q (ReplayFast.packedGroup 6 0x54c26888770f761faca2881a1015e2432086c0cd021925963ad838d0f0a0c2c198838d20e1251e0f481e503ce1674198838d250e1cb438993a9128e39b477282cd05360fb40e781250c26093473289fd12ca25649d9895e9dcb25ac0f4838d03d607941988ee51fc7003400d80c49cdb07a41c681eb06e616a40f2801f001a006c198928709fe1d6c3d0857107961a1416c844107da07240cc85450ac2056c19495d30efe3f8c480494783d207940f58331071a4a1c396875b0f424ea44a38e6d2bae56ec3c386bd0ac239be7f1829d2b6d39b60f4838d03d607941988e6f1cda3b944b5494786a2251a737c1e903ca003400d838d058e02fc14d4e6d801a006c05e4947871a0cc40f581e5128e3fc473281e703d6085c80b4e6583d641ba731c5cf0ba61e0a4fec9fd0442086c1128e6293fb399411182171cd903b63ad838d2696165c3d092870e521cb40768e6f06a227f41f685050a121c2c3c287830a5e14cc2af90cd267a1a3cadb900d203e4674773d01920bd39967738e64a033400413a8ef2a01b074cada81c701c209827fad167017d27f63968729063a1e0c31490cd13f93e0681c8ffb04d2415a73ecffb1dda09d482b4e6f871a1d6c8b44b9f8d0a12cc36940ed871a4a1c3968729269603b486692bc92df2ad40588ca881db56e44b7934b205e1d6c3d092870e5a165c82084f901da40341c6868f05a62e74a8183310e5214149d493a70e161e143c1852f0ba22e7c737929122d611dc09a8e7c9cdf2e7473783030026002c0438e7d9cba3e0410a8f72973f2e743028b9f18c539be5ce832913ee571c7fa8e7d0446085c7374e7da032085473e55c7806e021aadcd34b2b8e41063ad838d0f421ae495e502fa696165c1c692870e5a14143ad87a104ce56e499e85cd0f0a14bcae6904101853b967f8902f04de3b92ae6c38d2b7217342cb85d12b9a56feadf9000aba33fe41378eeaab9b1d6c1c687850a5e099c943872d0a0a1e848b5868f08ee5704ae3c35105bd570609b8facab730e3495e5041a0821a3a9a5c331071a4a1c3ad87a1252e18a43c1830b20e1407680e934b1daa09c4763534b84e656e280eceef1ffa09bc81d500d87960b3448041ef842e07ba4b8ceeb206e09cc843496fa50e1cb49d389708c2b17443c14331a50e4e9c1a895d912de0e343ad87a105ce0cc430a8629269525be173838d06e640344c782e7071a0dcc9d4875b0f424a1c396861506a2575c80695cd22d24e9c4b787852ba2157c99e95c1203a3232ae0cbcb176e2f4c5e78bd128ab126c0b29454ab6b030c16f9528a03b322c300901ca08304540978476a03f0fb4a94812d28e925be1c6875b0f424a1c30a8351066218a44fe896f09fe15c4385877f2b6a199c35c95c0a01b1d6c3d086150c525734198838d250e4e9c1ad901f2082571cac9900ca03f0d6c3ad87a10c2a18a4ae6838d22d20cc417392870e5a4e9c38585d106520d444fb820d201a098c69ec0090032056a4fbc0070026056a4b7c75b0f42185431495cd071a0cc417392870e5a4e9c9a5896f201a25c61a8820892df0b9c1c6875b0f420cc430a862922d256dc9a583730d724a1c38993a9188230dc61d8c3f0cce154438587850abe0d4461e8ed317391856ae6875b071a45a419882e7250e1ca43d093a9274e1e1c3c185470abe4abc3858615018634f44fb8a992b1a25bc4b88c37187a52b490a849d096a3c0a4fbc38d06621d6c3c393a7250e1e84ae6878305ce4abc38595c713ed34f6198838d0eb61e1c9d393a9250e1e848b495cd0f06151c2af82e7255e1c2c30a95c71a7a56f44fbc9f7201934f6198838d0eb61e1c9d393a9250e1e848b495cd0f06151c2af82e7255e1c2c30a80c31d9e27de1a895d88c2b571c36f872d0e521c4c1a895d9201a577c80f86150cfa0b64ada831d2a525754062801b2429185630a89f70c922f2c69a8601204927de6998d4513f627dc6a680b5295a34f4ab6c4832ad9577eadb8c41186e30f4aef82d9187d577e24d9518a01b577c80655d98e5a0822ae6c75b071a0cc417392870f424e9cae695d90f0e1e0c957870b2b8e0cb4ae58c6cabb34a1c396875b0f424ea4aec83512bad57661a8928706621d6c3d086292b9a0b9c1c693a9274e4d2c1b99091065a572caec8bb6abc3085c10d8fe4abb327044e18ce7267a180467255d78d6a462aaeac01d001e0312ae3c1e90c6a576413155b7879624041f6558d953202c461b534bab1a3f6283ac1990a89410600a8017252d27f62e895b50401252e2e8820086630e34943872d0e521c4c3ad93a9274e27f43c387850cbe1b7c386831d06a2462c4a581e905064334820894d065a0cc483a8fe7269625527f3c21704363f9a4a6c94d13aa273c4ed89cd0c021544822c15324fd41063ad838d13fa1e1c943872d0e524e9c1a895b72041252e9d392870e521cb41c6875b13fa1e1c1a895b72752197c8c58785063a575c8068787208241141968fdb042e252c4a690cca0830b9c1b990412b8e5752aebc2e7071a0dcc9d392870e521cb43ad89fd0f0e0d44adb90212bae41eaaefc35d2035575e1ae95d5865a27044e190ccab6f079c1068017219927f6173838d250e1cb439495d32b6e27f486695cf863a1e0a4fed5b7063a56dc0fb93a7250e1cb400b820d03fe15840fe840f071a0b9c957855f0a8e) (q (ReplayFast.packedGroup 6 0xe64b38567f8b92103a9cbc055272d526e25c855110f5479e8f3842c8b271ec42c952a18aa217fc1ff92a10e8124ae0c6949a925324a44958022928325044a18022aa63070c0e285332a6159f638a87590ce64a3ab3dc6450bfe125c21b84110f7159e60e281c309f614cc2c256778ad247fc43c851f153959d6255858509ee13ec23b8541037d59ce2a8951eace30e5c1cd8b50a05f086c817566f8e323b4aac6d5bd2b1954f62ab953ca5c31564970409f8a5e027a8fcc16723f158be317962eabc70e7caf1566d84d6405a6cac4a11b2959ae01b8080a79f15249e7534b843e4d2a0f7c5b703dd28ce1dd8a32aa5709a4a9551d78306475a26bc5d309ad59a63a691fa9207026448154d1813a0972a27c171289d07c61dc94d083bb07740f8486f8ad221ba9f1c54927c51dee286877aaa8f0734aa356678abe4fcab32c75907362a72b31c761070e45a2b30c2fd240544268a19108acbf0b9c1b1824f05420c3414f528d8ab64a32a6fd4df2399597633984670f2548363a683a1241955fe23d8479083655fab2dc72d0e5248e490a87a088e3151404fc09f08e1215621b8854a01b10dc8065659872e2622b2bc7010f055956077813eaca723bc8f78770a93f1214a4f56518a1a1574916564b87f6169c1fc85a30956592ab27c0b5122d59368f28772ac971a3423a56498d1a11f2b23c23b04013fae064806902713f4e4d68e718ce626fa451c9fd1fd6228c7e9821f1ce15746ae89036ac8b0e9c3c8964389de06bab20c36f0a8958fe4b2829cac7b1d843c34eaf81623abab1dc7610a89288e24a8489144554962a58483086e5494a715639895a58daa6ec48129b958de1fd83f929c1404e32f83910f053fae4fe8e791fd608548095635847a5832b19c18911c158c628784daac5f0a0c333562d98724c1ab15ca0907fe283ab14ca3107fe2922315cf7f0cc618ac3ce53bd882215641ff8153269a15ec43688612779589e33796258bee1b2a3bdc55d09b5135e26b840e8ee71dcc28c877aac43588460b562387464ca290fc3a3243d48069b7920126b958860668a94a4b71464293925aa96b52d49aa561f86120dda6efd6091bbd5876020961b8b9e103ab0ccad707462b224dac9b5136e16baa5bc5eb044e172ca5b561184ba097c0049610ac2f07ac0f4837aa9f70264a7d5615898e16ba80fc053203d225e0ef8896ac2701640404de385ea0d626efcddf1bc5252e01f894aac23165c100560f81320972b06c5cb2c1700fc10056098bd60822b03c6d505e1579e2f5833b0411381670283cb2bcd58160c6931ea0af172c1218e1d8072080270dc2371c39384617a83c89c13167c3334deb84d6415a6efcddf1bd6087c7084ddf8442377a6f1ce091bc6088c70d55ef87fe2d9aaefc3a719b538be18283428f5316ec3d4478b8f160bba70ec5eb1c1b01641064df78c460952295c5730ae238b41c58385078e0e441338315062e0c1418c852b2bde577a295c52b09ea48cc2b885731c1a38bc6fb8e1d0b8200c436a814503ea1fe440d82ef05e2581492491b1167d58162b8856d0ae6325c64f8c9919422cc42a994e88fbf05843ef4ddf844a377a8c6d18d03e9580e01681f4ac03336466895ff8ce632e2afec5f1041157ee1d48c7cabf30c1c1bb55f780be081aafacb31192a033455655f38c3e1942af8c3a1075231baaf7c5710ae657bc64883a1165d57be2b8857307320e6c59f55ed80b2082aaf5c059040d57a640682c09c2b0164709c5eb0415381e70995e91c0e088470a55e98436084c7084e139c12386c10b8e12975319cc5d455e78ada15cc0ea55e587420e7c1cd8b40abc70ea41d28b52abbf15c42b995d999022cc41d38ca0ab73013cadc55d7845e01642f8820aaba7024c12a55cd8c4e0952ae3c0532b73178410255b78c4e4102adac0530bbe0812a5ec6352979530e04e8692a97b17c434a488b91162022820c09320820aeaa2ac5f122954d2e134933d804e42f294dc06500be11da8b3c62f050645aa89ed1250ca1415e0479056a0df00b485e50578c4e0afc820c80d04a940be02985df203f0afc89e8204a03316342c88650a02f023c12a500d882212242344a25944e28940114ff1806a0444ad14d95892a12246ca4f7f8c52198a772c50f0ac21bfc9164ec58d06106423a4e6f890e52f2736c5c50b9a1d22327c5b10c9d296e02f959294670e14a6143b382e20ecc0e481c493033b747f2827b20b1259612f826501320a924a6c03b277d251e31785d1050e199a481c285007e0312198c715253503b69d3875b0f420e34198894701da005c4b287870f0615842af894d06a2564c007801d06160c7495786931cde1af435f83eb059e0b640628ec512f22e744c08f7f1205253694393a9071a25943c1894701da1d6c3c385610dbe157c2a38713274e0d4452d894d12323b94519496592ca15844a380ed001e169c00e859b071a1d6c3d083cb1cda3fc433380c512021ae41a88261040254a27f8c9650ac2251c076855f0a8e4a1c38993a9274e197c1a88a5b134e5774772950514813b96769950512a9296e4ed8a43145a296ca2a8a4e9cdb25942b0894701da0084007815b0efe169c2cd838d250e1ca43ad87a1274e0fb435c866705060a3c9488303065128ce4e9934914752466520934913a904364aa893b123204345194e658aaa) (ReplayFast.packedGroup 6 0x156c41097cd2f4a2234447889111322bc48db9253108a06b40d2817d07ae03d4034975515555f36bd783cb02c2060cb8b91ac90435ebc17a92d506564c5c4108f9eaf971bec26357c9873248f2bd3c4a1274946367e583191f59295e0a5951290433eb42ad818303c60584bd38319231a0c540a8814d10423f2c7bc882310361b9c3fc81f305520f5c41d883d107e210c57891b724a648ac0d681a502fa5e94026808d14ae1eca8c6c319060a0c547e58f9f1ef21b9c410803123195f1e18b8facaf8b0ae41e957c3870a3eb2be0c64d016a3af2bd7d71f2f5d5efe15683d2af7b4bfc1eb57bb815e0692bd7d7af2b0e05849468cc4af730abc1eb57b78e6a0d62bdac05f01c95eceabc80beaf63443c34284a90a5e14c423a85050f39522e322855b0162127c0d287e70fd6216c474948aaf5f46c41e5873525aa5e9c0a88fad060a0c6418a8f9f1f963de441086e710361fe40f981f50422099c1ac9317072551fe240947ea87310dca1c8454af4f4c9c91197a6af5b0e8438a81612d1e496cbd4c88d2f52437abd3c1832f4d4ab62a992acaeab060c0d281ad07ae0294baa57ab8aa6486abd4c51b21c95e9e2ad81a2af4b153487255198a9a5462bd1c39d18f95e861eb9459107d52662779498af3f0e64647579d8aae1ddc2918452af374ad40d257999f32398410f8f78af2f1c4ca185497819a10dca4b81a4af2b4c5c63e5793a6820f5aa2cc5ff113a51642759272af230a9c365578f856a0f5abc6c4af0b155e2e058943b25c15e2638c839d225d5e1e3428cb8af0b0e641e8578385660f52bc0c7151da54f4e24193d2aeff1a141dd55df8752577abbbc3ff2eed5df63e98876aef707dc194577983ee0a92bbbc55109995d8ebb18544aeeb18ec36757738572331a8c7c285231d5dc61598bac87771cbc1dd948caedf173c203575581925d521e7c2a9079d5db63ad976b87821e7aa99c5572a655da638586f90b5d5d9e2549118a65b125c99657658c923af2bb1c767222e0de4bb0c63908815d7e15c83d6aebb121c434575b819a10dc2ab856b031a0e643a981b12e761fbc273887aaeb344d4152575787fe4b62b64c6e92d915cdeb9b845aaeab0a9c09c57538bfe4d52ba8c5950d1d45b6286916cae9f0ab4611551f8932043a211c42309e115ee2a885ff2a3e15ec87b84eb119a49caba6c7151b015d2e1fe877aadf71434abc96faae93232c9395459913a213c3a0945908595d1e15c8cd0ae8b44bcba1c83f07a95d063208886a83f1c541d0941ea5b33ecc8bc8fb88fbf1f7c96c87daa21f1a1425494ff221e160ab9dc56b2e75138e271887aae7f48543ce573d8e5e1e72b9dc437019a121ca1681ad09c65ce643d87eeae6f0ff4b9ac6df2ca1464e03b85ff02fa464c3a0573384d24002b98c74d0ea634b2b97c5c50c255cb621b949aad4b155cb52512f913a494c41593551c7a05e40be8333066e1b540a2912eae57331c1578c1aae53331c15a8bacae4f07dca97512f85e244bc44b57258dd21dd240ec3a11999200e401881d05e138461bd8e1106f15c8e39687a4ae430e7463b571f8e2a0e843a6879111ea46ecaa0568d95e247fcb46571d8eb6553ab8dc24f0535220e4338882ae3310dc430887d09c64972692d7191a4a0e846a9571987320e9c6c2571799320e6464457158b2e1974132829eadb71654b6d47338b4616ac3999682ae27166c2d18612ac93168c1fc85a707f65922b88c05501c95c3e3008fc4ae1b47fc3ca570b80ee3982b84c0891cc156ee8e395baae0f5b9c67157058b9a58baa0fc73b11962bc48ff941f263d5c0e03a87de86cb07840f18364ae0316742d48666adff081c10480630be95bf6a328bc6adf714348b693d90ef55be68b7840a8563192415880b31dc15bde0518264a7cb16649f256f58c5e098ab79c1e503d20a6a22ec6491f8d115e22b851708b95bc6b7883a707463452b78cd530752338ab77ce3d2ddb523ca3256eb8bfe42c2b74c3b12d3e161ab73c0752dcb1804a0656e1adc2173c2a2876b0cc55b8e1419290adc3173c3168662adbf18bc33156dd8b8a184cb6dc59f0cc55b663178264adaf1c540b087e2adab058495c5619ac320e9c1d48abcada7015404056c98e9a5b22b68c5970b4a1c4268bc7191a2d5b3e222887cad9b1d4c3a68d58ad971cbc3d156c9aca64f8227ac4f50a895b1e2e685cf09c15b1627c87a4925715ac49556c3890656bab60c71902ce4ae2b5fc25906f15af631d82a0ad7753b447156b9895a11e2b5bc5cd0e215ad6199833705e2178c2c954d38fe2534ab59d25326455ac61f08facad5f1d6c3c356ad8e2a1f8ab55c3b10db95aa603b8abcad4f09a47bc56a58ea654cab51c6570b5d5a862e48b9f973e1b2a68bc7151a2d5a7e27c9430ad3b0ffc85253ef892a0ffc9f78578ad3712dc23c51178ae21d9c88b8378ad33496c3c848df91be1d02950c6e9254159c61ce839919d55796af2967116c15a5e003800901c950b621b80cd035a50b423451f1874247c4b47caf123fe5a3ab4ac2ad07ad5a4e0c683990fe9522e3bb851929155a463228772ad1f0e84b46ca9d0a4e4c7ab45c39b23525992b44c437082259f2b43c60b0c1e48e2b42c7190e2a33dab41c3f90986142ab40c0b90176008a839c5970b3e18627a7d05320ba132c7a74f539ea641cc2659078ace3))) (q (ReplayFast.packedGroup 6 0x46d4c0c95870b1213e41ca84ab0f3a4c7c33787ef0fe21fcc87b925310ce3fac9418d629fd751fc6b78d8582a659ca508c75b21e921a65fa8d85142221a49898c9890d32fd464c813b2cc604ec386818302c24dbc4468af1035a03244489253111e46dc2b08bf52fba505cbd3814b09c20ff47f597eb10d13fae6c5935b1a4d21a624a936f111e215c2a78bf505ae04e40a080a5095a21a4640935b1aed28466c2816103062fd450893131aca35e40a983ff2ce623444368877014a02d457887bb182606b40bb82c91fd54c4e5fa981c942304ecb31813b17ea53b46b2855926261c342b08183029648cc27084f907fa5c5c98f87f1113a213c5088d830bfe125c9ac4a1183562844bb655b38eb656ccb2d54eda6de223c8db813b282e4ca41ca870d0ac21d6c0a593c3aa8a48ca989d71711d936160b08bf5262653b42ac93c317c25ab46c253c397ea5f6a9c1c15328f94c4e09d875b17ea4c4c9c197b6a62705849e185ff30562f846b287e300f6125c2759312b057153cbed53c39b061d6c9e19328b047111ca4d581d82c2543464b57b7b03a4f0e1ca93c32f6d60760b08183263e4ca43f88c2f1af14e0ebdb8a118eb656cc397879f0f3a0e549948a1314224e0c17c9214af9b125c8e58673086e1044432928f0a3e13c2b90d13509c1596eb2d879eadaf362c9d78d26a8bb1c4ca2e54ed9ada5b5c5ed53779ef2084c7c25373a3ea434ec1183d099cb0ffc5144bf58276434c672818317ea4dcca7685ff26ed53b69b992a3030647c428a814b02a6606c6e3537387420e741a38c7ea45f451c10250d399ca434c40e9173830605848d650d3a6de2264422889124a6223c8db888d15e2153c0c1816102fa48bc0d64ce582761cd43ad8ce50d2e17fc8b9855f1f8a34268e3972f21a61e02672c13b22e64dcc2af9819072a561c951875b03064b5467283870f0a4c7c28a81530dbe1fc4a768d0899cb3394aa58d44a6e760641ca95872546060c98b92d50a2a054c6a25173a6e660ac09d97211f6260748b95373a6e604ecbe4981d2f994dce397813b0eb64dca26bc04509ad5a3e38a968f2e9160d6250982ea9331c64a4c5833894215f2c18c4f708ed60be446857cb05b20e4404582b868e2fd2c08c719219e5266a479272a8cf136c9ecd3d924654e56208857d111a2184a33522f819201a4917537787a246b4a4c883ea68b1c549bb52bb8e261e925facbf52576060c2118bb4a5771cd409d93452546186c5fa8605257601ec9ca8c91070e3e9a9a2c18308462fd49a298111805108e0b0856b0e2a5a3c1d090df11961f5498f851f0e7e05f421187f0b0232fd49a28161030601ec0be87d515e220740d753458a9e5eb426c8bb497eb04ec39a93452546606430d9587072a060c7e285ff0c0a2fd4c07c1530a294d1639a9345262e0d629a2c13b268a60ac0b0980f2e2e6042c15d7c926de22449c28bd30bfe05849a18e69179e5e9e0a585612f4d4d160c1875b0e6a0d64397879f0f3a0e5419d86811f0a4ca49a292d517a14d1639a86051f8a4d1430c82130b963de2c14ce611ef208547c248cf8296233a917d22f07ad609e0b3839d03654c6698c9232b04b07ac0f38342b04720f48db9302af0b236cbc25821a426433ac0fc39d18d959c61d09670ad4f5a9c7c652a38abe4a8ac0ec3871f59606e386916cb03346d427c9286b02f1b7c8b65815868e5ca2c09c2192b7160460c187f4b01f4b546a682b517a1603630082b50d65602e0f581e906e55e2686497890fe14afe38692bea45f0a9c91758098a621e7ac03c411090210bac02c79d2cc24852c01c5cf0b9a48b2c00c17b2fff4c2c99f57fd807a056a09dc8210276327abfdc86b0fee06b2bfcc89d26a904ee0c192a91042325cac3813aafef0c5c18c9232afeb07dc16482a4afe714c4bb557f18ab65fc209dc82102763262bf8c64d2fa25b7695a8776827704ecb6e57eb80d205f2b6ec821193d48c67e396dd1f8904ee410813b2f4a224444e97eb068e48c467697531acd5fbe38c93b2a4635e944489253111e46dc4468af1030615340b0817d035a01a406492311d7e04e405a97ed8592304abf5c7350c363f14be0c5ff0c0a2f8a09dc8210e6a04ec1ac97c12f4a2244929888d15e2060c16b816102fa3fac0d657c1af4a223c8db81830a9a48c209dc54d068e5fac24a8579111a223c4488af1236e494c0c19231030605840be81ad00d2032409d81390d8a0b44be08c12afd713645ed57e9a9ee5222bf3c59f0cc95f96478889d0e715f8e9f091dd2559438e0b090e303595f86374897aafbf1bec17c57dd82c2347c9d78d6cafb713645d2457b892e15ea2c9c59305dd5f5e1e9971fa6820692410d7d7068e2082a0fc18311a12bce57983ff15d92086bed971f10420584a0f92bb2d1e1b7c3ea932702964a0c8b68bf8afb75c7c41092bb2f5a3002ba3d74715715c7e96a971e8a2f145c0d2571fae3e5f5e41097d6afb35dbc7e357d7a36231f2b8fd71f10425f5698b8cd8afa7222446157d18ab202d40d257cf9042332abd7d7a326515d5665c80cd15715c7e6478821ae3e2082a8bd1b118ed2086bd788210306545c0b097212359545e410855b03065e9444791b7034a2264422889124a6223457891b102c20f5c0be951700d25d5455457cda66a31b2bc4c1612f11208696a81610306) (q (ReplayFast.packedGroup 6 0x1a4434791970b2e48e2b6cd6d90549462eb6d918a8e13060c3845889a6b6302ac43c5590ab6367a6efcddf2dfd46fe8df916cb10b2eb41548c1ab1070ef40c994310dba1424a0481c69183155c05888c12911620604e8264b0ff1244ac54ec780aa020c00480e8930326047635763877a064c3b385712ec5536623894d8886713b4219561f89323a62a03cc0f02ca304c8d88b1b280e22749298e3d02f2514436f814b183261fc8b68c1aa80f303c60991b11636064c41f87e51122238c1e883d725ee4dbc1ca8c231836587c0a58153183214348b6981b0dbe3084a03855b0eea149c0d280ff152a072cbc688f2ac3f303c38c816502f24ae43eb86df21ee1d9cb0f916d1832497c610838730d1587e18b961eb0ff304c9b7889124a622741ad8193310261fc1a38c0f02ca1c644339355274644bc61185f700d20e543b3837730fa01dc9d98a95183a0b5c183824cb103153c26c8b9cb0ff304c9b78899108a0f5c15383d1072a064c4489253113a0d1c607839f26aa4e8c61185f700d21d9cc3e8315049961f6ac98a5b02de071a96dcc1b181e307c96d8b1ab0f718dc13148eb8e9a0e840c187f507a613bc47558798aa656c2c3bc55b236e47bc9869871243561d63f088dd30e74c349dd98718296605ac37c68528e161b623a847908360392c35d11f0022082a7bbc22120dd3dbe02c822b010d26067b7898104ea3bba7b7c27b04ee3b72763cffd1d8e260279acf771e6a132c7b7441d8bea1072c34c75b242d619e38f8336b0cb18dc12f58638722595a96cc86115e24b62c30c5670a96521ac17c5610eb61e02a76c3cb02754d6639787a4a5fb037cb3a81cb0a5e14cc23b8507037d219e44691ff2cca224438a8165073e44ba274c49129da60ba235c49109d2219c4469358835b10dc24380cd0ab202c40c181ad08d61fbc3f988570f9e4bf2c2fc7670f3961761b68692aeaf03c4c0e84a51b054e1e1cf91a92cd14a06058885089af135c54a8c1501864a0226bcc15095e4a8c3368c2118321ba47e5815307fe3d1426b8fb691e730749c38c23182a125c2ff88f3182e12acbab48f3892e1c542b4968908225f3460888f302ba05841ca90cb16354e1e60e8c1530ba30848da875b0abe561c27c858918321e7423f84ab0bfe0ffc3378c1728fe10449c3585d983a6174ac38c18b0bb4a8460a5757982a19b4bab8c18a86b12bc9fb52e585724b94a1a569f8c5e45aa96dd4f51846060c96d8c21071a03b43ad839522d2603c60c52dba9ea308c9098c1107625a7cbd2888f21ee497c60c889124a6059c44e9355242630441bf94f518460ec4446929f0e32560c95782e725b652c2909d46524265e9293ec54f24f9616e93e8c0eb0b31ba48e255b182a623b20d9c3a123fe2bc40d95359a6b206c2a76c86115e256c29e8c0cd15e221849e883950f4619bca7657fba7a22234bfd56f7911e47bcb38c54d2e995796b3895e4aceb072cb3a409f8a82027a9cbc111272d18e631c96f6a5db4bc49764435894a10d2906c54d241921462408850a77b12149de57db8a9a5f6ab22c18d23fe2bc43ac9644b0af0e84339984ab0ab033465b584d8be2466ac20c16730815fee248857caf6b0274bda446b819a5fec235446d819a1244c268579072a22343d28af110c219bc2365853873a31eac28d41d3091493e1d0924e89d312449e841b3836206cc29384e8b09f128c2be584d892215e49e8888c98cf319c41e48eb91d620eac25caf123fe1e4c3ca85272c853b1e13c8ec6b09322342bc4a8980ee2a22791c74d0eed3aa675480ff1e455f4ebe986ecacbb1e54275965cb0871f549298af11122610ac23c41908ed611625394aea37748ac8dd9843a1ca146c98f58418e3e437a9cfc07b273d5ea600b801d07f2039423b53d190c22bc406681b3036213b49e8568da4b6058438a968d2f5160fe2e881f70ccd60f60678677110d60ee01f918eb0730324aab58378572322aa72c4c329c95a4e0b09692ae1b5c34446582b8ffa41bac0fc5ff0d55607625184a115b95fe62a697ddaf4a5f6e8748776af6f0e64c0f574d8ea65c5e3238776adaf5acc44856ad87462aa2b42c0892aa3186c45154638876221a9d2c14b2aa1295e2ff98330942224452b93a488db11b42489462ab630334a76526b80ee49aaa76d46308db13b423648a58dc22292a70ce6312f951a62b78ec524e316bc87f9270a6b3146c2bc43b58e5e0ed43d15313886e4b66066946890cf1fcc5788867111a56c290fc4ad29c143d6096812b0da53ee620c85c29d2b3a5480382152045358e1c882a091e719cc479925c97d318049aa486982a6134209dcbf519262fd409d88692546358c87a81610ad62fa464d84970bfe3ee438a97cd068e487c25592d907fe33c4bfc94d2a43f47546b74fb9892e36041ff93bd25b212ac6bb4be9a6261cd430d921f17d2125c2ff84ab1f714c4e3f191d52e99487e8ea8d7a8fb318043ec9282a1eb21a46b181610276157c5fa850d21ea35b49d7921f1a3d43d6434850d0276157c87a921f8e1a5944a3c85cf24ad43d633684ab0a1a358c0b0813b2546157c5fa856b2dae4c4c87a96852f9a34b490f8cf6a62735dc9d78d20a1eb2fd409d92a302c2358c2b5866d095614342af8431068e2fa65f48be317ba1c54be64febab06534a6b1c1610276157c0c18bf50eb6) (ReplayFast.packedGroup 6 0x449cc4799079f6e3da62148fc49d6b02d45754eb39ed23ad41348eb29ed309d41358f68b20b4b6475f8f9904d63e322d2c5a50cd5640e26580af15614b6613380c28fbf05842ff84a500ee1f7c94247c98e3244ba28bc0cd030602bc156810b0f921f2c96c91b70a2d5e4ebc9819eb20320fc427925331ff10cc94258fd8f8202dac7dc50f2465365e2448d96b1f3072c8fb558382ca560ac25c3a13095413e2a78189015e413a038c05f01d100160388004b1d363a4b3958f7871e553ac7ac39d2a9563ce2aa8153073223b2982c723260962ce39198b30e910be63ae82f8a9935324872534d82a64d32c78c56126721bfc7728781008a52aac77c1d5027563b6a7b9226ae1b5c349b758eb8dd2478ac74c86d10c251fac73c723286163960e79106b1c7157428687072ca25edc92b50df82c2060c1d090dea5cf4b9c3bb57378fce1fac42d88e90eee1dcc2919736b1c35f442939532b1bf0b34ab748698aaa21a29b2c3d726274bfc0bf4e6fa6ca067a424c0b126261f247374403814e1e9c4248402b1bb00d404198db802202fac6cc55502a6068298ad315033d635e0e6936caebb1564058975cb1ab1c8ca194c6b8ad2155425c8189260e1d64635581180ee4e6aa1ed369287960262b08544a41b060c90657e783060e840d287e115e247fca5284ef27bd528637494a0af57179c30b487f8ea612e4374887f11ce5eaaa4bc1830162121ca4b4633a6261f82220c63308815d0e92997428fa31f4442157b78b921d22bc4c46f0d21446e3919809220d3a560c98767077a0de2457d1471016446c2c888ae83db07b47e8821d1d2907b60f682231d29222e102888b0c0d5c8e38a8794ae070824afe9722ad1f197cc555631877a4ea28f0c5530dd24782b10d5290536304aa96c15300f61caa9c9d39321c954ae0a5916c812f025c05f540783d607a41be53fb85722ada9d0c2a9175d3ade75b80f31ca94b46bdb8b2d072e2cba7c3cf871ed53f5e1398fd6a4cf1654bf34f879f0e09bc75b50e3ada24fea1aecc8116620e8c637432d86ba0cb463650898742060c3a691f509de46b260dc4d7183523ce300970289af23cc60f926721c6304c26b908903962c6c4798c1f0a22060c1ce90c92a961fc460c92530aba1c1c919814b2a4142264798c1f21120594933c349181d422654a9089223230640a98c1501624b440cf508989ae2a544798c1f0a2211fc2bf8077211212a460a8c170ab202c420892cb10a2499c60c83fd0fca1dec988c14b033d42268719088a59710442b384b902a61554a2081770dbe1f543ed887922161c4c99f85f70e91499e4279253085e05dc1fe814b02a658c460c50e391e6307c87184d7039a2c6c0c18161039e2a5403b92cb1829438e26b83cb1202052c849c70722d923ce26b88f30796240488c909324ce303a849c4d7039e2a5403b81cd1636060c871962109524f7460e48f39826424c4798c23262230440c493a1181e05c43979197077e4e042a196cb1842071c88492a918314e860b29277107a20fc8db9307183215742869582a62323cc6119317280d23ce26b909303962a544798c130e2a4a9c6089311183244642ae850d095230540618c170ab202c403b8e3f10a262a41fe9331863e5942988c1530aaa4b1c9628c210dbe47a62af8761070e1e12849c8f31826135c58d81d125aa060c2578c112f1244646078c19262e054c61183a10a2923ce6098c1d09ae42240e588f2a113305460e8c13152a0b8415c931091e72c6cb4792d53022308c9988c1089af23cc60a9587183215441ff84d7183e50d49fb8a95095201dc9408c1689af135c479cc15183a422460f88f3152a127cac38c190bfe01dc847c15323d1422660e8c15239a4e846104ffda62e61947ec879c8d3f3ff434f90850d32421a7fed089211e1a948494fdb9fb654b4a9590289fb73f947fe826d1fb5634e06f83b2a3cb1ba49dd91e52559634686e8ccab19f06440df55bb8eb656eac66d1670f05632e1d880ecad7f008c0ca96bea57b196c95e506f8b7a09ec8375563839a558a944c55b01623c8c47387e910ba4a22c64c86123fe497692e84eb0f1d631e326864518a95c5e2ad9716b18b477ca9e571b831252241b080a52e35630e87495aea1b71d4c86d58638cbe618ac60c8db07a562fe1cd83d0b17b1b7c45f58bb87225c72c5cc2a106420a7ac5bc34726b162d638f839f26e50196032820ab16747043b1946eb163153446d9276b15f1c548fa58ada12e4004138903eb1571d841c48786b15345bca335861890656bcc30888ca6b34d6439794550685629e15e88170f5a571a8afd15f115d629639187a2ad8f5b1ca2484e0b14717ac8a54a8980f62a22ae9c6232ba562861338666867f13ec19f8062841b3e841ae8f8880c7231c10680630a15449689281f4b13f3db47c782131ef9627607b8eb6b137004400480808db71a74af946d78dae1b6c19442ef8e8e186a0f9c6d505dd00c62e0803103e520264048811040a000c12a589982e24d64c4bc543038d62561d088ecb12703c4b84c0772e1162461db80ec831f063c0df524d8c8a156c3a691cb249a218a395c72b2ce54c4e4308af103064c4aa1cc55922da59440a583fd2872067a97ec4ab25f9409e7d890271f3d623e361861ab11b085410f9014b1173a1c2149082adb706a42f880eb2b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x3bee1fb91192c563beac4bc3bf232e05c4c4b47278e4e0d4c4ca59a187ee052c0a999a1149166de44696c2b3670d344c45473a8e652924a0c3f7001e008400e801712763b944a059a5b2824c32a4dc437031a159c2a8949b2e761fbca268922ae770584b9d59919412073c48b58ed8ea6156ca44930d0eee00ac0479137816e44dc6fb56838eb21d4c53252238e4666cccca4a25a44605945125223939e2434cb989cc944b06240078021003a005cca18ab1144a4b8491192848e4f5a0c4cc92d531da1c9ccd299b90eb266449b599b6b3730fdc5248ee514c966de1fb99bab34b4c1c0a987e5236e494c447952126de62fc52c89df02e266a2c5fd307236e20f4c5f58ed8e4e0fdc0078021003a005c4a2894107363b9449d9307236e470e41e83d08e4f1c9c8e199b91276223ccd8936f127d470e3a985733322470c0b899a5133d470e1fb855b337a63b44e789d313be052ccdb91c2b37b492cc588a58b3231444cd89993149249044e747278ea6154c25c856703124c1c0a987e10fca46dc8ff887d24a620f444784372a424dbc49b8727317e2962393c7530e4e1444cc889cc8e4f1c4c39389df07361e42b41c3cb06b61c8cb4192d5337a250ccdc888f26de24fccca99b102ba650c49d59b987ee46dc8f79307261a4eeccdc893ab37b15c41fb800f00421d6c77281991276056c2af815303aa3d12cddca551dca28eacdcc14b336f1b7c8995683ad0666dccdc99bb260e054c2aa91b731da223c1df90c727522952cddd9b72d064c1c8db888f2f4a269acdcd9452d0566de391999502ba650cb4159b58eee0bac04782730c4616e4592c6ef164a230acd9d3a903764732b41d683133d63b6c7689d2ad071c8c28785712d060fdc28787230e0e48b426f83170a623eb40dd879eb3630fdc3839650b35f49dc97f9520b35b060ccd5d225264d66a63939994b34f1d84ccd59a58a1e1c9cb4159a383aa2082cd0c50f333f1c1c26f599da62e50ccc9f599b8ae6064ca725999aa8e665e3ad8198b32b15b42889682b19b0724c6659938e4e66462b981712d0514de29d85370a15663e7cc821b1f09662e3b0998a9b772e646d499271b75663603d88bcb3174abc3c3598987060e043345987825a030acc2c0b5015e2bbab51c65d2d4520e62af8582902320e440847c78c3e1f1acc1c5110e91660684184511de565fe311966cb2fb0e2c7d6597b894e413a62fc77111c6227462f59798fc24b829dbd3b72ce565de18d90bb053565d607a8e36909710441ff8437300e212c234597383120ffc05888d182a62342cb8c3e12b3550669f086e9283165be3ac93e915395006a0083f71dc965b69ae8c22b2d719cc7e454018a1e500230ac31d0c2a0802cb4c82b30cd659e5ce8165183665969b79389112163360c98761075e0e0c0e1837706f26334ab75963a3fe46dc98191fab1ff635c27d9264b0330ef4c0c5745873e059494296770fa91f263e4883eabcb059438c839f2d165d12939c3c52bca3ec2684c75b1a11119e208848b0ce6119ca0848d380ee17fc252927311a62354885919131fd658606490d085f31be417c57d390d24d342df97d2a783059438c935527824e8aca6d94d217d657e05890bf21d6067a7f5c1611fd559768ff88610ce6124cb2e595d81924b02424c4871091656e24286450e9a3c8c33998c911b9138e3a68715090a10dca1b867309c64a3ab3ed67d09c7138c47752898c8a127c9445237807a48dc0ad5959874256c2cabc4a90b1542e632290b8a79715549e5934cb2ab072ca1a4633830618cc99b56cb877e5b2aca9c87910da5dda870d0e125095d460b091d4a2a718a4ba8945aa193155496b4a698ab202c40c18a69219110768a9841ca3cf0ffc240841123cd5df60a980772ce65df4ae25951a2da594402293beb29f468c0d7594da1d64b8286cd0d906f9652e11b8e14aeeb19bcbba4177a44605daca4c3a51821651e3078b9cb28b0594ca1d3073283488c941582f8e1a60bac9fc017004205ccb41593d82ca64eeba1928490a30ffc42859398ae257f4b7f853b28dd64de16c83ecb26b0cecafe593382ca4c8aa00cee50dfe15847319400b19b0c2cc665931841257f42f987a2b25f0824afe872d25f543ee10495f7040e168c00390fa83330074010819929c9423e03d908eb25b168430c592b87c203b2a57c49d295d55260e79548b25307348fb55b18aaa56c2c93c559292d4b2e03b92cab24b488ca9059238f0e0c643c059218ffa077228ac1830a29647e36f9348a69f561c9a79118a4db15843ad926cb23b443c342991b8a6251ba9bdc48926f564668b4831730355376bb794dcb22f171435a8664b22b18a435c8666b0db61b4075591388ee1a52c88c5c92891643e09780c2b21b451c44b47c78d36178423080d50cf620e43e3590b9f5a0c54c858f78ac0f015c04040bd8106004405e488b8bbe014c4454145828a581a8c2c0952309642e1388f8cb213642475c590389963edac47c5df11153e6e8188f9b062a64227cdcf9b320a099c2e88e612c8f00e4b234f9b9f3640c67c6826f1ef13e267c4826f1ed93e6e18d8f9b081a0c547d18f3b063a640c18a8faa9f3740c41918fac841b08347cd5031b20a099c818988f1d6b02bc75a588f8a1e0c6c26f8239224d40c6c828267311e40c2c84cfa904e63e22c47c2390e6a) (q (ReplayFast.packedGroup 6 0xcc6192951913320fdcb2888fd0dbe2994b41867306610c96a8c8999000a50ec1ad83f7003a005caa38f5d1286291c3bd96512b0e0c940e7892101ce53baa8cc99928760fdca8c96552cb21fbc8f7953d144d5966002954706b60d14aed551983120fdca8c96558ef659440a586df02e954662ad85671492138c513543b801e1324010815b021a1c9cb8981530bfe3d8a7aec55f0ada6662718c5a70b56168c2cd89b492531ba451d410d821a269c002835b133250ec7188f5d0ae2624407693a70eb60e540cc8561125258143f88af124a62234b619255939a51445134929b12224dc49492552d853d7616c8f5d14625b0c4468af1071a54644a295af839265c41f65519a8ca0d144ef4f5d932e1d640c498611c0207247ae4e31a6de38c4a4dc54f09b20d444a94e318a9e223c8db8189034a223c1fb8e311122494c44e888d0ace526c1a293c113b9526e44783f71c6202d461094978716389a718d1ef236e153c0c48753291261843bb84511c6150eea1d890a9253003c010801d002e62449d3893b28a224a2a1dc999092204340078017010601dc2598e989ebb26fc9ad8926821b00144cc800f004204340e784af2546561c0ad8f5d144e47945174f5d933e0fdc24083ff02a63d72086c00f002e020c00e80bf021a0014a1d9497039a249aa4bc00f002e020c010958702b6525c8f58ab0a92f0fdca8c543b926e245c0e6970a821b00142b6835b133206ac0c6810d039e37d4a1d81990a8e157cad79511031a4aa4a4b8920a8771d2ca1d875b031a526cad7ca2f2552289aa4dc18d2a221544b9d890aa87750eca4d9511b24e2ac2a1dcc35146104360d58005001e0084ac3815b28760a9c16c82d5021a53de0a98f44a87750ec00780212b0e056c0d5899907ee007400b94f701ce020ca888917156254661ff8f3d82a63cf2a7bd43b0356007400b84af2ca950ee00781ab003a575405f84af000a0b3c007801d002e0d4404380ef02814fbe2ff860512c54cc652486e914c9477e52086e914b93c667e98f18a14329944ef8a591462292438c84830dd254626edd5af29c6289a527c491091e2472516c1f70499247e98393412ebd152641e9276885f53dc98341758ab64c343f588e924350016393899907ee001448f8a2d02ea15842a48ddb149e10bcc194ddb800a247c5168175134e26642a48a358ac2295a39bc56107ee4f6a2a4c56107ee2934244857d085f223c8db854f244e052c9ed4175923e001451a84b11bb61c9cb8989990ace0fdc8ef8a4d148228ac20884b929c61524a3e83ff27de223444890a10e6e213c43c8175085d477e48f8005146a12c46ed87272e260fdc2ff90a11e2f265c1ff899e99cb339451d4ddb8e4e26ca516c005123e28b2530c6e9133d28b64d687271332376c5278a61091e562c44791ef2a7a28b26edc7272e2612c451a96ea923f1c9c002899513320fdc6ed8df31e2e247c4d985ff23be291c98393430fc9477ea84899e9e2f247c4d997130eb63c5cc34848b0bfe477c96ec39109ad477e15792dd2f713c5e2ff83192121247e6fa8a41123e28aa6fac3f71be74cc43bd4ddb800a26b439389b3132a376c95392d51289376e0028dda9be3072cac396289bb7169c2d1868b0e4e5c4c4cc8ddb0e4e5c4c00780170bfe3f140e58923010601dc74d4def82a63d8a6edc673216d298e7e18f170ce603344914a25b37e4db2002c9950e4e2664002965890ff01dc7434005800a2894257911923be21fc953891f149128962b6835b144a4e2c2af9996944b12bc88c8a25144e062451792a9145928962409119123e4b547df81cb1275247e2ac846890ff1564521846987fe133a002c1890ace003c00e8017017e00142348a2d123e10dc2ac8a2501624b8453087e10ea621f404180771bb511a6002800f003a02fc20883f7132e10dc2408559144a21fc3bd855d0a1a052c9a892270fc21f94430925328fe11a433780c93132298ca90890c94c71564065c189019521fe2ac84370312159c43f80b125c21f843f38df510b6291c1ff975c90ff2ac443f8920944b15b41ad855f0eb606649c08a2511fb0fdc3869650800b37c400288fd254e28c247ec90b0ab206241fb92e10fc21f9c8ff885b2cca5d74b14877b097f052c065c07711790016007801d017e0624208856707ee0fbc00b88fd145a247c53184370902156405892e10eb21f84430887d2e3211a425e84bf1be637bc33b86750106032c2dd80051bb537c60c4863b1be211fca1d8a2d123e10dc2ac978aa877265c21b863b001e007405f81890ace50ecce1865f09ad670e2ac81892d06670c4918a6501624b846fa87e0b38715640c4966511de46dc8f792e10eee24826f8c63b031237c426b943b23bf477c516543b886e12042ac97d1016a50ea8efd2a7195d37c631d81890cbe5a0c8ef800f003a02fc5168df1123d477eb41800f003a02fc0c499c30ab237c4491892123be59926f8c559086e159c24692e101621f846f8887cb38732bc51796650ab6477e8ef8f229beb1d4c6fa887cacb326544cc89a7132e0624ce189bf2d862234430900d019251fc33799c53132596491e59c5af92249ace1d6c3111a47fc3ac839b0f221394c305483a9061942ce0d03f20be09b484b59bf89f2565c97d51e582a64792cdec4af039619b2cddc77b064e5942c4cc3bf3131) (ReplayFast.packedGroup 6 0x266451193d6819f1c5495b88be80e701cc49389b3064a14442b684630cea1e540d680cf144106b63ca867508c60c944d9899923a6060c47a88f9035a28c44428411285a248c0e7943491f3474c3b691cd0abe491ccdc81cf0dbe47f449141ad8f2a19d44d991d3064a06b447ac15d02ce66a44ef41ad8cea26cc8e98795064a01cc4cc800f0042007400b81ad31ca039c49199b1019a66840ad8f0e835b299452f83f70b4e166c2ae8a310cc619140d68923039e58a47da479593660d4c3ca488588fe4fdc240848d33211e5623183250f2a157450784b90a8e060c4cc85670abe287c3a68a09086e2204438962b26991e563ca846313660c9428889990b06221450788f5095e285c9de8a0891eb1e54442899908c62454066801700e6007407383f72c563cc2442c9b333620c923cac353136519d623189b3000a0d4c4f1451b87fe27a2248cc2f0fe1118e4d9834908c511962b683fb0986157cb1d446388c626220d8c1830361118e19289b3000a263c23189bf0b4e16ac2d1859b219e1fdc47b9669268e26d2231c005131e26cc19285110ada033e391999c80e701cc4d380cf1366266400780210a22664ccd8815b08c61194002800f003a02fc24898d5131d12461fb8a312c52668475744658a22664c231800f004266c40ad83f7003a11944e78153017e554c4e644658a22664c23181650e3e66c42b3800f003a005c05f808308ca4914513446582ca1c7c2b384b925064a643ea4463b36224345588917080305948ea418baf7a5482067c0731366033c4d38005031610042318a2131aa278a231c1cb239a166c2d399550cc626641fb85a32a8e1a2c52f8a651be239c432290aa880328c4aa38a08831765544cc85a70b461e34345899732aa072c8e6859b0b4e198ca1289ad217226da067c07313662664067818b08020c948e69955135a49344db440183960c9603989a68317062c0e58a288317269c28891cd332628bc92589cc819f033c51889b3000a63544f440cf80e626cc0028999137e033c4f99955336227ec9de89ee819f63544d94073936601cc0678f5d31aa26fa067cf5d13660c9403989971332034438f80cf0906152c2b381650af225fc446851f253103461a48988819f0d241ca80d113120e7c06740d18906152cab480c90af22234430900c819f07244ca4073932e00144c789b300e6033c49387232b2e4c84a4640cf935a169c2d1868b137e266433985751332120c25890b480e7249c4cc80051366288c248879506a6263c78b869707de05844ca80cf042226fc33b86750742496c2be91bb30862234447889111ea06cc9278857109e5a64068846508c6146c0c5871b11f6265c0be888500e610b4200983c819f05840678a3112d2152c03d8576819f05841f786770cea0e8492d857d2376610c446888f112223d40d9924f10ae213cb4c80d1019e1194231851b03161c6c9bc895311f222140be8073110e10042164795a72a265a248c99714462664337939488d751fc43099b6864b26cc002899912160c943ca943b145619bc23584e9125911ae3378999092225143919431072a11ac49b89432aaa51acc3f49458cde266424884e9126e250c4a2874d12a928ae2d385ab0b46166c4da8a2b1e0224b478b89449e033c044df8f178e46617a780c491140a1c8c9e8888d25ad28aea1d84910e9a249cbfd91f9074266cc4ca49558a966324c244795802e0074073890b0aea266425983f709221e540668f2f07ee3b9478b494187fe265a3cac76d07ee003c00e893712820ffc05f946c864b26cc1a98995136644cc7ae8999121612442ba800f0b4e00742d1854f017e526c19284b50d161e542bc888d12aa28ac4e6839f2cb9255624880b11fa63c023cac00f003a02fc2488a3114be02c47388f00864b26cc89989bf0aea3d74a4d854f121626642488579111a47fc19289890e3e0e7c3ca43259eba0c942a78999121612442bc8899108a223c42b888d23fe1a5c2ba949b0cee19d44aa8989073e47ecbc185230eaa265c1f788fb11092556007801d017e266448584910aea25544e680b109663c0a4aac9990a9e242c2488579113221141cf9783132e26cc007801d017e0fdc7728999121612442ba94e30c2212ccb4e8954a9c702c4783432593660c947184885910a16d42d88452a26763547ae432586a626544cc8005121644cc2a6849131aa15e4192889124a6538ca9c89dea9c712442a68579111a47fcb348988a26715344f492d7111e46dc42b91ef07ee02c4bae92e1033e149c0a587750dbe132c89989eea937076c8fb543b819a249aa12c67313594f6e339871f0f1d4b5e24883f730fe538c4ff8ee513dd3d76002898e9eb7060c619899e94bb180c99f496782ca21e2393c1932ac50c9600e801701d24b02002c727000a26ca086c1cf2b0d00164cc835b000a0c940c4854f021a123c2bc888d111e2bc48ff91b70662259c2a783f71866068c52e814b0ac24f6a619c54f25ad29765249891274e576a4b3c999064a0014086854f091e15e444791ef12ce54f4a4d49678a9e13641a8896686631d64a12410d821a26b2192c9a7021a0c94002835b001e00841988a5d11fa3d74520815b14be054c1a2997118f20e947ad433187ee4794b2a8a40864b2664002943b021a169c2d183250d160cc452487150ce630cc7e481cd1275))) (q (ReplayFast.packedGroup 6 0x11fc26184d70a2e242a274c0af2c9d130e2af968e8847157c1b7c1d10b110d9e03980051eba119c2368465030212bc88c8367084632bcba88a4886cf11b423384af107213e42af80051eba1d8423281ab001e00742cd801725f64a1c077836706de553c3c384d72baa645409e9529047e021a236c46d134e01cc00297ad137d124e87597d088db3d7498b89a70e660012233cf5d0ec20014039899909861a2c23398cb0926293450b8bf50a9e2474527846d2ff61cbc1ce8c7889273d7423398cb0d16130c0028073133204ec2498a13122a13a406693ed0cde059c1dd89ca89273d7423398cb0d16001426180730b4e04ec4cc85a31216124c34783bb134e5fec1ce898888cf26b44cc80730d1626fc4d3936f111a21848ff84668d17130c7ae85a70b4622143458923125a3d740028999001e008447e815b126e2884507867302a63d0249bc8fd0abe491c36f996b25662922496c55f142e491cac386df068a2462491c5a70b461a2c00281ab00e6266400e8017124653b4073891d019a3c62491c0050796169c2d1868b035601cc4cc801d002e04ec07383cb02761cd4b8985ff14c522162618a248a3713e497d44c39eba01cc28d8885262e269c26189d50e6a003c010971311fa056c2ff8def139d130e00291b1098522164428f5d0a3629342328181098601cc52f8423000922162d385a30d16146c0398999124619cc52c80730e6a0fdcb8985ff215223f4b1444c38a36130c7ae800500e626642d385a3142e284c4428a210d1619cc50b89238e6a5c4c85b48858ace4c5c4e5871902ce23f450784110972490ca28451b8a36130c0028f5d137e4c5c4ca8733a66a262228dc4c3000a266428d848f0afa2234c2b89948a371e3450b936f111a3f4cc2544c3800a01cc261851b0a9e53d438a873506a20d14aee451b9eba632c4df44c38b4e168c7ae98cb0d160e0c3b080050a36130c52c855f039e1e1447e89230dbe47f4524451b949a157c0e7878511fa247436f91fd1481130e00281ab1332003c010801d002e19cc4d381cf11fa039c0ad8f331eca03340a98ab088c72624a7a89be835b1c5486f4005800a118c0d689f3098623f44f78153001e00840ad83f70a363d82261c463000a01cc39a800f0b5600842cd89ff098627bc388815b0dd2054c7b344c3800a118c0398927035a27cc2618a0507ee594436f80ce89870fdc26189ff2a1237cc4f744c38ae60fec261855f11fa1d6c8cb89ef0a8a270c2aa8153030250ba231c885124e007400b846323ee1ccc96049219242291c51788ff80ee121c20883ff2795118e49b892d133201cc493846311fe14240c984652b2e48d47e98945143e2824b3d8a16928b1cd4b89835127de3f0a49bc99900e6249c23188ff09f65e344cc8073124e064c23188ff125a007400b893701d2558a49bc00f002e020c00e80bf141247ac48a492d933201cc493846311fe24dc0c984652b0e19d449689b692871b142c54937924e118c486c509286523fe284815d032611940e581bb11fe50c41fb890d125a19d44ef877b2ca21c649d2492d87ee492ca8480cf2e6a273a486c00f002e24844ee8a65073e020c6f348ff839a064c23283f7143e272c38c928d141e1dec9d2965088c7249c00e801708c60ef493a940b0e67072c0744463924e064c232857300e61cd4399850d08c623fc93290cb143e283c510839523c123fe0e581cd122a287c4e58a0f00ee05949dc446380e61cd449385730e6614341e58927032611942318072910b06b44d3448990ca23c423341ad924e06b40028489131d140e38c8966891301cc2ba85730e6a266400e8017075e140c0e488850a2612242be888d01d24b04a0588ff02ba142436f837f125a2434039999d266124b620885670e2a21e425c899e921b168c2d3801d002e03a4a05850928661a544cc8489032615d43b084b306f242d413090131fa523fe442807307de114a442c50303920ebc1fb801d002e03a4a0584fb1109136e916832709b5140e1d7801d002e55a407488ff319a140c8fb8351286601cc2ba8999144642846ed87151122227439f8605129123fe93284fb075e0fdc442c37f110923ee51386e9145d23e6374945113b923d62658eb0910b221418f84db06164aba442c37f07ee1e5626f922d06124aba229d1b3139d0fbe0a991e2835b249c7ae8995035a26fc1f784530c9f1584cd34453933201cc244857d111a47fc430846711322114448889d111e47bc38a81ad0b4e168c34a8e31135a153c791873f07ae18ec2fb979087df0fbcccd874b334e26dc4cf985900e50fbe0d680730f2a26542a381ad00e626641f7899708a6120e0f8898888a72664b618899108a4bda1f7c76d07de23fc5248a31086e120cb61888d111e22444308857113a07c44ef87191c7a1cfc371962908aa114ca3f80b50c9d1e5633a89b70e9a29848e2446388c619d6524950914c9118e2d385ab0b46166c4da899524962622192c1db2ad106b698b83250ece666c2a3807321ca2244929889d111a21841fb899f035a262471e912b2a4106b61de819309f213ec91a81c70cde03240d643258ece666c2a3807321ca2244929888f21ee0c9498b945124be2772192c7673336151c1de8193133250cc3d085090cde071c06490e5111a2184aab87673336151c872889124a64c5c2b09254835b) (q (ReplayFast.packedGroup 6 0xece4d689b70c8a166c2d38663004200141fb800f003a561c9fb899f095602fc48580b107fe3bf21b3c02113aa083e4858017001e020c03b89971216003c00e80bf26bd00864d68005134e29640108995041e27744df80c901be249c0d99834841f26b40108995134e083c1b389273066223c8db888d15e2022c4c78bf50ac23d6a1b3c9a7132e152c1b3898f0c9e4e0c4cf4367934e60cc44791b7244e4c1c0a58737133d083e4db8a590b36169c4d689a7000a0fec1fc820f124e037c23e84770cde11fc531958b132e198c4478891112647bc92992f52a7a1aac4c78193077a0ecc0e3842902ba05f2107c9970b36169c4d689a7136e296401089950942562c44992f5111e47bc4468af1000a15bc1fd83f92a7a1914331898f041e0d9c23e866f152e26cc39183b307fe267c287999c876719141fb90ac86cf0014064846f304e0eec4c4420f800a0fdc1fd83f908ee11d47dd90a30cde046435584291d2d00860108927135a269c250820f13ba03240b08708841f29642cd85a7135a269c00283fb07f2265cad5888d15e233944db8663041e191423a847d02423f1a107c66f135a269c4cb95ab11264bd444791ef094226dc3228a608043296400283fb0b4e16ac01083f9003a168c2cd801701be07241d9997108fa2774ab4820f0606624413289b71efe298c1b34a59935a00141fd85a707f2168c6178a59132e12dc23a8ddb0d1929664d689a7185e60cc4468af1003a005c07289dd19ca26dc52c89a7306622345788ce5136e0fe400283fb002e00740728a5f08f9376ec4889b70c8a297a672d8cb31224e9c4c7892728ca2622617c9ad134e242c4ca854f25c92fd64d389ad132e126c2a598cb132a15e44468af10ec2666c49390cf262e262254bd81f135929964d989ad000a0fe41fd84750b46166c7bf89970c2642ba531c00507f60fe490f8a591359297e002866f1216269c253854d14be224c97a888f23de1a143588a5514c329848e9981f136529864d3854d2a76263a52fc579134d2966322899694ab26544d682b9121501c604a811708de01c2527c6bf2ab90cfe284833e86bb4b441ae4a49839256b2384c54f0e1129060f396da918312744604a2f8ab63c8a515c55123cd28a62a594ae944f1cbc7fe4a2584ea3dda511c26d2ba528861439158942f0734c7f4a138e46660a507c629322d282608b95a6940b092c04449ff80723dba4fdc2352bcd27be2a7988693d3157ca7f492187f62482410c76d10412776b24800493ab592c002453981be59d204fc539013d2736146963492970a5c4a540a381465d824ccd637000925feb1c800492d3452c2cf916a92cf13b4b5a4955800a4bb24a9c767300925262b497cc928b159cb8c4937890a5a22496c7152ced24a60cb9116924715449f34921af52001248ec55f2a9d24662ae96fa922f0e84aef4915871a45a247dd29328c923e62a7947291cb156447285250a465b7497048e58ab202c422c978b10b6149c4728776910b02c42ab91b723de4b840cf8527029646fa42fc1832f751efe01a80c08f2b65c41e14733808252aa016c02d0f7e41ba016c02d089e03dc05b4711a0c641b2345c68b0e223fa410d90068e23085c10990648d17408c80882211fa1098e2cb800904c5124ea6884928ceb3eec2288fb28c6716f499e4517a0e61b2a274c1892fe1124e0e1819104b9114e78190b304f640221b3cfaf1f3a3e2c1968f82819b49d4284923480e70ebc06f9568800b166c2d185ab0b4e03344da800506ce01cc7ae8995241a114c98b89be88c70aa444a4453932a46c44c44073819a169c2d585a30b3626d40398367132901ce0398005019a3d748d8845308c64c5c844867488c754244e7445380e600142ad80cd06ce114c0c183f70ef659440a586df03461f9444e92532851114e0d599a314250d9e0398005019a0d9c0c18453068a118c52a89d321ba2962229cf5d262e3d740398005019a0d9c1d8845307ee474427c837f134e124c36f8794892746cc4c4445389260d14229449389260d149b7889124a623e44cf449392522952229d2b308a628ea1b3c0cd00e61cd42d5859b09261c4408685ab019a166c039873509261c44002899907ee1dec0a5911908fe0d9c319890a892726640398005019a0fdcb28849311f60f2c274800f07ee5944010815b02a647f4cc88f4289d30fdcb288a26892710441fb96510ace120424984e92a22073c1a28dff1f7a273c25787190a065d2448c44e9801e0fdcb28802102b60ffc0a98f5e8927003c010815b07ee124c37483ff1242073c79e449389021cd42d3859b148e54440e784930cc6477cb898fc08927073c2578fbe88cf12e42b3841132a50d9e48b80e7891a4452066c0cd134e3d74039800508ce0d9c073899512da1196c65876131ee2a5c23140e7819a0d9c7ae800500e626640738a291412632c51894f5068a2732073c481016a060c07384650ac211b451d8ce511a111b624996c288cb0e0c05a8559086e1d843c3863b08b2217c3f597d081cf284cab69663141d03361b384671eba26642af84c309ae575406693ab095e282405a84811df5033600281ab1eba119c1b38999003a005c07384c32baa135c2748465019a3aaa232c4c309ae11940c0855f122a491c47e86df15620d14732436788ce3d7400281ab13320f2c23683670846) (ReplayFast.packedGroup 6 0x1ebe38c91b326aa05349d1804d0f5e1ecc3d8880712af051444b833491f72e845dc8be117fe156c1d188ed12b6255c38c855b074606343a9816711f61b843738f7f11961f543f088dd0eee51943f787f1106220ac86d836105d2188c9d1935502a2522419b808f1f07013c443c5df110d3dfe578960497c3484c5d04bb986a62f845e08bb71772156cbc24be19efe46c45f04f7fa4264cd45e44f778ece596a7b7cc7d275231fa22cc49f0c8a11627b3c15325924a0a7b2d36f11264bd42a782b51da66034a2e91209ec3126c9d84f5fa6061dda7aec1cb23991d463a894770eed3d6e38a88d29e87072c5554f41ab0a12220bcc55b244a05e279ec76706f93cce15793a09dc31cdc7f6902b04de3b8242ec0b10fd22174a1092e09e63156c24f80b10c8a11649704f2f9a22431c6854ef7a9da2e021edc3db01d93b5e13094d504be065c2a2402d84f600b2764cef71dae3f741398ec89daf09ec1388ed69def3bdc801826f20853c6627f94d89e1f5944910916c9e1712a49fb4f05a1e259ca780c3e71f313bf64279253280906ce1de81b29df70154237811d1d953b6634c95f29d9702740744e419c823a6478a80f91f21390676580fd020a3902765ce5501f63c4272dcf911cb603fc75d4ec18b6e088c85e440f800e103a704c5951c113ace047821504de120a757cfbf1f6e113475f4eab956e60446464e9d83d26174b0a4e97892a128465446758cea3aea406c26d01f2288c40682be88b3149429392e708b13a460c4948a9d1f4f745584e718e1e48ca3e0c7c103e539be0c4855b2f364eea732c3eb1f590836c40820c94c7298c83d4e318ec61d9490a95749c1f494ca904dff8066452246fc8df277537de24d98c32a7937d630d90909be359c46f7d53d31d937a6318955e9bcf17d41a14ddd80ee39ba633c50f18cd005e1fc800512fe005c342847c98cf319c3818748865b0cb47c24ddb89424e7a672d8030d96319e2e485c7245931660058084989f07547d64833a61a20cc86d4c2f98ce5d7a318c55b0e9614c48db91ef034618c43ba4bf580f6180cc004a978ba255da532c2b31765298eae5907094c320f41e94a5f8742590c9ef4a598d3a28ba131c40904c6101a4eacc55189e19cc62c49bf8b7a449432849b7976a0ea458349b5873e334a4d6c0f5203d269e34e861f08a219424cfc99f0442087c6f4499f9bba08947074999843656d23e0c7c11045265e1c28c12931326243fc4995867657da4c7c22b2bd926264058df692db0464b69403b8076586a4a0c1370b05249e29684f329e52486314868e921708bc70a44f589e613d2029c0f700a51fce2f095c7305a19ea3e3d0591dba09cc81447378e6e09d413c826b1fbd1cde39b8ecb04d23b6239bc26d04ee3b02384c5950b2e1a3200bc017003a0392355c4992929184e29784748b5716ac77f90a5089e42b22d5c5ab2166113478545ab88961144781459b813a03922bec89d24a647b22b7c4991d1d13361ff8d7e8907189cadc913b04a90dc61b8964080a7014c04687c688cb5dcc5594367afb615f2149ceb31f0d083e14982e08367064ca6040d1880e524cbdb408383a60fb2010c021000a020c256820e81070d9c4d384cd004226644df8367134e020c4ca800507f20fec23a866f08ee03242d385ab0b46166c06889b5132e152c23289b30af222348ff81b32e465994493839f0906263a232c5ab0b36169c2d180d1136a265c1fb8ee52d3a267a068c021133226fc1b389a70106265400283f907f611d433784651366562c44691ff2cd20342232c54d2a4e504a041c021133226fc23289b70e9a0d9c4d3856f000a0fec1fc84770106037c49384750cde0324ac5888d23fe1e3c277870888cb15bc1b389a707ee265c23289b31dca267c1ff815327c511961b389a70042265c2a5800507f60fe423b808301be249c2b78999137e4d5c7df898f0226119478180b512d915be1b389a7099b12544cb408386ce269c485800f002e128c03b80831d310d9e010800509520d9c2668995039e184a266c021099a265c00284a927e615744cf83ff0a8e5ec44df83f7214a126448592fd124e054cc4a44cd86ce001401083fb07f212a423b857507ee15bcbb38997133e0ffc85284cd09321b7c48590130226306c05a8efe8c27073449044cd800a0084bb3899f1366265c1ff8551099a43dc46697b1299e26fa2b7c00500425ec44df89b307f20fec25484750cde26dca0988ef21ee37d44cf899707671ba4bbb4367800a0fe41fd8021095211d433797b1137e4fdc4f4866d136626dc4cf94130dd2154c47790f712821332010c021132d06bec459068804326b40d789b70c8a166c2d3866300420014007801706ce267c88c84ab1216020c03b8e9c86cf26b40d789b70c8a166c2d3866307ee528a0d7c3b306ce00844d680050ade0fdc2af875b29ca0604309872328e2599c28892231dca4ea4cca866f08fe12ac493899f072a05742a881af07fe1fbc3f990f725ea133436f86af32562952309c9b30e6e267c4d685a30b36184c2ff83ff0d551cde47e80208d570fdc85443b386ce00844d6800507ee003c00b83b3239a157c8da89b30a1a34242c4899f095617fc1ff890b010601dc74843b3876626cc4d689b70c8a166c2d3866300420014007801d0b462994255890b017e184c05885ff1e09)))) (q (q (ReplayFast.packedGroup 6 0x54a426b8517068a0d5c12581431277072496d481981aa1f1440c48f9a06e09a482a45c385b2097c2e186f7a07e5ccc82f45c3868a0b641e58351173a170c37b89010c173f5c70d97988b870b6430584d70a2e195435a83511fc62e7437995030b5e17a42f58fd70226170c62846f387f20fec23a80048c17145c12f834505b21e0c7ed86cf06a20f2c5ce870d120257f47eb451784be0b643608517025a04a42cf83511fb63f722cfc2412c19145e360878304be0b643e38517063a1e0ca81835112762e742f58fd68a2f0b64360825f0f8e1e0c1e5870d1201097e379825f11f20f9c0e781c90f06145cc6589db0ac228aa28bc25f0a2e0b644e7859f04be23e428b82d9330e4674367459f91f20f9ca81851707962d1c480825f0f063fb416c89810df2182c2cf893a91f3145c16c83511fa6097c1c698cb319a1e0c38692a30de628aa12fc5170caa196c379834505b20f2c12f94fb04c20e0c3b080110012028447c81cf07c20ddc18587850ac20d44480820704022eb47678e7d0d82145c32a826100120d44a7d82d900220274043813c9d9f5784767900f04ea3f3a806c2fb22b53fb61fc83fb000a12b46804b478ac2145c5a34fb38132460cc3d87869b6f1d84c324d9981323fb2680c47516e75024a6a84768c171e0c2ea81e90b5e182c521d50b040123e616c83ed0a2e19541a88b728de7145c37988f9070622da47cc5170de622dc37986551486598c28b82d906a22dcc1f6812d11f12dce13094fb07c20044004809d010e04e2521d66314852dc630585ae9487145c379865505b2290c47c8261013a0f8409f48f98ec20f2c47c4a43a9f61bca47cc3ed12023b9c18e8307255e1e12379c51703d20b643798a4316e60e0c4ed87830a5e23e436790230c6a50247ca976891f30e0c3c183cb08fe23e41ca998b07da0c4c0968b7096e70e343c18a430de6145c16c92bd1fb21b3c365847f11f20e541f68b73202224ea5b9c3cb07da0c745b8c9811201290e28b8a42968f0e345e646f38a2e1bcc521c38d0ac22f344edc3832c79273e7ec86ca8de7476c16c86f30b2e167c31a86cb12770d443a286188de7145c0f483450de6273c12f854f05b255bc49d49cf8706097a49dc93b16911bce16c86df02a64f3c23f86d30bee07a43678517281221a487b88cd0a9e0d1452189cf09de1bcc3a2873d13b5273e0a989ce9487054c0b289cfa88201a4a75813c8a2f07a41a282d90cbe0e3c3c186df0a2e55bc26198cb3156096c2a385611456273c521934912771b7c16c8b71127653245c28fb30da61b2c256866f08d62dea521c38f0cbe1e0c36f82d925663314a6483a911f211fc811986314865da24e7c7830dbe273c68792b316a1273e3c186df139e0fbc5a449cf8f061b7c959951d139e23e4b46847f1a163ecc3694a2b868a333436f8a2b17024d245a54a2b8dbe28ac3f790f710d232f2515c183218a31da379d0232ed1145e0f48517068a0e3c16c86f303921e541f646f3871e0b640f4851714560e541f6838f0cbe1e0c16c831d2a5e02640968db68a2f0e3c32f878305b225fc3798351257a1be418e92150a2e58fa515c38f0cbe1e0c36f834505b240a481d8a2b063a54bc04c86930d9e1b2c23f84af095a17dc5a38d9916e654546808b812dda1cf25a3c54f0af2223c44890f7113a2d1ca54900c968f2d1c0a993cea077197c3c187450d9618d4815c31d2c7d28ae814838f0cbe1e0c36f834505b20c74a9780990d261b3c365847f095a17dc2578a2aa0530e3c804c65f0e1a1e0a680cd432012351a5a3c54f0af22234578946529922e12515d029168e28ac6838d0b1a1e153ccb74b47968a23e467c4a2b8aa228ac5a38d0126ae3412814ccdf19c228ac66e4bcd916e61943c34bcb979a2f442358bcaa0471b3c2f286d2a02304b487a85e50d9d1bde2b0875d0dee1e12628d08b188b4dec628849518893e561fc8f950009401e4c0960f1fb536de34986ce96fb060c0b0994131b12dce434886d15e255045be8a2b16e536666db8d99145636f26cccd99200e2dd2806c8691a8d40266a5968d16ad401e43491cf2a81400e2b3972c9ffb4174778826b20793bbe1358ef29dab14fc762897c8f8f1f1c76a8ffd04d63bba7fed03b1dab09e41368ed48017006400580c49fdb00d40624fe9975a2ed45d8968d160d3f862e585d12b393f7e26098089fbb5e645ce4fd7a6ee3e627e9d60f04ba534409c80110012021a7cac4ad08ed3e2e878947a9e73125c1ff84569e6f054c79a8f3904d23cda7bad90b1f163dd47ca4f8bb2163e2a7bac2691ee93f4608b80c29d87037cb5c47378e6e3b0a0dfc0a1037d3f0e2b084e09f834dbc6714fb5874e56c276dc26904ea3b6a770cfb51fdd3b4631486b522e13b0e7708ec304f63f5a761cec304e23b424c4c08f131241ba7ddc5e70c313ed6816826f1dc53b367668fef04d63f827d9c60923793ebe153810501f23aa261fcc55187e319463c83a528313e761d883ec8a37146c9b648f982c223e27c3cb1916262c5c4378b0e9f0b239c3f4819e9eff2e845d183a5176926de4db8ba097c30f947d64bb986a2022252fc2fd098d20162dc88048c430e849ef871b0e3a13943a685690ab6060c8eb88eb14be5f9c3f791ef10f628bc31085b904f211244024a5f8306297a47dd8c526b91ec658388fb1745) (q (ReplayFast.packedGroup 6 0x1f4c8fb92c10392032455880b1093a042403a9114896b5a6c25a4c3ba4a664ca615ccbd00a224a4c65834518752fde09b812b1e0528a6322849f11c924a66618353197a0d14494805114522efe7bd8c74948b659c6154a2980a224a41a28cbd194a4dbc4478bcf1122494c1bf8559148a0d44c6f8ab1093a2fdc5df8a2917552efe5df8c5509de531262ad06518f129165228c2a92530d144948cbd187741746624bf98a7e15041bb4bcfa3de46dcc70492980a2158c65e931723a61d9c1d8857126de2244929889d111e46dc652837f30162f3c1a891d12d565c0c27f8685125200142208e310a8a0604be88c7519824b6c5d5935527460b3c0ff8fcc979f014465e931723a632942ac911718e9291662b8c552cde52c2028c35300a127b6297853f0f09014664389ed194a32f40288a45068a2f3c0078ab1217e22348ff90f4979f34349008dca948b27b46528cbd00a20d14522838d001e6244523c1d31f5929165238a4526de22344478af1236e45642ee83b7184238c416785970cba07fc7e949ed997a01444f6834521e127b6652936f112222744468af10a96456c4f6989101da44cc89d83952652418c5a449ed9b9237146868be913d70d445fc45dd83125f42028c051197914861f38e0080a348542b28ca50aae0d145e785210a4e06240c2818713d627b46a38ce126de05948d98719111a223c4488e6910f21b9c37091ef113a494c0a8935527461ddc2ee80512e812f3e90f8d4719c24dbc4478891236e227492997d126aa4e8c61d82cf07160d445e7822520bd48868f79532a43f1d4c2b2855707964dbcbf8888d111e46dc8f794890eee112443e8e271c020e2c4805215994a155c90a8345243e48846a38d452cde488e1a88bcea44323043a98ab11bee480490997f11b8e2e0c62a83b703920e2cae4521f99c237dc63c52158a4e06246a2849b0c8a0d9a8fccab127ba31d228ec71f0a3947ae0c18cc521ba31d28f3cd0725de37028efc0af1d7d476e249990a9c6338c4b2d51d596923a3c5c251cfb0ca51ba8dec55b2e2e4ad4bdd51bb874a0e9c5a451a9849e5af28c1cb3502c24ebc6605171a89e150c8cb516b815e0ab4beb515ba74e330a5fdc899108a456c6e3978f17f5456e1cd920697ef342cc998bf6a2b33434a328b86a277342ca328b84a26731e4a328b82a2570624bdd51258736404288bccc1197e59bc88ac351175543d663a935d198943ce167838f07d943c663a92011989437e9728ab0a18b31d49258cc2a1730e7c63a50b7a36231d285acee7216753ec37b50af85ea1d9cc5b50ab998a325c9998b34a1534c5c66250a5854e01a42fb82251756428612683152bf141ce9b7888d15e22cd48678c96a0db5eec29397169ef70dfc1d7980b26de2244929889d06a633049aa93a306a22eacc998225043a2ac40e482d921f63dea831d66f06a22c3a039c1c900e5236e1cf88da90071d5410c88032b714176831905d169141967698bbea0c72a9459a505daa3a4ca282cd2510a5e14c476286fd14be16ba821d8831d29403e057819e9dfb35140078d22921b128c82748dba01e0f5428c88da8bfb243493a44038ece3c62087d75f10821f3c41f9253057201dc7ff928502fe043c77e85fd02be058c0a88402a07b191c7e3503b8ea65c6a814d0f327453c660c98573077a50cc78c86dca02b17dc5095011a40e5e92807d1a923f523dea0992f911ed3ffe03b990107ad3fb60c487532fe13f962af85889ddb42347fd827b1dd93f76152829b30065b7a1b8c0a306e13f4e1c5963e9f9f44d426d451da51e1474a234a5d80f629721b5d5ff19b10da61b58369014615127dcc331086e59f27cacd0519fa343c9de8c7883b307647cc4eefaa520a6c5ce4ed58d063ee2767cb9d1d373a1c8008223212139f6779909704e640fa628c761248e2d1e299837a91f33ffc82e82751de1182e47c8ff884bf1664c96400f85b2003c1c7825f0f6a197cae740efabee57ac09c400f871a03bc007803f257a0d4410045c386a2252a007c2d9001e182c7f2400f85b2097c00780ef068a0d442e18f810c160f2c34b80f1168e399c6288fcf1cfa04b47b64e7d85b257f43684c51844a455c44b4b4785b23e041e5869701e20494094811107da1b4478e99351f9e5784515d1572b69182e12f82d9068a003c07783510b863f6c32d8f810c1609a4a249035084a10a481b81291ce9182e00782d904be0d1407783510b863e047ed865b0c1639dca24842920a524ee00380110189182e12f82d91f023f6c32d812911f21094a2490528b870b645ce860b127641a410b8223202a170c73d493b85b2088410f82131d36170c812460b85b2402c7f78225043639ac7ea85c3825201649e386d081df0d44077459faae60932077c34501de097c16c952909ae0d4c5ce859f12763f5a2cfcb9d2bd60b6449d97988a2f1d841bd40ef86a203ba0d7c3fb1f2903be95e8201000e0d1410382d9001e4af410080430072449c1e580ef173a0c747e18901331e3f12077c2d904be25ac0d7400f85b2540c28b85c303ca415c30581c90b3e090409e820106a60c740038009001e03bc76a87850a5e3b1430c49cfa0be25ae777903e8c17415c2cf81428b87097c1a282d90b8654a44e78b9d0c16097c16c85c32a520d141e581c91202135c4b5940125b5273e12f82d90b86) (ReplayFast.packedGroup 6 0x220c93b883b107a20bc8db91ef21b60d84a4493bb0eee0bac311808f0c862c92414d75f26823cc20d6c1ad197d17ee38c81650ab606243a99277072e66bc414883b107a20fc0a8814d05d64a7c41791b723de2274929833706c252249dd877726aa4e8c027808f0dce188c44341ad835a330a2fcc71902ca0e5c93b883b107e4a7c44e9253066e0ccc5f48e3d26aa4e8c02782eb0bf217ec378922f118506b651e81ad148a47e462b8d0b03963eb45df8385187d342e68591b124962e22685cd0f21122d2267fcce1254e343a62bcc3f18ea46c459a8c55839617f261fcc75190e1c6493b9585107d291602881ad147a291465e8ca51bee158c6438c75080641ca522d51b2766341c9258dc0835b330c0d68cbf194a4dbc44791ef1bee191451790a9190d06b66608cc300a2291464b8cbf16f61d3438a81ad166a30ac4698ab0985763e465e4b7ba54e321a087c4a5021d2a260d581d1104129168548c8700a2329464b81890ab2291455880b1034a46dc41e8c2b2ebe3712522c051192e33145228cbd14bb072c8b84a45a5aa2cd251fc34705c528f60288c969107156cba6886ba5a65ee2432ca5d00f645544294863a5aa325a393c0511af236f40ea8ef689c708949aa42abab420a72084cb8123ce36fa028c0511106042465282ab03260ebc0e68727038213ec0b7858b095e12a455880b110c655c476382d5151238da155c0511106042465284e30986003c26b80c3016a0aac16a89d48557130c26b80b5001e0d445588a89011238e41558baa89c7219451e84e290c7329455880b10212218c1f64865910628f40848865075a0b644358cc323d62cd2432c883147a042416c8864947b01440e78a3d110601441a88a89011212a4558961f194928f60e78351156232945448b35109232c24eaca8927a9218e1c0835101862a244314937800e636a441ccbf194a24dc55880b11106042402881cd075e432c27d8a1713aa0e042c383ed25220a0475f49d5956232940588c54926f014408488832a8e4bf434887f7039a0ebc86584fb32521c9c50b8ca50b16048c08b956f070266241a88a45016a24dc7844883997e2cd40288109110627543b0855f07061e1436f9347156205848c98cc093ab157cc6581cf2a922752441ccc3197e220c55889eb9452329249bd8c70c923712441c0510212220c0e78ca5126e3afca428fb713aa12ac9fb8fbf084a112c91849d58d223f243fbccc50fee32c249bc1cf194a029405a893709563efc757844f2fb124de3488fc913aa24a61c08fac910701440e783b10ece5ba48e896ab0a6613e4396858b0956440c1bf837890d70ec4432c37f07d9218e0448e36833737f4441410980a204241e5819b2a8e07348e688631a96351c38a84e325fa3bf47a08d3a90c73294028886327162ac405881cd1d7e030ccb890f290c7062402881cd194a15644318ab101623afcc6e8e6106a22a22431c1cd2a8e4bf43488cb11fca11fc2b38437198a1d643fb8e3310f6218c477925c8fef19cc65f419b821224a46438ca50336003c55880b100a21fdc432886b16f521963fb819b001e2ac465280b100a2219449b964532f124de5588ca51b6621ae254849900ee3c0cc6e8e9890cb5ec465847f78336003c5588ca5324e2cd20cdc051194a066c1a99183198a014427193a707ce61a436f8cbf23aa3304b778c748337157c0e798e52a92066c3fb8daf186a2dea3fbc7590ad2156421b87f7289a3804b9c47f7970624dc5c2419b8abe55240e798e5033636bc6d98dad0fa73424aa1419b839e157cc728cc50a364e9c076866f072a51fc432886b113a1fdcb028c7517065d4c5c241098212066c02887d300a2073427147d3839a49e425785330b1613ecad244e3994a2ac405880771d7e6374730419b86a601440849547068a066c6a48dc51b9234346e594b50c0227aa0cdcca50fa6066c5588c570162522474887e126c231e20cdc74d0ad2551c652855925fa28f46a38d4519c234ec38a864527b6138ca4f88f10336383a51ec0f10e9a15a465285590796062467f8a3d147e370c63c8d171b5a52d40b2935d298e0e9421b85b311de23c437091ef10f620acb528777066e30fc32085df059a0e2c44f8e17102e0b0267fc1890ad2156447d8d0b09c633fa62ac66901865d9426b4c2b95623a4465f47d3aa8e3312084c353021118ae3918e6d0c5514a60e7997c821324a42948109068a1f4c8dd8c2b07ce0f8483d4c2bab363ec23e9cb5721ba3382294cca500a230ac62a8ab10fa6329462a8ab1016230ac1a280510a525ec46a58d0f1712535ca444529994a315455880b1068a24a46d885291f5a3afc1c580c29b632d5cc938d3a8a5302c42ac83cb0ea65224bf887e10fd624045788db10ace10dca4b85289b6333fca328b7a98ab014461593ab039e12bc298858b09f23314acd879e98570d146528c2b1562315c62a8cc298af351c6a28ce12dce488a62ac0b11d2252248d19132985701440e78c2b1a9237146e48d0d29324562615d97d177f329433498c71f8d24a60c1818916ad1f4e6e58b872f62649c6d841099a922e1c61a8dc880a301444948c2b18aa32f45df936f11321f4c652800f1562127405892c10696032408480751755315602889291856632c6528cbd18aa32fc1a98ca50ab20d44660951b1da62eaa62ad36f1132))) (q (q (ReplayFast.packedGroup 6 0xaa44e183cc99d3361466e4bbd977a11ac5dd4bcb82a654840b29253328620fc1e78bca978b1e7c2a181c093830d5461f8bc500de5e94a86888f02ca27025e2c6af178a4e746744c3f8e4650cca188395187d350e78b8685000a1d9c39183870e024c3c95e85332c2e254a61fd209166d28ce0a98a32985f0ad458347bda47251ba359c397191512461cb8aaa83b31d4c0c483d3107620f441791b723de0d84ba68dee805f00bc0ec83cb02a612440e887bc8d5f0594ca18c8e89230d24c6a849118f20594ca18c8a8923144439184910eb64ea4a3896670abe0e54337847f0d660ae4be2883d108243dc97a88690dbe1aba248d8d502a612441ca8a330d665f144e1c83d138346dc9838c6c8d67054c5198aa88923054c28887230aaa1e8c3cf866f0a62160c23f849105722dec35982b90e461e7c3b2874b0f46270c4e08ce90bca284c36f8c2e8d674c1c0c487e711c24bd436f90150d65270628887230f3e14c42c1847f13821bf450985f71ffd2deea9092ff2ebd12460a98491260e1f948db9253107a54841aa83d7056a2a0a248cabd2a42494c1aa883f2f1e2a120ecc02f06920764248815326de53f45bd41d988ca12441e581d90f4f0d5417144918796076c8b887232866054c3d3402f892200bc0e58c3e9a7f51bc5098d3b86aa471c68bd5950c2d30fe2888723099203447db87bd0996463241acd3f31d234da3ded7c71e8900be248834902a600bc3d3c06f26de223c44891b724a64c1ca908c6c80df31dc0b29943191100be0a983490f1a0ef461f936f1122494ca908c791ede0fbc2aa936f111e43dc9a681531122494ca908899108a213c8f791b706b606ac078878d260630cc0cf97170eee06140c3802f0c8a02dc3de8835094201bc88686a707560f4a037c3f100de260c3d34c3f998e58c4665834918ee30ae0a995210ac61f5c929863b0c8e46dc41f819f07ae029460d82a72e5230661c297788ac7054c2aa95210fae46dc8f78f5e88e3158c238499d872a56c2248c99d09212eae6f88360892312445994b85a6de2dee44892532a422cb2248c16131ea63cc2489541072a639c1a48cdc964b157ca38875b0e02284c3c0835522c126764ce8b2527520f2c1a483c0964b4ea498b83952b6210045964a33a72254824cec99d14662cf40a98555164a4c0c98b8b39165a1914a9094450eed2c963f292532a424c5c5964a33933a63d4bca9879072a639a4cec863133a1fac4748b3d165e54f459c499da60e2cba431c1830aaa054ccd54537998228f429b88631709266e32e860f0da5219e26184d690c7014461f8863262e31d229bccc10a6e219c1de81ad147a266c65e8ca526de2234430899d278a50cc33786850a1232c4c1c940a933b4dbc44c88451122494c44e888f077a1d9c0c98cc307ae2f3c60c8a3318ea61f49aa90a52745219e4ce81ad147a14dc4cd8cc5197a4dbc4338c56933b06b451e8537133601446628cc3197a1c542ad927b2f4a42e4446888f23ee4b048ff91ef03b6047c09094132eea3c8a4cdc99b0ece0ef4bd893170f3e17f428481cb28162ac40648cb1164a31d24cdc99b27162ac426184d7055a0f5c41f889d24a647a436f87d2933715d46628cc3249631d461592c11562032465280b1068e2eac15981068a6f14dc66047d3a84e4a1229bca3d035a2dec64381890a6e32f42b28ca50a9e4dbc9ba888d111e224444c8c75236e47bc9298845270206941eb8cc30ea61ddc227844910fa139c272834702fa3fcc1128baa8a6f14dc6619381271631d43e98ab08a6f5ec4658899d133617ec63a8171077e1cbcb6591970a62150c93c944f038e450c5588ec700ee123429b85811d31342e1c392f2964b159ca9c848d08221f5443095890a051fde1c897268fa30e7cc9e410780ea0f5c3e881068fa754e497f92768e4f504c9668a2e8bf306240d24325877a0c920d6c1ad197d0bae17585b3164906b666087d3147a1c9c0d685f906b630fc67f871902ca33141cf95e5225e0ae44788ab12e464bf43fb4cff8ec2157c78c4c3fa3622cd22fcc7d3147a06b43b685f9190d1f4e66081ad0fa630fc62bc1f118e930fe3e98c75147a4c5c5c2ccc523e22cd23e9ca3d0e4e06b45c287d315625d7c41f925311a613bc94247d38abe072c61f87d319fd30fe9c08b7b96f633125c2c05110c7321c4318b348e4f32fc66087271d1e1c9c38c8a3d02ca0cac6528559035a2e141ad8761197a4dbc24d966f0aee3fcc99a88911132219c89780690bee21141ca97b9166a064c6628bab183261f416490a0970b2e145fdd375190d2efe19494bb04992e1638c81651a8649dc1cb99af107620f441f814b253e46dc44e83330bba38f45f482e718a61b7c5f983912ef51c9e6608a3d194a156465e90df197a32943938b8518ea4b0406480df177e19bc1dd87f6977f4dbc44688612aae32c25c2c051197a329424d872703aa42ac0d68a3d00a204ec5a487611eca0d1c5874727998231d451e8727170a321c9b7834717f52e166a192a71b811c9e63a8727270206b2393ca3d194a2e143938ab0970b156415c92e51a865a4c5c0472780a2075451e872726de22345788bbf1a8e022c5c24bbf80a204ec59a4b258de264344614a458eb215a47dc48878eb60e4406f86890d0e071c8669769264906b60d68cc09107156c0c48753072e) (ReplayFast.packedGroup 6 0x431c44791b70aaa269459c94e9069231e24d2c1d9135226ac0178cd30eda30ac9838c7903e2322a4d0c3cb073e57c4596444d889a4ffa376c49f2b8917d60ec86ed0eda00bc4d289a113ea53f42fa49f582a61554c4a8b36934b3334a7e8b3e8ddb00bc4fa89a51dee27e4863888f236e4c1c63690c7111e46dc9838899108a5e3c37649f9b17e32224fac1d903e2269463b90c711322114bc78efc934b07643b6802f110226860a981651cd226944d08c2a9103054c0b28e691999178e0178881328a0e7c38f8569097227d44fc9451269205943ea87d724a6372494f91ff10f243dc2df833330ce051e2f1814695a365145684bb7a0f60e4426b82ad14b122065ca98f31ab120ce1a4966708fe0ae441993070fce1f3c5db8cfd110257125dbc3971871220603a888094b3157c7a0839f07220f4c3c2883b0e964982419d3472cce11fcbbe8d38888b054c1a4855510663cc452c8bb7244e0e6c2224bb7a68e0d241aa8bb694b33cc4440c355178d20d62008b788f2f0acc38e46ed869e2e8a312c74d0fc21fac52c45f586922cb2032c50b0bea01920ecc34903b200bc41a8f2f1bb231e41cf945124a620fcba383cc828f1b542b4855509725f4c376875711861e5c40d862505e2051c4404c2b8ad212e40b2871f28a21f5443c839f253e619c2f1934906661b543eb90f723fe155461591fa9e830e7c26b83d322d63cee41d852724c13cbe0ec8835005e336479782b918fa0e7cba194509e6301d4989975e9e5f3b1c5634f09a01e135a41ac02f106a2dee63c924b19a520d60ec883516f60ae49c381530e3a3bf61aa8ba09b7302bc7c2971696f7492c554483583b200bc63f8abb1067054c5bd471d80ea4d92372c39b191d158e1cd8c8889a30e5c6484445a36e20f4be241d99b7262fc0a985631dfa36e40ec8555088a62545af44459aae4bf4aff883483b31d342b480f10aaa12e40a984d10dca3c240c49307073631ac0ec84cf0fc246dc3f5883307ea20bc8ff883d11d2078c1b093df07a628bc3a8826d0e3a11144024f09991615540a99895165e4bf4642995b190536e62b1802f0aaa36e46af84cf07fe32ba6dccefd0ac600bc2aa84b91e123564b66818931e64c1c5ca87e10fd6133c97e88e91b721ddc2b396cf1b493c262b1802f19224c1c3f588e92a7a32ba77ec5631dfa3c2466590c7111e46dc9838c8e9e133c24663936b19153c661cf920897571d340c4839b17553c2607881d91912431c44791ef145e191464141d98e9a1554983839b0fc21fac0ec8a59a3fe23a452c87929dfb00bc2b18ef7999a10bc6484c039aa64e746014dd3a39259ca2b1c3490ac513468d384d0946710046d54563805e158c66c876f9d8e31f22b1c76f0aaa0f2c2b18a332be256c2519c74d248231e459692fd18e6656c6384563805e31fc5198caf0c8a158a435c86b2e2d1dbe017876e98571d5cbe9476f86923bdc3b78dd30aaa054c9818c77218e223c8f78c7d0eee1914638476f9dee54143b78c2a9def31e4519c9b51465374e8db888f218e31da615cc2b2482374a3b7c76f1ba63b1e1cf8a328edf158c3b793489d5f0e24a9f4eab81624c548684e91861a1cda747cccf056a2ec2719c6f92cc1385e63d90cf1675342e3a985f904f21dda4e0cd0b13824f12707d3fb199d37f66d98c8c9bdf34441cb8d4e9b5b2adc1598bb09833440c74a8305133900be60c802f262e37bc60c8dad22e2072c98b802f1d5537be59d98f3191933fe1df8dfc983330640178c7b005e63d459d4c19805e33fc60c802f18f600bc6d697b1077a00143b38193280e342c66a81532a421f5c8db81651b92158c6e5c19f08a232aa60cc02f183233fe63d81653286323260ccdad19fe30641538153005e062c63d4c19805e33540178c7b02a64d24a9085630fae494c31d876f236e47bc41f8ccf033e5c5cbc780a5183e30645d8499b8596266a6dec72f077e05c43cf8543289e36f40e34dad9b5a372a685c7671a1536b60178def077a0efc6d64def805e37bc6fe85551992439444791b7260e32326fec171215e4b026f7c153005e155466490e51122494ca908c7a9b9700bc59d94fd1991370e0ed91709b5b36b42648dc29b93155494191d92699371606f872d2205370e9839943236e05944478f2e9b7b047c0ed4db3872e31ea6d8c5fd03b636be08f8bbc9b5b339ca828d4e978b13e427d8bc49b0b3cec7d184cb1f5535e60ed85fc9a93019cb404d47870a3a5261fc3bd0db92ef6a1983bd0a12502a4cec3bd03260df20dfc035313602fa037c693298606fa017c02f133a01ba4e1cb092a5a2d124cec349133a0d54288993902a6270c36f8319063a1d1418f934911c23d247a38f550312085c5db49c387961c8c2888d4732aa054cc8e80050992284c4e18b2517963d6461f83150726006c00681e9017e0a7c35e86c71779351ebf99350987f6474002851113864c141828f5897971b0435a8bbdb2364fca4e1c309260a003400f815a933b647400285110e460f2c78b8767286619f434093510a5a14cc4ce83192c2e1bf24ced3170e4650ccc8e80050a2215c450996612382005400f817312a901be03783490356267496895b0933b1c8c4ce9430802f0fec00b406f869201ba4e0c685000901be0178c3f079627049d4986f28e2618c1ca866f06aa13740378bcb177a)) (q (ReplayFast.packedGroup 6 0x5f403d8ba08157434c05547b3805e16ac1a48c7700961c7c1cf924b26e6052c99c8cca8a2f22644228516809732f49b78899108a012c28bc3d10736321a055d1f507a213bc980404b9462315c5188701194a0e7c91f8a37147228ec0b2871f0ec2064c1c396170ab20d6c92083d126e6149c3aa883b107a052c0a8814d253e46dc19997d1034a0b9c1788c5301560ca49e68517104607f412c804b0f6530ae1cf924b247e36fa518c349218916ae2d58a311807072cac34bb78982600c8a04a318b5600bc66281cb25fa655488385311f5a0c6469f45ab805e16ac5db8ccd198a4ce40a58ac114612eee24a939e976f16ac0178bbb176e0d24268923c97d7368469c937517a30d2467e4bbb8ae60d2466284c10a1e33346578cd926de2264422889124a6223c5e78c23070a0d54b7f8c7f02ca0f5c0be8bb504324082594d1b710ae47bc5944bb78b563332441cbcf107a5ee22d5c02f110616aa5d4c46b1961220e44188938eb663c2441d3a9077e58c444945ab805e220c4bf98d50e462ea4260850f0e0e1d2430692570a6251bc9a9879f0cfa1aec35a86bd072a2edc2d5991109be0c5c18d83092c7e3f8c98245ab8e9218342b985ab081625340038143037625525dbd23d194d2ea61a498d5112731d45fd8cbc9107224cc6a83490e0e143c4418ba9176e31f49ba8c8e976f4dbc44791ef10ae46dc1b38c790d6648f25d4cc7126ea320a441c883198e332c63b8c892a7a4b4c93b488399f234c46cf88831b352ca6b4886df0c8a2ca43bb4b8d88ee00121b3c49b0c8a0d9c594d79d26060ff48944893805e224c6528ad126de223c8f78cc3190e54f465f4ad1805e32f2449c723246a19bc3b383bd0326329467f8cbd30fa330c63a936f11264bd444c88451122494c0b28cbf07ae05f48528f6095831d84c784a338a9e4dbc82d888f165233aa518c54f26de223c8db92271921220e017888293bf15546e9484b8902212a38dc39f0736339a0ecc4d71e124d04bdf414787363232017c02f028e1c6c07881d90f26054c38d871d03b2270e1a38bb0935319ccc74414783b231ea017c147005d1c6e017995903b21c6c55b4793868e36b238dc1d90f262cec38d92fd005e07646468cb718d610dc6554793805e1c6c0ec814718f663e459d4147a496051a3c8c567290d1e2e29992588e3700bc4d481d90e3627e4904471b805e270c19589a90e3628c44ef471ba18e223c8db888d23fe20bc2aa81890eb20e6c2fc836106be489c3c887933182023c313826b04aa053c38d878a946307c40ec8c8c93f30e8459d49f5830606245ae49df9352431c44791b713be149c61949dfa18e223c8f790f7236e07642aa8cd502a64d346e587769387076463d89a91e3200ba0a3d945028d26a60ec8cc8805f07640178cd6906b223457890cf18fd1c8639287212d450f3e86791ab079d07660ec802f106a65641a481d906aa26a24d5cb8d24962d2a41ac1530aaa66b41a4883493533b1c4e14835906a2d424d2c1530f6d24261d08b3689a3134463f4905873e31da459c2b3176922061cf839b19c521e61cf8aa8906709ec75c4825889220123d5d6a3053d1e5e1cf97d71e760f4a2fac021004511a6ba78aba869f62d463e42ed8e3e4dca0ecc1d905da0d3ccaa9347069207640a985f5088a10042aa8469157917d60a99667095211fc28885550bea1e5c0658cdc8f2f0594ca292cb1a5d17d656099451599178e3f2819e8b7f2174971434f869207641769955005e0d3c0ec995506aa178a0a3c56909724d240b294510e3e0e7c6e487d50fae494c43c83f10b7e4a7c8ff90f730ce563c0a383328bc7054c2f185f5088a54b454145f597761e5c56045e3a49651441cf840124a62fc4576883f2f05134e5198d1c869f054c657834f088b02c43db434f88022b22176c1d9005e111417685550796054c26990c7111e22448db90f724a6489ca288ce9069e178cc3184dc8bc7054c2aa90c7111e46dc913819f016a320a269c4d306920f2cc31835509ba178c6718bc107364c1c1548c388bc75144ca2839f24a617d45e844d39aa6651468a834f18050bb601781d9088a178c0a9835b03b21db42aa84c90796618c0f8838706aa4af426e87ab23c64bac7ac90c709a6223c84191b70b7e068c0c282ed061241c23d5c1530f5602d43dbcf05033d1eae67c8beb28a20e7c92985f5907e0f3a2f1c1930ec207c41c396170796618c380835509ba0e1c3c186550c764af4987855502a6178c2fa857908fe1eac05a9525033e1f94929945113be416468247ab88fe1c041c387830caa4af49878a3120b2365a2fac153111e22448db9253033e514405a8cfc8bc736842008d14882f63f445941698f56227c0b4841709e111160178445069231f41a48c7f02a60d242aa85e32f4a223c8db90f723de067c9a68a2f08a231c22f1c34918ed1116017888102ca492ca868cca83b307642fa84450f6e4d1c3b683490bc631e23dbc02f03b217d42228cd31eba15541e5870106924d1c63c83c3136a2edc568444583b217d401784452cce47341e581d109561a448e696670796074409b84ab06924d1c1e492d10f6e418484f82b506aa2ea23dbccaf080231fa222c5f503b20d247ae876d005e1edc2228aa9120a242461547b79eba20cc55d42ed85da1b543db88248beb17d4663802f19a6) (ReplayFast.packedGroup 6 0x492c5368a33168902ae6158b48802b0d9c05585190a9e005441a8d1d160a29a46d540158e0e143c2608e0507961c8cc9f870325e21ecc00a801f02e62554342946f314a14c41ca9233029623b228cc5191a2a2bec5348da08a331c1c2878e0507961c8cc9f870325e21ecc48d89d102c2438486740ab83062ac4055994d19490d9e1e581d7166a0d9c28c8a7f18d62de228cc7070a1e130470283cb0e4664fc381835525e2022403188290f650d9e383850f079623f449e893f0e461c0c97887b2821f0424017810f06ce060c0b097472f461fd21b3c51906ce545a28ccab12362236a087c04b0a32043a381c50f0e0618343a44109869204221a7c7070a1e512426f41098212012c1a78893124a26ac37fc6ff106b483441a936e93ab4bac5a749aba47a224c4a9cb2d073e2cfa492c04b02120d3c44984bf11fb26ac5c74893879625fc39185710a1e130438383490e924bc430687b3002a007c0b989550d0a3c5c1e098a490530794c1489248f6748e44a9976a8e4b065401182591e7912fe25f91b12112345237fd33326520e7468e434f8212012c1a7851906925ebc1b3c7070a1e4cd49b78c79111e46dc42b91ef06ce31c228cc35526de226442283d70a2f30bc59c434f869e043a25fd1b11a250d3e1a49516821f012c59b4109809600bc1a4810918ea043c99a8b8731622d5a084c34f02121c8c3b3879f072a12fc6528f170d0a19bc5d444bf970246bc683410986b6042425f8b492666343a25fd33510062e221a7ccbf194a330c65e8c75166a126cc10958a821f2e04055d1b11a0d012e017804b0156043c1a786ff1e1e167499c8ee5008a1bfc47e8511277e1d243929919062e53821a7c349069e4d1c59284be869f2ac465280b130c60d541a744bf956212fc55887010a2e338463c818907365f1441e91b725c2329228bd2491a8a490415c851914b112fe6e38d0f097e352a1a7c0c313a9043e017804b0156145c3d9810f14720d242ae834f27e612a441487072ca20ff44f5482995aa0624449434f957220a4383916d02960d3a449caed0ab21c1c8b683550296663454848299abe376468e84bf857205941cb993a821f02ac3d9802f00960d24087855d27e612a423f8a390a2e28ec25f874d10520e6c38388929053492c66e8a0319bd12fe2ae93f3095212fa087ca390a2e28ec1a4810f140260dc9c38c6c821f20a40874a3b94722aec61c8aaa94731c1cca88a1294631b7ca1c44bf8aba4fcc23f855b1462062438384bf22d928c669c8d41140702c4383943894030e6cc3b883d11de0f4cb3482b918f120a6c3b883d24ee5d7c63c410f940235645018829021d1f4627293de8f6700bc661802f00962ac40558517069232940588c87291246dc41e927718e916ae22c8c788a2f16ac28b87b30aba1c1cb2883fd0fa24fcc2548ab913d732b465c80770ab24a023e8c3492e8e2ae43e88c7c8f6716ac28b874d0f65224e2ae8f0f18ce1c4c8fa47b386921c1c1aa98e322da0224389831723ea3a1c03b88788b5728c428bc5170b551dd60588ddc8a2f315cc6a83490e0e45b40a5835511661c740c58bc68157012c017877511261ecc0558517069228ea28bc0ab1562329428b90be815702ac65e47b391261dd43d992eb069231f48928c6c8f671dd43d988938eea012c01789eb112513b61cf84ed07a527ae56089eb0796076c8fb8c7493d72b041cf89eb156128ce85f8bd132be223c1fe814b23de62f426f489380960f2c0ed91f7146631f4519804b0796076c8fb877511262aa48fb936f1122494c8088395219605741aa9323147128ce025877525d6224e44983cb03b647dc63b4893a496332a3bac04b005e1dd45688beb17f60d244498a3326712fee4498ccc97d72ac45f58ca51b82352c0c4994c97d72ac49d4839513d732f44f58ca497a302c494590be95a3012c3ba8ad117f6314c5f58c7318d62f42639c34915912fae025877515a22fec6298c7318d62faa519c14b146531ce58298b115ad314e3ba8ccd17f7012c5fd83cb03b6370c6398c53155131ce63983cb03b6314a639c3cb03b631ccc588ab898e72aac629c3552e112fee0258bfb0796370c63b4bfb97f632241cb8ccb0ab606241aa97712fae02c46534bfb80962aca568c775005e2b445fd834918e927ae90390be8eeb00bc2d58ac1005e012c2d58c5313d6315c24e80b10ab2635428790bf32be223c0a591b710ae47bc97085250a4e11541fe84df0dbe1dd466c4c6b8162143c85f995f111e052c8db885725c2149486183fd333d315ec6a8aba98a7635465749ebb1aa333246dcc7913d6343222cc0b108b2522a2d5d8d51989012e01785ab0096072c7ae99552b0e236a61cc39b30ee470a46dd2fd194a330c2ac8cbf32b632c2276c83b32c620f2025c02f0b5613b40254803a6de2244929888d23fe4a7c38f839f02ca236c82d986723f65c34199817d029a200a51dd36f111e46dc2a793390296489c9758c6c80970d240258a37a5d64dac63648818a66060498c404b80961ecc055d3390296158c05547b386921ecc6a892491a251ece44085690ab61d349258ce303120f448fa883b107a139443e91b723de17e4517844919f113b62d587b306924bac9b7888d10c20d5491f8a37072a0574276940b0192037c63993d318e128e69758ba0946f4bac9b7889124a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x443c73785391a0516ae00a8cd50a3200543ba839c8a331464045855d08050c462ad85ab19f50c3e187831122d91e4e00a802f0dfe492c3108d5c8eeb492c66b45198d620e7400a851914d232aa3b5c39f19ad1bfe1cb871b1ab91ac63588015156e300c04546b18a3246c41cec02f0739195618b831922d914e62438a3087330d9c41e4147907a210c8db81468337156c0c183a123ae1d3436f916d029646820a3c85d287e067a084c74d0ad2156cc3b987511de1f4443e402f802a00bc660808b002a042466b8147021e2cea0a3c0150212335c0cd8cd51956022c2868147199e45cc1cc8c8d077619bc29c84970c8a156c3588b29117514e600a810919ae32ac045819b19aa051c1a38e8e828f157428693172f6232342c18cb7095e5d6c55b410f82e21cbc1df91972d96150c88481c682170e147ee41098336022c00a810b19aa2cec4d789b10ab6060c8eb86df22da052c0d187e1021e0422085c19b0116005466a8cab0216333cac3928903962ada085c015033633543a68171011666f455b80b106ce1f2c29c8395028e502c0648793016212640854539811600540cd8cd50e9a470c1b3c55b236e47bc98891be833700540178cc10336022c00a8cd70e1a5944c0d8159295660ba0cdc08b002a066c4fc8b3b1956060c98f85590fde46dc26e81a28337022cc0d84bf0f1a15a4045855f002a0d9c6678ab71956072c29c98f90ab21a4465b8c8d0ce6472c21b81890eb2066a1b3c14b097e00546678cab002a03c47078eab32ba0d9a25fc08b271612fc26ec14b303512fe00a8ab7002a1dd46554367802a051c25f83d3002a20f48db8cab0ab2489a0d8c0151b7627e428c818330aa06c43f791b725c232aa19ec015005e3302045c367002a022c19e93331675022e045879686cf00541b3808b067a1e5c9b58c8c86cf13741e591f70772064c96081db01be048408f833d03e24dbc44791ef01160d9c00a82f50c4a335c31d8015145e3352312d0230d9e1a5431a876b06f9137604586250caa005426e937526d6346a32ac08b002a37446888d4f1bde1d648f946258c4a15cc1b381930dfe1d8401780150a6e1584260870d070e51e432a865f1dae4dc41bc46ff805e005429b856101160d9c6e88d11073e1c34a3c865f1b3a31742ac80b524820f44293971e8c4b022c312889309ba00549ba86fe91270d6c0458625002a335c4018c7a8c4b00546e88d112496373a045c893067a022c98b8624912718941b3833d2702153c2b280150d2e33549b7888d111e224444c91b723de494c4228cff191a062491385f902a205341eb87530eee486c2dc89b1135e09e41a38bb100f605f427381630ea221f441ac0910892520a414c3bd0ece064ca03897f070a351c0d9825904b60bec17e95730f651896312889506791896312833d247a00546d946259052005431298531675189600a89b30c4a3232414d23d067918963b38395054e0cf400a83670796064cc3e8c7b26de0594448925302fa01a43128c1f1a8e0e1412d81b305fa0d643d9d4072142183c5b846258ece064ca0382a7002a0aa45d890a10c1e3dda310c7530312156c01783d1107620f441791b723de0d7c1b085f9336a486a247c01509da31ea1b3c367091e0cf4045c01526de2234578851901163232247c367091e0cf400a8b3b2666335a28cc0151675123e19e8367262e4dbc4468af1002a385a1b3c01506ce123c7078519067a153c00a98c1028e335a28cc3cb06ce076c00a8e0f1f325f0c17044dd802a1464673448f867a0f2c00a836703b617f4707936f1132211424791710739123e1958dfd07a90d9e19e802f002a06b41b3848f2cc6188426e839c891f00541b3833d0c4a4dbc247888d111e20bc8db91ef0f66375c9b58d548f6700540788797191a2eac66a4797802a335a247c01526de223463d92c10192037c6678cd719aa32dc247945e8dff346c8928d188c4b0d9c19e862106b600544018cd68c434dd428cc0151006357226ec015199e4dbc44c8845002a5e3c4e144bf802a32321e7c391219a4afa1cec01518f50d9e1b3801518f605c439796cb077e465c8b885430eca071c06f811f0d1e17c41a18347060a3a3c82f4367867a0d9c00a832b1bfa48f21b3c76728662ef461f872d01be306219ec01519910bb68448cc282e70ae455d4109a3fe1882055c33d2f55012e87f90d90b5d0056055801500960422087c3a10c4a23aa084c70722da0564b28855d0a220f2cac3911903a204b40998137277e3f3ca558355062e0a944c08ece81570d2401790b7009600bc59a401580960054055810906920f2c0ea83cb2cc605cc9394109802a02ac025802f06920f2cc31835509ba0424652817305da060cbe8810f0fc10bb665280b50a9e2d2458782a90f2e2e220b9c7231a865db2084cb811a0e2fcc1ce83ce81570054025802f069202ac084817306aa0bb499c814b23710bb699c814b06ce146425f82ed16124dbc15a92948a334ce40a589a106cd12fe82d8c7886cf416c5a8417381560424652854f166a05cc63c8dc7092a61420b9c54f194a126c2bc888d021f2bc48678c7482131d6cc7893a9072a02ac2a78ca506aa4ca45c18b0f09364cbc902857881570d24a8b8b36802b0d240258109005e043c00a878d01561bfc3c684be815700543c688fd13aa02ac287878d11fa) (q (ReplayFast.packedGroup 6 0xde22dfc3d122221cea045c08b0a1a1574386981b245a495c18b8e628b57178433d45638de655fa2a4c5b11db114e61f28f008a6b09c44c44519aa6e00ba016c08d005914060918a4e899f155426744edad1600ba19fc501067d13ae0078a1089bb1d9c4ce44bf804e3b02248c76914bd123e08887be887754240174439a54e00ba20ec55526990f4e2db8a24813f14d404f40158e6a00521cec6810cfa1a1400285ae8733048c952436989d6259a19ec31732ed0ae6252926a83db0c5430a41d98ac633320dbc1e721f506c69f28782833701a40f6414789025282087c55b10bd042e00382068213512c75b80f932e9041e2ae850d054a0a7404c97b28117022cac340cf85722ce2045c02f019e022c2ae850d08620d1c5d9408b819e31f4017808b0aba1434ac1883f25ed022e067808b19b1033e045802f019e041c084819b254e2cba084cc9125aa2cfa083c1cb020e00bc953924b18da1574286843102f1041e08483d7020e051c55d4109907a20fcc3b889d24a62b5c08486df22da052caa641098fa600ba083c02f0aba143426883d1107a20fcc3b83d2819f041c1e5934f020e043c01780cf0dbe45b40a5965107ee1d340e5855d0a1a06c4960810b2b4e600c2eb810908620e72084c5750212306c1c282a5054e0b2c1eb871d107a22145d341b1805e033c36f916d02961d34c57924b0e2a156c6388879016222140cf883d119a23bcb9b83d70e7e504c31d82a72c4d043e0e5808b005e32bc2ae850d021e06c42188347152506c60878885107a0f5c0a3c3471165043e63f802f0aba1434ac187e5157602c4442819f119a052cc0b8e3c8217064c2ae850d0ada130417a81710772076402587692fbd0426b4a80af0731032e3728cd88097012c3988de68117032c08397b107964d3c045810f18fa32b42ac8109029606c46474109820e1434bd880cb028e0f2c9a7911908fe32b42ae8fcf000a15b42608e713152519c21d810b001a0e540dd87992472042420e85e7054e0934532410b820e0f2c9a7843b036e14342ae9467001a45b437d8e71005e5ec40878735011600142b684c12e7e151494b86390c5a042a0a3c10707964d3c08797b10116032c88c84af158e0da456a410b923245b42ae850d1f9e0c640a3901d09ad032e0839119095e5ec41e5934f0116043c21c80cb067a052c085802f0aba143464195830162178a19ec02f0a1a446425783cb269e043c21c80cb0aba10ec1ca833c8197157428680cb029645b4c5489190dbe123c73780b118e1123e66e80b12d5238fa065c55b019631b221dd7b1000a14342ae8e7128ce0034718443987964d3c087802f223212bc2ae850d1552124419ec3d12b0620fa085d8770a91041e083833d021600bc64592a719a50f4eac18cea86d315742868369005d042e0178107067a0f2c08580f103a21574286810f18f2560c41f83d724ee60da19ec02f02160ae419e439d868e2a021b4d583107e49da159c347160d042e08582b303962ad2159c10719164b5459c410b8216072c55c8107021600bc2ff82b30fca3d0c46f98712619042e0858107061f323c96a8b3c8217041c085802f0bfe0acc41f92d107a1042e017855b0bfe042c159883f0fca238c1eb86a90eee0c3c3b942b3913a544cc388740821700bc2ae850d086251640858179868e2e8a085c8e30fca61ca083c3cb021603c40e88179020e3344083802f1eb63362083c36916f600bc2ad911908fe041c06786df2ca20ff415985bf1951041e96080c91b4a02c41598347020e301a1b4c55b05721164657802f0e2a156c1eb88f7107a20fc8f7889d1e461a6439f42b385660d1c5d7433d8a1a446423f855d2f410c46a5692348117064c3b383bd0115042e0858ab902162ad41e58179021607442b6850d0aba064c5db83110e9a21ac19e90970c8a2aba19ec38515290c4665786451106425c1c28aa6821744642ae850d0ada13042558137025a3f3c085866909ae1cdc1b4898082171574286810a82f315741e58179080607420bcc1cb02f20cf40e5802f2362156c2ae850d2b061f944718b3316725a443228310867b1574286802f2b061fc48678b3c82f34c5c63e93170396156c0178c79165a060c0b08179235a052c638839522da191436f97972ac10c463bb830f8dbe54ac98141d98caa602a017c02f0679051e1ac82cb028d06c6c929226828f15742868fcf22da519c48c831900120a9414d865704c904260588559028e0f32045c55d098215b42a280a306fa0c3c1bc402f805e1ac4084808b03620e74017c08b0d62042400a802f062237f43ad981b22d2052c1c881d8873b0c4408486b1005e022c00a84390dfe0f4c15c870d303659440a583fd09da0e721e9c01507a510e6017801519f6346c6738c790ab202c438d818905725f5a1e9cdd724923552188c1090d62022c28c831103635d9c25f81b0873b00546d48dd70162127ca118a608623005428c839d0ed61ac40788e0f0212022c1e9883d236e137400a80f11c1e00bc247819f016236a212ac14b2e961152084c01519aa0c442ad80150b561ac4017808b0f2627644eb8cfb1a36339c058874d0e360624c3a94891cde5fc4084882f23fe5cdc21c843b06be0d849ef864b0daa451412a4311802a022c01786b10b560c4400a802f1bfa188464643118aba33ec1888ce70162) (ReplayFast.packedGroup 6 0x22749aa85f70dbe223494f871902ca563c82d8151029a052c44c884504ce00541e583d7054e138c1ac81f7049a080c19a82e7028a0ca4411881b070a204c4c6806b27660afa035d36f111e46dc2a780ff00d64b3c0d2476f81161dbc63b47738ece0ef40c9987d10511dbe3b5808b002a0f2c8d886ff166e322401083bd070a351c0c9876709da06cc12c825b30fa36c417e87b31052076c19280cd00aa54d23b5c76b005e1dbc2a7936f111a223c448889923fe47bc44e884507ae1dcc63f87150e7e31f42fb82a71e46504c31d86a70cde1b2c63c4773805e4dbc44c884507ae0a9c4489253113a223494f923d03ee1c64975905b02ca46cc9aa93a309a2052c36f85f700d20e145df476f811631dc045802f2a2a33342b4890524964bdc92098b50b7e2944529883b107e147c3ab8755029a4a7c281889d06d216cc39f476b879600541ac474198225f446414731a5761cfa395d6870c1e0e743d2472781162cda38ed7cf166d1c6e393802e835f001406f81af13b91bee4648bac8dcb410c182988309b91ac61568ab28d5f52ac152465781163332269cccd1346134c665464baee22aca30ac74d2e2d167e6d785fc8af70b242cf44ed8bfa2ef4a198c3f1a8e37140ed44cf87fa3f0a211c4e50e2e1d44412887a883f2ef4a198c3f1a8e037c396825b0d1d0e7e0c983bd30fa20a41ac40cf864a49d4066816f0d0a3b2a045c08b002a033c1cdc8630a6d0bb62aa85591949083e2548422819f0bb40678439019e083c59742ed8116005429b82ed23d21b7c2bf420f87364bf4017808b002a14dc21c839f041e17fc9a184891909083e1cf8439041e322a1cfc08b002a14dc017815307364bf410798f9073e17fc2bd93430912328a1cfcec718f10e6e1cd808b002a14dc107802f02a62ad42bd8aae8737022c00a8537005e10e40a9820f0e2a0bb4469807702fe1cac3eb87bb21ee235c20e873f083e5d1463c81f11a65083e04580150a6e1554176802f041e06243ac9665073613b447782a7236e20c42fc8361014a093c13584d70cbe358a107c2ed2716022c00a853702a615fc36f901323d2030cac68ef3062e3ac2067c0cf099e0624176839f0116005410781ad260e23848db86df107a61a4bdc92dc819f133c00a820f019e022c0d6939d328a2c4c1a38c78899f00bc10780cf073e133c176855f002a342404581ad02a615fc36f98690bfe0c5c7b144cf85da022c00a81ad16b64c5c8f4991f18f10e7e59f80cf841e033c0458015035a00bc0a99307099e4e6c3f284292a25033e06781cb05da157c1078015073e1d6c8cb98191a1200bc0e5808b002a06b4aa18c79080234ca1cfc0cf25fa022c00a820f035a0e7c6ac8d41277a34e21cfc2ed03e2033c97e808b002a083c0d68caf08023e52107c0cf05da157c0458015079612bc9c5883909f214dc107835b03120e7c3ad897f25f65db4340867d05f20f3449a815313bd0f36bb4937f0f010e7e107808b002a033c1768537271665149ce8614841f022c00a80cf05da14dc257883909f24e2c107875b2f6225fc97d86810cfa2cbc2af91e9070e5da43c3893529ba24e2107c08b002a033c176853727161a5c5b08153195e192c3db40cf873e195c10780cf0312022c00a853705da157c1e5938103a21abc267939b1a123da2067c20f019e022c00a8537328a2aa2107c0cf0116005429b82ed0eb629bc0a99197157a4d24a2886df0fae61a48db83912b1a067a067c20f079a022c00a853705da1ac49589381072a033cb1646b18116005429b9945123e31e2107c3cd306e022c00a853705da1d6c2af83cb0afe1b7cc3487810722083c26b80af1dc60c5cb0e87108d5f1d6c2af93812e7a108c35b87810dbe23821e6c2ed0eb6157cc5d84d7055a1abc1e68395250e1e8427c88390d6e648a357c08b002a14dc41e91b702a63c2232bc657157611a426b808b002a14dc05781532f25195e1cf865702e61d0232bc2ed0116005429b90130dbe195cb198ad68caf054c43488770f7655322bfc5550e3600ba1c4c3893156602c866439f85da1d041cf84d708d20ab41578a6b120e2ad4269c3bd13810e7e3a086570aaa0bb401784c30712054c94e86df30d205ce0b98cd285db134c1cf83a12b62022c26982ed073d14664fb966a873f15fc04580150a6e00bc28c84d3167a4bf40e584391972323c8fb8c7d073e51440b287d5082224b22bfc08b002a14dc28c857f15721b941a38a648aff022c00a85370a321dbc269451989a6022c00a85190a6d134e32b86fb09a615fcbcf95b08aff1ac42bf87310df6297459e457f89a61bec32b86af18f9134e26986fb2faa060c37d86572f46603a269c4d30df615fc55c86fb0e39134e37d857f160a2e6cc7c86fb09a6195a398c57f0df62ae238ecc55167915fe3a0871d0afe06ac07883cb19b21cc4ba347418dca195a398d7b101d65d540e88f1a8e3b15fc078802f07962a22355c0b10d5515fe32b86b10df615fc3728a65191e65141a38c7c8aff2cf4078857f2e8e1b9238dc153253915fe0c98767077a501cbd880050bfa3ddc201857f0dca0ab4532899b09ad1bfe1e583588df710ec32b46e5805e054c1eb883d107e43dc9299343083a10a40bf46b18cae10ec66c46578116005429b464b995e2e5405a88668c431a8439f461596a20d1c58c45e3a996))) (q (ReplayFast.packedGroup 6 0x14dc95f874b06be0d84127806b05a20a8405285f90ab232ba035c029002a14dc38683910eda099c04583cb03b62bec7d48fab25c216e432986d5116223143784029806201ac1758029005e057c66c9317061d00a6018817105d6022c1e5802900d60ccc91e839501961cbc3d1879f22e2150c3b281db038e620408f80df02261a3c2f8839706860c1c14d4333806200a4175808b079613b41c292c123ee076c06f86912c024262175c08b079600a4035936f11322114017803107ae0bac0ea882105e70d1c28b42eb806205c4035923d072a4dbc44c884507ae0a9c00a843b0a6e022c1e58029111e47bc2a782eb05e61cbc3d1879f22e214c43a5854303b647143bb81c70dbe18eca61811331725c8414f42f3805e01ac9b78899108a0f5c0148891113a22348ff803105e610e4669978f068e2ed2179cc8b19221c54310941285d713b417a838503264b048fb92af06ee0dccc0581db0e9609640d780db238a055c36f816d09c20ca40b1c047004500a6175816300520c3a175c02f00d6153c018808b0796058c0ea8821068e136458340298052061e98b803082c700c4014808b079633fc1e7415faf5a2cf2014c03100d60bac702801501160f2c9b7888f21ee46dc017854f065648f4065835b05ea0e1419990710a6e078ca8681530afe1b8c619841d02be058c9c982f3030e0fc4014932a85d7022c035936f11322114448889d111e47bc8db888d005e153c01883d7247a0a9c1ca820308460624a4493bb23de1d4c3bb863b014a4b541ad8697105e159413383cb167e26f44dc81712cbe0bac39f85f70d9611ac0ed806f204d11ae365866f0da612b4657846b1975108e1018015087614dc018808b079638141998c90840700bc9b78899108a0f5c1538891113a223c8f7888d23fe1c5438d85f70e7d01ae03580310406108c96a808b166e00c4045802f07965b2c1df8171232e45c42a1876503b6071c06f811f0d1e179466383470df5108e04593171911080e03580310116080c1f7cc8908723332101c3cb070a3eb40ed81d5068e4b04b94811f20bd01ae101806b06b600c404583cb25aa2cdc1e7c72f2d960efc0b891971b7a45c434298250a86076c0028e31038e044c0ff80d72e290e5e0b883bf0e5e38ba101c06b0872195a035c08b002a080c045806b006238141e58c8906670e14627817109820bd41c28193258247dc1dc837703b6047cc0592af243a1da40d7812101be036c06b8119022618940ab865d050e05b402583290046135402442038a6e10ec665406b805e022c1e5806b03aa1c72035c08b006233fc644403180d610e4017801500624dbc9ba888f18fe46dc9838537040631f41d5856114ae31e2101c06b00624dbc44791ef26ea080c63c953d18e1080e017806b006225ec373936f111e47bc2a787530eee46dc913814d03120694015889124a622749ba8987130622342b282670d2e0bac39f820302fa139c0b18751106a21ea175c6e123de108c3bb420380d600c49ba936f113221141eb854f0312223c8db81a501fe2aa40348697014a0a9c3a9888d105e47bc3bb863b2cbe25ec36f92270296224444e923d072a4b54596843918fe00844c282670bee08945d082bf03ee0c94409832904061f0c3c3808d009a034a018c08b006231dc3b6806b005e1c640b2994524ee0e5c2df883b107e4a7c44e925306660cdc9aa82eb274500c6035808b18ee00bc04583cb0e320594cd79277072e052c0a68151107620fc2df929f113a494c36f8333066e563c9aa93a305ce080c10e804f0bee01a41e781f706520934148827f0592076c7008e031ef23afc7c685030062023c1f993f4879f022c017895b0bf63002192c1f705960932188c0150dbe1c341f7853683df05943e483d080d701ac017801503de0eac188936f11220c9463c8a350a6e0cd62ff9342864b4dbc4489253113a1d6c1c8802f002a0f2c82d91b3066a4d54a2893a302961b7c1ca85f70a6e01a47e192bf226a52ac00383592b26093415388948623008403581ef07561d6c1c8802f011600546448c771346331c38c816523622cdc1de8d47032606cc188825930fa0bec29b94510fb21f6c3dd8bad0f9e235c0fb9355194e17dc2bd808b07962acccb083248623193c719875b072213042b092bf079e198439683112ec50eae3ad8391002a404c8b486df0afe14da0f7c06b005e0eac0f78c7f18da1c5437f93b318f11bfe63887610722005432f92bf270614da0f7d36f1122494c00a880328a207bc64843ab80d6022c00a8ccd191231dc76381efacc614da035c06b0ede4dbc44c8845112222743b5802f011600541e5923d07ae0a9c63e8c6d0dfe0eac0f784ec87570f2c0ea8821165907be0fb8c6d070a261401083950f1a099c1e581ab03661dcc3ba83ab05fa076c41b872b1eda3e9c3fe81ee8f0f005421d85370796022c3c381f7005e1e4c18b83190f3214c43a585430eca48cc3bb84fb0c76071cc40829f022607023ccd87d0f2f55144404793849a0c1418c92030e5501fe034807f00fa05f4931815d27691cae2fb872b0e261cfa3c3c3850ece1dd40ea8f1314b63df23bac767070a064c3b9987d03b63df219ad36f1122494c01793a300d222749aa85f702ca1c64446929f002a0f2c8908337054e080c516835880d71dbc9b7889124a600bc9d180692366) (q (ReplayFast.packedGroup 6 0x1ac393403180d600c44a9923c806301ac1e583c901160754037803111fa0e1c7d0406b80d6025c065815f02c64e0404b80cb02be058c9b78899108a0f5c231888f0a9e00a4c4b94d100520f2c1c982a7236e05e42fc80a5139d058e91e936f11322114bdc81630d6631e20b1c16326de48f41ca888f236e05cc63685dd18e105ce010936f1122494c00a937528a2262cad9853682c74dbc44c884507ae223c8f791b70a9e058c6368d0b18f9058e9b7888f26ea323c5e78c8282bf00a404b8c1126ea303c0af83471739057e2a784d9005d032e04b80cb08c648f40af8347174610e45da415f946e1342065c0970052304421c8c22812f4dbc44c8845112200bc0c980972f7248f41eb839502be1d9c67f940730fa058c4e080ca82c7008415682a71e6631e40b98ab48197057c3b3802f012e48f41ca819319fe61f4a03936f113221141eb8021055a0a9c231889124a6227400a816315522e8463e807f08764284065853682c7057c3b3802f012e48f41ca819319fe61f49b78899108a0f5c15384631122494c44e888f26aa4e8c2fb806921422ecc5e78ba682bf025c9b78899108a00bc1eb82a7247a0e540c98891113a223c8f7888d23fe153c014808b0796057c0f882f5258247dc0ed80d70242037c0b183471e65058e312957d0c760df43a5877719b21c543c7937d0e7d057e9b7802f247a0e54448888f21ee153c7028029002a057c3b0838706f253547ef853702a610740b1934282bf4dbc44c88452f72057c63f8c79040631f20afd36f1132211401783d7055a0a9c91e97b91122494c44e888f23de22342a7856525d64d544da8abb19b217dc235863b0eee147c9e0409783264dbc4489253113a00a40178097077a1d9c67f987d181e4d549d1889500d217dc153822521422e72065c72b0e520bf4be5409786b64dbc44c88451122227444791ef0a9e00a40178c230e2a200c39f8c0f03e230841eb8f2304061a9c60e406b8116025c03580cb18ee00a4017815f07ae20fc1a3889d24a647b45d640cb8116322493b883d236e17746534097812e1e347028029011600540c9876719fe31dc0658ccb09a60e1cb958e95031653540a98fdf0a6d032e045809719fe31dc010806b03260ef43b3987d005200bc06582a7310a1ac40b987e511c6638465341738326501c44e925326aa01fc2fb90a08197022c1eb883d179e329a04bc09701160fba04bc02901160f2c0c9809707720bd496091f703b6044c06b811f2a1e306c065815f868e6212065cee3062a3b847f7913904f641aa04bc35b005e022c63b8ccd120a07ba035c029183500c604580968053032c0178029002a00c4be494fd0a6e158403583ab030e295c645406b802a032c01894fd0a6e5f2499980292cc63242018c0cb26de226442283d702be00a41d5806b05e600c20afc06b02be2cbc21c8b3e82bf00540458029005e032c18883910f164dbc448854f00d600c4b318347243214dc1ca8153268644849c982251fd1032e065802901160f2c03581d5005e04ec0af881d07562acc3ef8cc682bf032c01783cb011601ac0ea813b02c2060c01887f5068e192a065c06b0e4d025e5c7843916b101be40e8909171d01ae0178031005200540f880cb0a9e4dbc4478891236e057c03582b502f24c1c91397a70a6d01ae0458031005201ac065831102e65b2c0af806f0cde05c41df872f304a4dbc446886105f20084654888728fe32d2037c2a702e20efc397982507221d6c17c81f10796076c52a920f289e467c0e2806f0f120d1c3309359295a0c1c074829b000e025a0b9c0cb26de224444e8029006201ac188839103e205c43c5878302be0a9c0b981af247a0e540e081c701ae044c06d91132de60a6c0fe831b05ed05ce01781730e2a10e41a3873f306e322c3008a8482bf2254065c03100d6022cc0a8015006201ac0af96cb0cde00a40f880cb0a6e054c04583d7107a21048db90f725ea4c1c0cf841d1a9a113469840cb8062022c035815f2d9600a4065802f02e21d6c1df8391257e18ec337872f304a0be41eb883b1082218497a81d90d5a18041a38bac83b319bc5268d9b110e51fc6da415f8062022c0359815005200c40f8808b03b2032c00a83d5107a46dc0af8537260e32220afc02f011600c401483d5107a46dc41d91ff072207c48b4874b153a32bc6a98559031217e482f8fad1c4e38ac43e81370886422a065c03100520e44045806b0796076c2328a3f1f1d01ae014865f006205c401781f1072201ac9b788910622227442380cb0e2a1cfc2fb815f05a2093c1ca81c1038e048406b81130d9a1a4c150424f805e4dbc448889d0e2a1cfc44790f7111a47fc2a78015153a1d2c95f853702a610740b1c4292725057e017806b26de224444e80cb0e2a1cfc21c80290722197c1888847111e46dc44691ff0a9e00c40f88171011600541e581db03820e548908a9d054e149c3a592bf0a6e054cc6c9393014a03fc11287f71509032e01483910cbe01ac188884726de2264422888f236e153c018938102e2022c00a83cb019648f491385f9260e0f5c01089bb072a052c0528537054e07040e3816d1f8654bc0ed80d701b6058a065c029006207c49c08c9080d700a401881f12702022c0ec806b08723222035c0290722197c34b808b002a354c0c483d1107620f441791b7260e) (ReplayFast.packedGroup 6 0x5354230869b08f232d23eec28105bd147610b8811024e425c810903f1d0e1f74166851d2002273489384d28a3b09c428e47dda04200540938e871132400414687dc913308545d24895802a360a408c7f504911f764e691272122420c21487dd1d0d09260ed8fac842f085c4e6828d21220054124812705b23a1c4088ba484930a348939083139a4244a59842931363a1a10bce652042400400a8ba5042a085c74382492121224e2f895fd0416004498b8692910f172c8a844e780ee139a442c88520fe10ac7404885884a109c74246bf8be218d435f82112bfa082cc9a833900221a4c98b8bf925361a5243cc879211921ae435908691071b74c3287a090f73c5c8e748799ff609c481c486ba06e09c47fc4861825a14c42c1485f8a1a3f3a421c0fb1e41131e2558d1686e3079492886fd060e131a132c0a306e2099241bc843106d217698b94c2908f1a1400286810cfa4a5c74e8e30908b289c4554843820a03fc77548418bca172c30c483fa98618d431c99129047208c74180fd1c8920a64148f12907b00e4b09483b89fe14ec3ce48379c76040c74c4835906a38ec07a8e44906b03e407f8ea4906744fcc09482981f2395a031c5eb0e8e018a042c5eb0692186202cc059010920962de913d0c65208e08280f91e5120860829148903b03e48a4427d84fa0b7a2f6c7ad112d0e6635f83990bc65e242f6943290230844407c429224e420a401c27d0c6a290a3fbc2e30feb0fac5f047f38c6a1f4a3efd12731151f7609382de8fa70a04a7547d181e20222124c249024e02220fac0270b7a45d47969177101e1ff40fa47cb82323eb23e4c0f5205d1efe142919c823b015408e47b78c46447440442bf8d5203f480f82bf229a40623d9c059046e02123d2c45f0d1d1e662f8863508de530c0d493170d29011e36d98130a9216ec2dc90212122420c84d85eb045a011c8c4870729011e4e8b4840c8f1b10ac8454787825e0a540614773823e3eb233dc45f0cf51bee35d86fa8ed704847d6471b80be3b2a329c76b2115188602086528b57030c1469001050240fc13385751d0e1dac84587750c661fe440585ab2ba63cb22d5d5a721061dcc25b4001ab9a000485e44b3842200d4094918f207e12cc848821b2c264082259c6230252021425b84b3272e016434b86bb08be3cb48109099144620442d545fb806a04a48c7903f20be425c25b84b308be1c6c796862114464244365880f0d061eb44c785fa8c431a5c12180850d7601643109098810b00d409480848eeb3a6c36384b68ee71b1c21490908ed71dac8418e87289217243b7c42b21211dae2138e868e57174414796468e4f09f4a04411d823a021238ec5c524dd1c6e01c80552b3a090c04246ff82663eb237dc5e504861f72235c46b05351bc613384be8bf3023c04685f9207d1ace2ba84b72116040422784a115d11ac684590970da6112cc8890828d5b044c7d6467382623eb232bc1251f59194e21390828c9f1144312464b9d664082031c74300c5094e84184272115094684b903f0c4608441338249047608bc84882a320423fc42ef915f1e59000e8a3880b2a0209441298f2d000616443138205213251548104637a9f6252c37b4625a26a420a310d0210c3e1fca2fdc999204117e68b38f2c8bc711bc88145bf81fa169625b908a8aff10ac743457b8596030a28ec2151739145e45b90968a0718dcc4044ed8916125c6c944e780f62a02269d88b212113461378ef288d718bc31c8265a2f60992234c5571e4511965b1864516d9118e69b8da7186a2dda191c0af016a2bb2190c32306425c82226cd2902762d4a21dc0150ab2156c6b54439abde2d8a0c3cd2700ee12942ff818688671554956887710e21fac47181a70a4e5c92211c015194a33c447d8d7a82f301dc427925302f10fc60a984b90312156ca9e88dd11ce21f43f48875034e111c20e43ef802a2da447d8b6287af348c69486e91a550ace00a8d8d1a520acc5b543d584ea3db21e8cfa910663db21e7c26705c102f601a80bc875708647ea43a18aba1434ac0431184ce0c421bec5990b490d7e1af86470c9235aa1afcd890c9a359a1a1c3ff1acd0cce00a80af016a2b62188c9812a52600c898430fa34a4fc217bce6520bd0bce0c198d118ed0baeb58907a856b0ea4c2042b3ac8a61d2154c6031cb9093e03b807b150d080e2ac8485148907be64d86731929076600a8c80838b43fc2f1418b814a46a20c3c43324d105e6a01926882e70b341c0956e82c7054c222415f8e9a1d4c6ae40cb802a325a04bc015193d022e3a680150ce64934208851d19d901be9ae958311e101ae00a8c9a8063005464e402f802a3262014cca1002b00c400a806b00de48f4a7e91b9072a14dc0a5856100521d6c38693c2805300bc018806f26de226442283d70796022c0d581d502764ccc014846880df025c035875b00de1cbc0188161030651848d6409780d6022c1e58031035607540b08183005200bc00a813b235a0e846928c6115f602bc1568b7d233214dc0a58561070e1c34a3c96c71d7101be0459517006101ae017803101160f2c0d599a2806301bc9b78899108a00c4035802907ae2c6c15482b28063025c037936f11322114018806b005248f41ca92d116360e1cbdc980b13822ce204bc06f26de223c035802916362cf45e78b3280df)))) (q (q (ReplayFast.packedGroup 6 0x3cb408b84952115018e7168e290d9617ac2e5808500c6186219dd0911c2a3a1a19cc015004a0cec2f88209326a0ce219dc059207e01ac00a909706763bcc1398c1305a2092219cc33914c60dcc640433b939a0a34364812f05b5016684b903f002a0094800827118260a8c14e80590be2575c2bd820b04124c5c19d8e9b326a0ce435e8a631a4d016600a802500b2326a2bdc0150be2575c105833b1d361af4384926e8677304c5f182d1126d016600a903f212e40041388c13053a0a8c16889371c26081c364833b0672016453183731d362f222a4c8932d560ed445c451da8aa224c09e84ad2979123e41186071ced0e6642e81a8858b17c4449919a84c317c4c35411d84ce0982012c11d06a200920eed105008200d4c45411d802a408484b802504220774848811d20be1a9c1cc8ef304f2304c152823f002a3a1c07f82c50bda205a1ccc1dd2122425c08e905f0d4e0054810802504220e6428e85fb0da6422c44a8549050a60ec24780f114563cb22a4d09720be1a9c2d885df207e670424a87b68a3b0e640ee9091212e047482f86a7002a40840128211200209dc4598f2d022209221ccc1dd21220474810802504223a1c1268903212e417c35380153382147208ec025048a009474382390239094660982cb00d5047608e8ef303ba424400a9097004a0844800827b20de304c3ff82cb05920a8c45a802d08563cb4845839921321a642a480b100ad04760ee8015212e009408e8127047600d48829001207e09c41288c12823b424408e828d1d0e10acc87908a823b3a1c8489021042240042bd86990d4a426484587f30a0240fc08e8f2c8af701ac16b857a857f417c00a9097207e6704311874283bb00543e4905f212e07747798279004a304c12082a483bb1f2482f9097004a0afc34b869d0d52426484582413222420c2f2905f002a425c0128211200209dc0ee8c130ff60a7440a85e31e5a0aec07885be857f090484b902120be1f2c79680150422400413b8c13053a0afc1258e86857f16f413b8015004e18948a49099020a422c35d82be8f97005410887cb2002090c743880d01f240fc16188170f5a604c3df90988f97005413b85bd057a205c3fe933d03ba3a1c4a690828f93091c012402d805a169208ec27102391bee8ab98128c0f210c82a45d790523e3a1ccc39929850afe2f285e283bf0054556411d915e1fe43194057802a2b72012c025212e408482f860700ae424435381df0bae00e437d82bf1de61f2c3e4811d1e591f2e82f821b1de6425c353908b020640bc54687cb1e590afe82f90910436181c84b86a703be175c5fe85fb057e422a37dc0252042181c02b909103be417c84b85d70072099cce082790402533477945d7a0be086c84b86a7002a400413b8b9d054a0af440b93970f5a266479641dfa0be086c84b86a712c600545f1895f1d0e1bec3fb8b9d0c4a42640ef8ef3054203fc31a902f1e5a10acc4594c32116175cbc4929723a1077e10d8b9d009e425c35389610b62177c0ef8285063a40fc3c1909b0c46202460288a5311d1fde82f909704ce670413c86ff9de65334b0546fb9d0e425c2d8905f0d4e005480087f704ee1ac601388212115015e01290210c0e417c84b80570d623a1c37f8baf0d521a7484586fb21311bfe3588e87212e417c3ee860700ae2e7415286ff211604a40df46ff8fba1aa45fe82bfa72e125415f8f2c8d63181c82f8057212e1f7400a86b10c4a1bfa3a1c0f920811bfe44390988d63425c82f87dd00ae2e7400a9001053a18cc3fc87fb228e2054c0990990bca45442e49083084e422c2f18f2d01f20aea312c69d1065015e02b861a8c0f417c84b86970dfe1cd431290910da61b2c2ef85b10436222c3038f2d114e451c40586b111763bec2fd903f32fe3bca358c8971d0d189682f9097002a1f7402b8b9d0c4a3a1c40886bb21161ac41528ef30072113c15f8f2d00aa021a358d08b20be425c9cb8f2d0d620afa312c0570fba1a5c41990990d76422c08282c5102e1ff431984270c4a400202bce2d1c52084c10c90011d0e00e43a38743010e015c02d46ff8d2e417c84b86ff21221b4c36585df043622ac45d85fb1de609e45ce82a11df626b479648bba0be086c84b8015200209dc5ce829d1df63cb4459d13f133122ae82f86ff2122086c36986970fee44d4c4547f79d0e425c2d8905f002a400413b8027173a452415280f91e5a2824c4546ffa0be425c00a86ff0fba1fdc74388110bca1aec8c4908b2106112c15f8f2d212e417c3ee8841173a4e5c1524811a12e417c3ee8b9d0d2e00543679099314e3cb408e939700720a923fbc7dd0d2e20cc84c86bb2116041416288170ffa18cc42090008fbb099c13c82771de6583480046ffa0be084c10c90011d0e172c37f90230c311bfe37f8a048a3b44fc44b421780f22b82012c217212e00943ee851d0fee08541668b9d2cae20443238bb290233bcc1668b9d016a2fb23fbc51d0fed1f76012851d1cca00545f280152f8237d210ac0151749009684b9021042e3bcc28e8811042a087401290012122172c7d687dd01e204dc08f908b1e5a113c04680532132200c81f8273226d22661f582e290233a1c33988108fbb3994171451d802a085c779881105a20b6460980b51925085e10b851d0fe60a0484b90990fba04540978f2d2116) (q (ReplayFast.packedGroup 6 0x2eea115c99507d905ae442816a83eb0a1cb4f41e18c5245f20eecf1f04de3c720c7c5d1031e16ba0d8c0151b0d06766ca8d9b090236d20c7d769036105ae8428e83085241f20a2c4a109d9009e2db80272291031e0b5818e810b0fe41fd8b8c80b318bc02c88b681070a1c3178a4280db0a1c2e2862f03d218443049251040216bc37e800909225bd2031ce0b1c3209d46f640598ec23b5a023cead1dd2132c7784033906e39dc76e810120a900b625a802d0a5e14fc063402d8cce18b425a40259f123ae2001c025005a08a40128003005a44b401980470be2515416295fd131e082c3df851d00221a4c1d692c10105011e012802d000644b482f909721321a740238baf004a000c016803300b23cb41a295f680b300b40018025006665c484b8025000600b4896905f21321a7400a803300b2099c1428ef301ea0b0440a88a110261f0c40b881f011a011c2a4907b063a0d1418d8307213631e47ac90710b720cbc0ce81450db60e941d1844f1b9a034c036857680b344b482f801512d2449c79690830dfe16ec34e827901ea269c8a682c0808f425c896905f21321a7400a86cb31461f744ff8f2d1d0e03e41608817102a1eb44508047120644d4cc04033a25a417c00a80330be25154162898f0f7e20d428e8aac806744b482f8015212e426434e8c9b212e44b482f90990d3a005436598a30fba3cb460982851de603d41608817102a1eb445089ff1d0e193c023402d80660d440199001212e00b482f8277000600540128c13054a026403185f10d2601648cd8399177a313a02cc211212e417c13b85bd002a1a5c04286d30f323cb402c8099006a04a405f4063805a005484b905f21321a7464d9097005a417c84c869d006608448008277002a009436582371d0e458c3194033a002425c016905f04ee000c0128033173a0a94031905f04ee16f40f090990d3a2eba031d09720be16f413b81e121321a7400a806280b30774743403380b2425c80085bd20be09dc0f090990c3e1a7410f82211d0e42444fd8e1b0bd60fb41a69189210600cc9c7908b089626fa02cd001212e16f482f827703c2005460980590549078600a85f128aa0b1479695ed0d2e3a1c10f81dd804e207202cd09720be09dc2de801521321a7402c8be300c71b2c36798a332221ecc79690831d0e03e46ff4059a0be087c110833a805b4004001802500b2018c2f8802d058e0b54422919a805b425c00180630fe63bcc13d80250be208c48488211002a07d4609919b05920e640168f2c80c7009411890910006425c84c861f0d32077403182d303c1077601282312122425c84c8699045e3a1c001801503ea360c0ee8ef304f6304c16486b283bb426434c801505020774a6a8115025e3cb4845847908c235c20fac01505ae0b2c0ee8065182501660128003002a0164aeb945504c21fcc1628e871e5a0b4477982cf0d7e03cc54340599cca01620f0c1dd00cb09ec7794059802a2e9484c8025212e38b471480590d2e1a6484885eb2c120bbc19f81e080b300948008003002a425c02c8e9b232a1f4c779827b1826019433982e280cb0b4404440599c5a38a42f5890b2c120cfc743834100ca01ac3a386c72312094a001d097004a000c34b805903ea417c3539091045a08aa0fac05900061a5c84b8025044e08ac84886a52116399411395c105c501660018697207e425c012900104e2016482f829d0d4e424411a801518262e7410f8e871c360d3430d4059a002000c34b9097004a0164108823121221a643529099211607d416382d301863bcc0168f2d08de29020fad001004a0164117903f212e09c400a8c1305460b242d58c9883c30d0403240599cca40fc84b900104e2000c34b8015004a304c15180592132575c171812f0ca5016613886990d36424484587b303ea3a1a001c025000608a4001821100b2425c81f8623002a009480082710b7a018c82f800103c24262000c2bd102e204c3fe880b0001078611982111d0e0afc1a581a91e5902161088015046e1aec3588e8680e3205c3fe934a80c7084411782c705a60b547438aa10e0a2092001c059207e005484b8025010a01c482f99c106720a8400194551e5a288c259880b2122204c15e82c1044a03c4a738e86800701c40129097207e0164042905f33820ce415080630c46078400a8e27213212cc84885b10bb615ec5fe8961229e0af440b8813102a227c44d800311421d3c86b818930c21b6a2bdd05f044a3a1c0128657107912ce012808500c608aa19cd127173a420c19c960d2c1642442ca82251d0e0d14706406380e2670482f8085207e005484b80250af60a8425980628af7417c84b8015224e420c2bd94551e5a288c3d4880b1de6204c16080f1018515ee8939083212e1b2cb0683398f523bca115c5cb24dd021684b903f004a4004138807120be0a745ce821f04423a1cca5909080e3399402cc015004a01641088085044e08b4115905f33823a1c60982bf05423cb419c80710da6422c08286ad15b90ce6365806a810b016484b903f002a0094800827118260a8c14e822f05960b242d58d8280b340fc00a9097004a016419c905f3382304c1508085096751547968a231016204c15e82c101f203f474384b32115021602c8339002a670460982a120be40fc84b802500c6360c12480f10582359c409880b1446) (ReplayFast.packedGroup 6 0x1e1c77980b1192500b60168002804f00cc0008003004e459c81f804d044e400402781de809b4084026908b1d0e009c01980010ede000c8b3903f002a08f4800808d009f0054164811509a2304a026ce870066000c0139167207e0844000878702463bcc2fc850121320ccc241402780663a1c0269021046242443c6806d0066013481082272002000c027903f05065704013406d8066013481082312122089c8008e8700060784036903f009e1e32036c2831089013e01980030f0e3bcc0008015096e09bcbf6404d809a4244743878d1e5a0cec019404d848e00ce019905f00023a1c00a804d212208945d2404d8066000c2e2926f1d0e417c8108219000200545d28033800200cc078824880670134019908b0afe4242026c23500061714019908b0422417c0008e87002a408402782612132094c609804d00da40fa026c04f002a000c15d8205102e204c2c685910ffa202c9a5966d20020a5c7794033806600043b581de806700cc848905f1d0e3cb407c804d0422000400a800300e24264350988b0bb6360c16185cf102e204c3fe880b0f86226c162903f0c4e024c12b867926b6034a038c07120be3a1c79680f9009a084400a80030106613488094fb108a117c1fc40838be2000c314905f01f2013410887a5068101c6019909120be3a1c79680f9009a084400a800320422a5c51585df0d42081411b909880673cb4108905f00023a1c00a80332132020c116807121161a8c64d4071800601c431785c501aa0a2433340d5a0be03e402680151de63b9c19783988107417c79690990006171474380f9009a005481095c704661784403908b040a1f141339131207e024c19c4033a0be3a1c79680f9009a08440008033204208b4041408db03a2b6a038d00120be03e400a903f0dee410415d858f00e1020e001905f002a020c88094fb08be3bcc77383988107400482f80152c421bdcc8882bb2106648440b40338006417c7438f2d01f201341088033010a020c2f280030c52417c00a903f011a099c37b8a0f03ca063a046c2050b224102019d05f000618a474380f9009a08440198083a30e01b600a800304ce0a24143820505763bcc800858d3056205a019c211065e0d02000ce65000100b607d80f321161e1c7794027805a000a000c21d1d0e0054001905f01061a5c0138001043e08948009091129617ac35a86c11de64264845803300da3cb40fa903f12d6189caf4901680db1ad436086f31296174434b8015009a023423080d50f86204c160896b00da1862000c02701061a5c82f821d1d0e005400180e91e5a515484c811701e203fc0828ef32116252c06186c12002099c14490910b6e000481f411784565154c5186d102422a02074c02701061a5c82f8e87002a000c07c80e921320afc161881710261ff43e181172122622c0d49001097e1ccc14041a9850e449a08bc04d00061714360908b08c20354213808d2106512477940e980061adc35a876f2115009e041869720be3a1c00a8003042208a40d49099004e03c407f81051de6422c50480c30d82420c1338289052e42442da903f00024002013c1a921320874114805f0422020c34b905f1d0e005400182c721221b442ed8027002a189c6f582c31de6204c04a8117113619ec07441a9845206a410e42298422020c34b905f043a3a1c00a80031e5a03e411a909131160b0c40b87fd045240041e987331de5020e82f821d1d0e0a14848822506a2020c0649455045642643508bfd067e2a3408285a4867f0724589816127d9020e1a8905f1d0e0a148488225043a00540018f2d01f2020c84c86a131160b0c2e788170ffa0afc162c3fb00050afe82f8003207e0afc6f5894b1de5020e82f80f9009a089400a85f1058a40fc049833f20be005400185d112962484779808308be0d32013d03f2d3e07d41338027200106a61a581a887f718bc4a386670de240021fccef304ce0e66046834d903245721a0d05f002a000c81f809301aa1f0c40982bb307e1bda19fc6f7200245fc25f4285850a0872163c23504390afe82f8015207e1bdcadb4285800608d438e421d9d0e000c8108285057e0b6435c86c505aa1b0c84c908b212208741a08f2d22ce40fc19f82c71de50d0607d8a80857f0a1434b90211d0e005482f821906820afc84c86d1302620cc8a3826710260b0c07f8ef3330e3eb215fd0211d0e0a1482f83412122177c10c8697009e005400186b7211604145158f2d057e08121a0c219002a000c35a86c121320984845433f843a000c2fc8eb309064004133880e8677000c3c38ef30bf23a1c079804f112e201c3e2833981aa0cbe22f84b0850b399414242c780060a543109184850b0d448108e87002a000c82f8219050a0b1c84c85e104c2422c19c90910d4220cc19785cf31150ce682f8219009e005400185c5065e081407884b6865f099c7e880838106000a163d02106a20a14743905f000609d484885df057e1e3410c804f002a0814078955c840b200410242bf84ce502437b85c312d50a16743905f043200540018f2d01f20a1484885c504ea4264c09914710260aec30b82bd84ce3822041c9cf01063b9a142d05f1d0e03e410c8015000626648a38813057618dc140c2670fbe3b9a13ad16100050986082823284a7000c11bc26728b500b6016866884671a8c37d422f8a96))) (q (ReplayFast.packedGroup 6 0x5406a8655052e35fc9778cf081ab00cc0af808b01aa005408b814f070a304c05a80e8829f053c00a82052b62095a06ad34f002a035414b8cf102c2529c1aa87f127122f7a06ac153022e100400a80d51685053e00a834b045a56c208bc01519da4c6c5b1408b82be00cc0bf811725fa072c9fb958708fe0054045814f1ade35fc9268d7a829f022c00a8153029e063c3228274831f12e42b4801518f20d0c6b8871f02ca4f2420e408b802a359c6b5808b1ac1045e21d8015022e19546528d7f156211646bd411782be063c0748015066602c46098ae100ae0e1408b40e982a600540cf81e10fd605944748cf501d231e20c7c15302be005456c8d671ad61d346dc8c13070a063a0bfc0330caa6554065843b0632054c00a83550112093c18b8305062a39347238e4f0daa17040bf418590d221dc3f58153002a23840cf81890666304c1c282be82ff22f40bf818503121f5c17891b71036067c3fc83332c05057e1a4803282035dbc20682631d9102ce0e893f6806709241c681a7050a0924019810d05da0144059837f071608dc6108c4118d2318c0af8100846f02d40a983ff035259cc292818910e6356c42d864d08b5069e1248033050a02cc1bf838b275614cc0868051039e054cb39886d23fe0fe46108c41046e4bf49088c6903124d740d38c2887f3054cb39887111c606a429381892a66356a142c0b3195500ce124838d016600cc58080b300662c0c3a68aeb04920dfc1c58ad309d22a8a124c0b3006103560c189de816702cc1c884d7071a0fc406a82e283530ffc13840b3835202cc124837f0716043402883f907f60a14326821c87f7043402891e51a710fe6086805109ae36ac6af83cb87fe0d9e0c4827182a63e2c20e4249816600546578d910caa360400a821d23ca19344cb8d2c816706a4059810d00a254dc0d480b30716135c0868051195a035605a89a4816702cca9b82e281671c540d480151ad603546bf91192b0e12bc25581cb1b120d34059834a81ab005406a41a9806606a41bf838b04922c1456b8aa71fda2bba124c033049219545584249aa6e00cc55c41a9802a00cc5564179882221520a7c2711b1102ce0b08948806700cc1d08033016603c41bf838b018605e40588ebf029e00cc059837f071605e41e5890102be07344fa97f082f303c406180511b5234d46258fb51d6a2dd40e68ebe82ab3d14c818fca829f00cc059805100660e341bf8da732e6356a059c03300a2053c019838b01e2030c26b80b306cd053e019838d194a053ca848daa829f3294019814f03560dfca848462829f3294019837f029e2d548f28b76829f0e2c0e680f10186477c26b404d8bfe02c42ac83ff088a4cb4bbb8f3908aa05540a78413082a1bac371863f28c500ce00a804d049234a46b480f132e614dc019839102f100ce6c78d8d035200cc6c34179a23211fc0788c130666606c386814b2ca2067c1fe8178809b01341c8801507e2195407880c3182602cc29b836780ee0ffc71f93fd1dfd01361f88249002a327c0269119190211fc2ae973100ee02c47378367109a1f5ca1e43f1802a324a197c0772a3d0b0eb28916d07fa052c1979806849300541248387070a363c6c6874d1ad20b0c60943ef82c635a2161c64d016254cc47288e708fe1fa488c819f02a614da124c385002a304c1248c930c9a2394161847f2231092600a824887a7159c2104399802a36321a6c0151ae90d2e00a8b6c8683149c3bc433f8632284a19dc295157e0ce60b281f4865f4c2c0bf42e582c249a215dc18302c20aea0c3c153083a21cc43b910b0f761fac8648189030e2b2a171c6550a6d05de0b28176811b154c04642c79ada4d7467642c58eb20d82069ca7d170e2ddc5bf80b301a50b0e39a95090a6d0136b9887350a6e0134473887524bd069e0a984b90e9a156c3c887e110da23740d3841d08a23c8a15fcacb0162347a0bbc15302ee067a10ec6e904390aee864815302ed0ace00a8a06852f00545b34295802a2b2a144c01514e109860a982611e7d0a168f28c4285030e2c26b42758aae59cc49188710a46238c3bb42719b2235fc6ba89a91ad5098691b8ebc84af2dbc5a983ef168505e60bc87e484a7054c0bb930c84930e1c64f4237964e31a4620815321d908d62cb957a846707bc650423180f64eda111ce551f26088c7b5422d96da0ea467a4205922e0812115d48f17d108a61c38c80843b593492f4205abc62d0a0fac153334907860a99123250506a66b48a2915bd063e2ad811708b235b468f8ced02ca4d7447891ff24a661d49418422822f2b8c56c8acb11f62afa080c56907e103e638c938c81d3191423440339ad236346948189056666f456f80b125c239bc3f286df22da59440a583fd006605e206ad537193d034e2a8885081273ef47cb81051cbd02362ab8ca4810703f40818e3480e30404751406d82a610ca027cbcf19d901362a99724805b00b423d403395be12646b4402d88f213dc2978584804f429c8028271208d000e0198003004e00043b982e280073a1c016908b0ede013484c8e870066009c00082dd00060a540278ef2805b3a1c01980031e5a00b40138001002a01b41728a87051e1dd2036d5c10065013e00185c505060a3c81f926f0c964002026c275004f000400a8027009a5d5c845404d8066000c0138001002a) (q (ReplayFast.packedGroup 6 0x7c65340d1894a01dc44e884f24a60342074d36f0ab606243a9888f236e47bc0d2877701ab09e429c40d3a182223c8db91ef20d90346a1e82b880db007c665404dadee4dba014c38b06fe0f9c00f80290cd2030c0268a9b188e312425384b71f7d013681e91df15d100a66108d9f15da368ccbd8d36803f01341a9804d071a0134036810d00a2073c00f838b01a600a426b80d109ae02d433482608053007c026806d00520dfc1c580d30cd20434028954709ae03540749751172503a637492b307962d6a06ac1cf08b9034e655804d06fe01b408680510052551c0cc8cac80db00a4026856d00da157c3ad8383071e0f9c1ed81770b0e146c27983753209034632686491ba901b602683a1009a0144068975101a201341c580c3003e19a41bf80510052551c069806d09ae02d4bb2406d803e00a4026954700a20dfc06980d10716030c334801507d2240415880b514fa01b453d40d397222e4c8f28b5a81a3013402880292a8e03440c1815321921f949298871083a0b9457992a915d503465ba950916ed022e00a8b69052e4ef45b2405f802a31ba026c05f009a0e44014875b0abe03a202fc05f01150136026803080bf218c02f804d003e034406a865501a60a5a06ac01516d6300c0d640d180be013400f80150052132464e85110e4618ac06880d316d210e423290ac81a7072c08b405f809a007c014805f0356060c0e8958701a632940d68ab1223605849708395329d034e0d581d101aa034c00a816315bd035600a8d6901a756c41ca911a80bf017c045c0150caa325a02fc0d3009a0054014805f15be29c4c6a83490675017e02f808b01a610ec22c40d38116013400a802906960e6457098d5069234ac0d38cf48117013400a802916c635a46b5865531aa0d246528d1f067233b202fc04d003e005401481b11ace2da402b865531aa0d246bd8d27034e31e2026c01f0e6a017c4318735003e013402fc6550359013600a804d00be2d8c00f8b690992022c1c3839116a6135c21c8366811700541a584650439017e0148a5d18aa072c97e801f00be157c3ad8391236a146c2c484d709f6454c23f920b0f02110436f84f50302022c05a80d30c924eb2069c015068609c2045c01519da022c6b0405f80be034c95093bd0699034e00a8d8918f235c4374808b82a61c640b283d280bf005468f91e51ad501362aa801f002a017c5b48b63126624bc144849f01160e1c1c88b5309ae44ac3f287e7109e21c442d804c811700545b1855508b20d2a02fc0150052034c1c8938109ae0ccc02f808b157d017e0b1805e81a700540698c13070a017c00f83ff030d034e00f802904ce0e4c061866931060b8474884dc80bf005401481850dd235ac1c8938109ae33b4199808a803f007c140801f00525ec400a8c1307220e1402f833f0caa05fc2fb82b3143a27845058a0d08220ffc24081890ea6400c426842c80bf005464e805f03564d3c1cd405f85c612e41f88015003e304c1c8843b070a00a4bd8805f06962d945a9925f0ace10dc019886c80bf054c00a801f18260e4401497b100be12bc93c81cb14ba5e34168853109f21e7433780d324be21dc3dd80d502ca4aac0bd85f700d21b4c14c814281ab63a467740d3b1d20d3202fc015003e304c1c2839100be132400a818507ae1ba40c48cf5033e2b8200fc01f06a6034c00f814f00a20dfc014954701aa27d40d440d3803e053c028838d01aa00a4ba880d2829f007c1c6837f029e00a2069d5470ab25ec40a980d3275612bc0e785310b1613e43ce866f02f21934374925f10ee21c43f588e3068251ea0bcd8e916fd034e26480b500da034a00fc0d504ce00a400a801f02f20e4c3ad8b25323234a41e58d7c82f30054014818f02f214dc506817e82f300a400f801502f2218c0f0417998aa05e20f0c015126205fc5b54179b1aa0fbc56f401f8e6a03541338015005205e41c9875b003e64649c5853702c60f2c56541a78312067e0b28f6682f31cd406a8029070e063c29b80b500da4c5c00a808b19e9035601483f12a8e069c028817910c600a4bd8800516ea24d406a417987e2069c028837f033e05e20d3c3f106fe00a40bc876d029f099c88c95870a1a1574190998707d20f740a7419f8052551c0ccc6e924be054c9598877263a2d520c7c55d08064d3a0bfc0292f62001406ac0d5067d05e61f8838d195905de1c784d681a729f403b80d282030ffc2a88178803f15b42af875b03325ec49a8810109e613e400d801f25f6110483a415f9fb2220a0a7c14f0f42220c67287650cd61cda0a7c6b71fb21cda08bd3f7095600a419f8723220e14c43ce86bb1a7504063ad855f26a213e497d976d0d0219f417c83cc81d30cfca388701230e1e0202fc0292f6200141cb91972d96625c0f385f100be1c6c8a587632ae207dc16587aa81ab470418c83052405032e0c1830e80671d4c0c4887c805300cc1a98033002a00a4b3380e91ada15640658b6f01aa12bc2558d8b1aee4ef46c09339029666b2074c0330052599c8e680d5025a032c00a934706920e4432a83c5040a304c08080e9016a3bd421c81832fa21f84578931e81d3045c65240d5806600a406581d12399032e0198029002a0e4432a8c131eba0ccc7ae834901aa269406540d5802a2b646528ced00ee05da045c16503c100a6014815f0116) (ReplayFast.packedGroup 6 0x61e9b7888f236e05440af8cf117762f7a0c2c4df07ee102c006930483030c5c3a3813902f748cc26f85310b92471c30b416991b2008c06b81db233d057e0a88ca480ff01fc64e405f86a2017a0a8c189186503e60c197d11ad5017e07c8c1306aa017a07cc07f01f104e60c4936f111e46dc8648c9681f30e2c1aa8c9c80ff005400f87350052326400a87350052327c00a807f0e6a00a402f97a51122494c6098385003e075407c815102be04e40b091812646077a09cc54d0271057e1c2834706ba4ca45a141518a9a007c0698b43068e04e626c8b0c81f35e944489253113a223c8f791b7111a20bc94f854d0aca0cac1ae83c11bf632043a9818912f605fc986948900660d943a886e10dce05340a8809101f101fe03f87350052017c609808f870a320203fc7350052023c03f83bf18dd01fe04787352fc214dc2a697a5111e46dc4bd86df00fe05c41cb83470272057c0e34139a8aa5b2a03fc735005201fc55f88c119d901fe39a8029138e272c02f8c1306b215340c497a5111e46dc0d280a51122494c44e87532fba18ec4bd86df070a07dc164829f00fe04e40bd85f70a06530c398408f8aca1534bd2888d02fe223c8db930d03120694015889124a62274417929f12f61b9c37087532fba0cac0b4839506ca436c1b082e90c46023c07cd35527463e0c07c417f87ea12ec01941698e6a5f8429b818912f61b7c014801f02fe076cbd2888f236e15340c08169038106065e2888082ff15340c497a5111e2244929889d0ea65f7431d897b0dbe1cd4014805f18260e149aa93a30bee01a409c835882f715340af81c702d313ec2848de90f3d057e2a18796827346dc0d280a503ee0b24126829f027261f431884fb0a06071a09cc5430322220434996c481ab649498640a9ad764eea02fc01500be00a464f406d979e0fc202fc029002a3274014826707260354036813901520ef43b3819330fa007c6d8805f26de2244929889d0ece0ef40c99355274617dc03490a106b102a600f80d3002a02a209cc01f0052035403680d304ce0e4c00a8cff01534dbc4478bcf16c501b603680d50052099c1c98015003e076c05481390bfa00545a1959f051104e68fb8b308153099c1c9835b002a06ac9b780a9111a5dfc57895f527e101b606a802904ce0e4c98b806d0272167c2fe9433177a30fcc41872d0226037c26e868f061a18a439b4139803e034c00a8b692fde2d0a036d31706b6005400f81db0bfa02a45b4806d051102a69b7889124a6227444791b7111a4a7c578855b002a060c0879417034a244c4878abf02a202a40b087af27e1035600a8029003e3262069c1ab31dd030e9b7888d15e20352036c55b01a500a61c5806d184200a41bf81390186057c9b7889102d2310458f9509039205ec02841698716057c9b7888f23de46dc44685650ab606243a9930d29124eec619877702961b7c028817f0ab638040b4803308922c820bfc38b03922c6a0afc38b06fe007c62e8c3d164647940e4944324765fdc02840c38ab60e2c1bf801f0356060c061936f111a304496d8753076a19bc3428c15188a251460b413980da04e41c5837f02be30420bdd44322e248ecac18c2482bf0e2c6108c1d1bee305209cc06d01870e2c60d406d8052030c036813907ce05fc0c0806d02720dfc0bf82d90716057c0bd8319062e05a459e417f86fe323c0c1817f0fde46dcbe88cac82ff060c06a8cad076a11b4bc3413982fe0f9c09c8181876e2cf20bdc319062e0c540bd417f87ce01b4990813987160dfc0af83e5027105dec858fc682730e2c18a86691ee90356a328c7c818700a41bf80c3027203546468029018604e41f383d906fe035416c838b02be0c6418b831502f605dc0b48b3a82f73dd414980512c3a3cda0bbc189195611b42ee8cb70fc21a1457883b528ca31ea06ac0d507b20b647cc838b06fe057c18a96a6827304e41bf8c8d009a333a09cc3e501aa03a4a8480512f4a22441bf813902ee510c8b8923b2b0631b206ac0e906fe0f740e480d502ed04e6bd2889124a6223c8db855b030605849f681a501920294bf5813882ef5e944478bcf16a90356bd2889124a622744478bcf23de46dc446929f0ab60dfc0c1816127da505c0d28151015203543bb874b0f3e1cbc66e89e713ca1eba0b4d443247648ca08bc9a31c61030e0a78fed022d00a61c5837f0052030c0b48c210ab205dc2b2936f111a223c8db91ef02f62a640c4875329121ddc224852110f905ee4608c1082ef007c54f80b107ce3afa0b4c0290ab20dfc00f816902ee2be456a85dd236e223c0bcc4950af105de00f8fed159e5e945e7888e82d30dfc0b48177093a413c647417780da05a63268fed029e1274472414f803e0dfc64440ada1d61772014c38b029e30842ad801f00522a7c55184d9296100a61c5814f1842156c014869706fe007c625897712e6311c61b97a50aca06244bd8753111a223c44886e70dc246dc8f79489261a1ddc05380ad029a18ec0bb8e010ea2201432889bf0e2e22b44588f79103605a418681f31f3d05de00f8c4712ea25e41f483dd1c622e7c26c9946829f0e2c1bf814f003e27bc5768acd15ce5e940c48753111a223c41791b723de52243bb827304f20d841ca815f1f360fa4816414f822e0dfc0a7890d1a6d053e2a797a5111e46dc8958c82822f))))) (q (q (q (ReplayFast.packedGroup 6 0x223c2a78179309e2b620afc1890a9e17740d1933b02bd05fe014838d070e3204026854f00520e341c88c13031205fc9b7888f236e17740d281a302be02940a580290ac21c3491984f9098215cc1c6839118263284c1792fb2e42016435c819882ff05fc9b79201112200a41c68c9d18de15f41a38ba482ff00a41c6834902fd06062ee815e809b00a41c68387190200a41c6806b00520e341c8804d26de223c8db8c130bba057c2b08a57193905fe0c4854f26de480444791b702a2068c99d8cf0811f06242a7936f111e46dc0a881a326763602026c029071a0e1c640854f03124dbc44791b703464cec09c4029809a007c6658029011e013466c408f802a023a087d3e926b9023e087804d193e01341bf8c8f009a023a087c04d068a327a026c04d003e00a4666810f0716013460d837f009a007c644804d068a1d3400f8c7726ba23bc9108ca6814f06242ad83a50e9a4d7447791b7106247bc9709489058a22fc3bb80a7184d043e0bf804d802a00a4087837f009a0e140c2414f802a2dba087c04d029d03a600a8c1280ff0d24637404d802a01fc1c2837f182603a4026936f111e46dc5e78b63021e2b6203fc07f0302069c640418180fe0134074936f111e46dc5e78b55021e2aaa074c04d0a9a007c0748181070a0dfc60997a5111e47bc791864d03532d8c0698d68830303a4026807f003e06040d381d50899069e1c58c10830301fc026826726de223c8db8bcf16aa060c3a0404d802a069c1bf804d0301069e026814f80fe00a4648404d802a01341bf838518261d342a697dd0c9a069c026c07f190201fc1c580e9009a0d142a6936f111a223c8ff91ef1e4632344549413029e6524612414f8cde0e5431d936f112222740a783e90d9617dc9aa8c6c81d303a41bf838518264dbc4478bcf01d2069e1bf8c9281d301fc1a98c8080ff005401480e9002a15340d3807f26ae2cc203fc015005201fc074c1a7194101fe00a81a72f4a22348ff935d18de069c03f80e9068e153464e84d9230101fe2a6922900fe069cbd2888d23fe4d741a48abf03126534676407f8a9a48a439a81a70ea615342b2804d005225ecbd286df111a223c8ff91ef26ba3c8c2dc8349138a272403f97e929f233c40a5850f24660b1c2978641089200cc27284bd0f1e1bbc33788c31d86222433b8cee834f03a40d3838b0052308a0d3c0e906a60e2c2a6834530b6480461841999dc23b6c766418d96f2519467e4187994262c463f40e984ce0d6c0748392829f099c8ed404d803e0134665814f0052007c0268ccc829f01340bf8187009a053c00f837f1a9a2e2c0c683a70716316caa087ef236e5f446cd418786fe013400f8c890716053c026801f0ab6306cba688dd2c8a2cda0bfc01f005d053e00f804d005e013400f8cc7009a053c1c5804d1836007c1a9804d02fe1d3400f8189237a2aca0bfc61511ba47fc9ae8cc918ee50dcc698cb282f700546c8404d809a025c0268cd1009a00a466c804d06fe323c026817b26b62cf20bdc02906a601341c58c2106fe05ec6af936f111e46dc2ee8daa82f70dfc647875907163084014997b26de22348ff808f19aa2ae4a0898d306d5023e9008c7c809b01340bf806a80ff054ca7c404d809a0d2403f817b002a1d342a6808f06fe0e2cbee86470c8a30da0bdc01502f605fe1a2804c82f70d6c1c9807f009a1534bd2888f23de3c8c44691ff0e9a007c0bd81db193a1c54a088ed30d3a3e6413f829105163e3475f85351ef105ee2a697a5111e47bc791863d0c8622348ff91b712f61d3419580f102f61b84a088671105e15342b2817f031253e46f88363029a078c2c9417b9bee35a203fc02900fe00546c5837f1ab20e2c0748c6480ff0054014807f02f506060148ca082f705ec0c2837f03010616609936f111e2f3c6b6417b87160e14696407f805201fc1c58df72f4a223c8f79671189901fe6fb8d6c809b0054014804d02f60e2c1bf818119160e2c1bf807f18210606621936f111e2f3c69c417b80520134650806b011f023c609807fa6de43a430a405f8c0252d2026c02900be01fc0268c7880ff5e94446888f23fe47bc9ae967119a5017e02f8c6f0716303a02fc02900be5e9444691ff32d9017e1c597a5111a47fc9ae8ca08053005402f83530051017e02f834900fd017e00f805f193103e67ec887a80bf05ec02f8cf506964dbc994888f074646dc69580f9132d017e00f817b03aa01fc02f8e01030a5e944468af1111e06040c7838531ce304c1ca8bcf2a823294a828b42830b1c8c383850f0e060c5c182818483035e9444791ef236e22342a685650e460d6c3a99489261a486c019976b0eee052c36f84490a6263ec0af405f82f65e94447805f030e06041c28c13179e324a0c3d7a5111e47bc4468af10a9a1d4c3bb818718f251945b4418788ca37dc9098cec82f7061c0bd807f0e4663540cf818e830315340c08d26830f05ec03f872300be06642a68187033f1c1c287874883332f9c67a816532c906460b29378831f336ca828d228303336c6ed8bc882f705ec03f87230e8e0c5c18283192866336c4f08d2b13c64dbc82d9305111e054c693885723de348c26f8d1f07fa126c322979c82f701fc18c830500be0c5c3a38181143e287467a930520b6054c0bd8d7e83030c1418b83190e8e15340c0860d030a) (q (ReplayFast.packedGroup 6 0x8c0fe81a900921c3c26a804a80674dbc44790f7002a327492f8c9e8063087403f803326de224444e801518de00c4ba98c9a806706bc03f802b0326013c10e80290ae615d41dc8171258247dc17a980b01ae036c08c811f0226037c95783770a761d2c019815702da05a40fe82a52dc20122019c0290a6e00cc9b7888d23fe00540f7878f09de543203fc21d002a01fc1aa8ba5045e324a019c0151b161a4410290988057087400a8c81006603e4027821d005215d40c4802b012e02440ed815f02a246cc36f90131d2e12dc7d241518eb64dbc44788570052005450c8a1b15be054429b870d03c649b431d8d871ad2129c58e80b10296133c22b415fa6de224401480151396271c6798abf02a214dc2b0926d01a231e20a8d36f1122494c44791b702a64cdc1424091812e4dbc4489253113a223494f803301f2013c10e8151050214dc386856101220594a90871926aa4e8c0a585f700d25c840d4835905ce0b24a5c824c8123013c015809701f208740198189050214dc386901300521d6c0f18561098215cc00a8ced012231e20a8c02b012e1d6c0c4803301f2013c10e80290ae6005450c8a1b02a21304386856124da078c6c38d690123126c048835903ee0b242354151802a33cc0b2950d0a6d025e10e8575012e04e60ed80b780523eb204bc0f9043a00cc0278015193e4dbc44791ef0a9e1d4cbf480a50eee18ec1ac80292fe9024605288cf2d8d00ae015803301f2013c10e80290aea0f0c04b865f016e076c04895650a6e1c340f1878b0eba1d7c0e18303041902de015804f043a03e401980970cbe4dbc44791b707860624014854f016e0b4429b870d0ac2078c3c5875f2c7e5c840a581a1014a62e428181c702ba39a204bd36f1122227400a81511b1633dcba98d8e80570874019804f005200ac09c9201030d02469b7888f21ee46dc44681890a9e159400a84b902a6636420e8097012232ba05bd36f111e43dc8db888d0312153c2b280150972054cc6c841d012e51f465740978eb221f42238c92806703e40194091a66e2b8a019c21d0a9e00541a3828a805706249b7888f23de2234133854f0aea159405b8697012e1d4cbf494f9277600ac3bb8e271f5a16e4019875103b61124048865101e2105a05bd36f111e47bc8db888d105e099c2a785750aca005464f87532fd253e49dd802b0eee389c7d68003029a00cc0ed809101e204c422480b70f82062a07cc21d01f20d240af81d882fb44d4357415f802a0a4c99c827302960a240a8c015240231ba07cc21d002a0d24640804f043a03e209cc01504e103e69b7889124a6005407c8355027233d40c88be68273143c383936f111e47bc44680290a9e00543a997e929f21ddc0a584df192618ec05285750aca113c22480331bf2388c0ed81372eb103e600a813880db389c2248032809f013c37281a4809f4dbc4489253111e46dc02781a5002a0874609806d0eb64e040d58537050a17740c7406d843a0054609936f111e46dc00a806d04c234aa027c1a5002a087460998d526de223c8db804f0eb6057c9c098f1031d013e014821d002a304c13a81a531aa03e49b7889124a6223c8db8723069205440c087070a1e0d540cf8703009e495c0b2905b0a6205f40a5946f00f6137c1a786bd224e3bba0c0c0150302348a0a8d36f111e46dc00a84c902a2063a0d2c291034a08740148257052d013e00a804f19e90a5e00a8c6f00624dbc4489253113a22342b28e272781095e1dc8256852306941a4821d05222b04149c293002a541464b4293802a33c49c18cec8523005410e8c13002a327c9b7806d111d0a2682d8cf6834b0a2413a8015043a304c014854f0aea3eb49b781db111e46dc14882d7052606940c48c808527417c05282790a2e273a148c54f002a0a2e5d284d919390a2610e801518260d24640936f111e46dc44691ff002a17741634285802a51446764281a6de2244929827f802a51446374275843a01ac10e80290aea000c7d681db0266128484542738eb606aa138ccf524023642130c5dd1ad5095e0c9802928290926014859703fe1974b1f4237903e1eb44ab423380d20002116c029075e602c3b381b31d2a474436e830b0612096427c884709be1974b50421d80520d4410e4229876e0724c9b421d8aea00047d681c90111062e0c494890ea61ddc0c58362809b15d402640338ab600ca102c69704650676b7c93fc810b021486a4101890204020a2c145033907ce2ae885e83cf014414b41e380524afa0f0c0292439075601486d68363007c48e41ab805245a20d4c0290651069e00f9868834700a4716419987e60da20c2c6351d3905fe0148e1082f30e0c62840d3803e417a026c0d3009a0d1463c816506a64dbc1a88ccf11222ebc44e925309c605f2069c04d0a9e0d140bf8179068a0d441a980d282ff0a9c01495ae81a74dbc44892530a9e00a40bf80d3274505fe63d9781174105e663f8abb06a261145da40d380d2000a056d5f7040e05bca05408f80520fb2026c2f70053007c0268029071a00ba026c01500520e34114818902f20624026817f00520e341c88c13070e007c056935b01a6023c2758185035211b46b9418580520e341c88184811f023c0cc40ad96c602b49b7419996de034c6c7418598264dbc875815e82f300a41c6854f0722304c19981a5236e) (ReplayFast.packedGroup 6 0xfac1f083510702019c02d89b701020144286855d1be606bc08380890e6601cc8308e8d01fe3be2039ca8f1526299c7f58a8280b701cc002892906a20fac1f0856d0702016c02884c10a1a44640d796ff020e022436088a280b70d44264805b06360c74206808902d201d40afce9f1d26132c728405b800a24a41f5807306a22ee40b4807503020824afe9609040e17cc368815f000e160402d418182a239ac1098e7282d329ac26481611b922bcc9468ab682a339ecc468fee80e7019c494835102a2014403989b702a656c47c38b1480e724a41a8815100a2019c1f5807300ea054c0b48e7b0a323d420b4c2b7167225bc5be415f933e37820a8c3eb07c200142b683810a1a15746f981af02be041c0cb8bb680e7054c03993270faa2bc455d94a7155101ce0398a7880cf0014494835107020f84c0583eb0ece50c4b81801102721cb43948067002e38c4b5181ff054a041c05297fd2ab201440a88b7d162a2c5ca488b0882a327f40a8815300ea391c72582131c9105465be8a6d14fa4aac53d406792520f84a18871309f20e043b38011000a0d441f5806715020544028855d03e605a20a8c151162a4b1c58b415182c2060c7b38bef258e2fc2033d43109f21d9c3d0872d0a0a142409c80112e06602c0a892a50112186c03388a3060e07f4010872482a3160c29792af25220c1c88184772e225542084c0e521760422040d5b1160d01ce53f8a7d10de29ea02dc0731146381cb03805b0101030e10f8225201500161a98345018631dc1a880c3175a0014061871f02a233220b9c1fd313d05460b287e2800b030c0028ccc818700ac06140cf8e2a1d343748c5e818700140618353000a0d44067854f02a2136459d40c3868a030a0abcb9516a2611453f40cf868a26dc7f440c3966e0bcc6664073abd6377a002c35107020ec43b391d3000a4c5c06781930366030c0d0817330fa0c1c0c0822d030e01ca067c3b128621cb428284f90ece1e8498b80050702474c1a897030302069416683ed02ae061c0d781c31146033c5ff41c382320494099829b220611dc2978fdc835f0c6c18e8307255e48ca0d2c1d3125106860158bfe830300148e9801d80fe3322008c01d0022002400c8120800b0ec43b38571000a06040c987a128622ef427f847083233cd40b7c2230442087c72e40cd8c02331a002c38107621d9c0c081b302720c2c1848307000a030ca1884f909be08b474a825902bd030e1f585fc80e72ee4451400587023a5412d83b13016072411482cd00e6499406680050d1e05bc2ca96810185060698b8180831f3f141f5906883030d440ab818f03a60d440c38181032231e4b878b08832306440b28b8b14f22c4cb6b936e83235fbc58896e714ed06060e98351030231e4b878190833f0adc554418183020d4438c8151175a23cc559418f86a20ec40ab94310e26063c0cf8b4b18f2570c584419f96725fbc59b418f831e054463b419182a22f020c7c35107621d9cb81818106a20b340c38151175a1804834940d043240920c5c2cd07020fb20c3d1d30c3506060a88cc682e3514ca90416daa2a5b520b4d7b31fb9057e0af84050082030a0afc0bf0092173c0614157859e00a41d88767002e5c0ca1896ab301604e41f685090a0a1cb4394839d03a65a8c0ff82a5022604946a441518052153c2ba8233021d0486c0596be821f05849cc90e4819f153c8728891113a2ec45d09753175d030e14d82a504b6198a027c9dd0242013a036c06d02ae01b41a280c3019d03e61d18c7c819f323c036c0cf021e00a4bd2888f236e52242b2888d0ea65fe403680f8821f00a40158575019e0d147d680011c4e074c099812521163bcc2a7921326de2234495844318e1033e1a280cf06a6323207cc02b1665033e015854f0aea13641a887b0812f439444680972c8a5074673409796ba043c5a6401380263162048c2491c6101fe014807f0aea00ac0788a4680ff014403f83452a0a2aa203fc07f06a60144a7e800f012201441a290f9019d01fe03f8353012e0144a7e834500a254140158b51169a632c0a998eb169d025e1a980f9068a2a9404b8c78827300a48064097954a025c63d40f980a20d140158138819f00ac07c407f80a2033c03f815129fa01420a8c02b14de00ac0078b5f06a643e45ae40cf819e057c0a8835300a201fc863888f21ee05a46ab925f1aa905a60288169218e224419a8d5a82d30144863888f21ee497c646415f80a201fc01590c71122494c067815306a62d74c75952116be4e9c5a0415780562cf20a8d32101d904e60a98b8481f3054c82d8b4e819f01fc648807f191601fc1a98c8d012f1c549d9409180562cea03fc42f00a1013e2d185a70d1a1bca025c0292115012615582a4806700fc05f40318dee3ecc773402b805600c40f8936f1122494c10e807f2cc609fc29b403180560874014857500623a54019804903b6033a024c5750062087401580331b626354027876719fe0e7a019c02b006208742ba8d79009e00ac20f80318aea087409c8031043a01fc015835b009e00a401982d104ce1a5c078936f1122494c44e888d253e00546378c9d02ca1c648d993552a424e8c11b88170582417a019c1af00fe00ac0c9804f043a00a42b983b902e24b048fb82f53016035c06d811902264abc1bb853b0ed200cc29b815702da))) (q (ReplayFast.packedGroup 6 0x1f5457894650fb61f3c5ca82b70dda063204bc0751ab233ac15b93a30fb61f3c3768d3880e7005c1a9834516062b2457f860100ce29fc0e68fe52b0e11fc028908f15dd019eb0c85152a96052cc0d8050809f0b3c32f81b120261d7c815404d9d160f7c73c4037b2e23a2a00bc353068a0844076992f034e0f7c077401186a60d14003838f000a0044167865f20261b7c18e870d2a5e1ed4028807f01321a4c36585f7002e00dc43490f7119a01349a48d10809b1c5439e4037a692345200bd891009d00461a98345000e0e3c0028011006e0134033801700e631da00bc353068a0014015854f012e1c5400b406780ce2bdc57a805f1585019e015935b018501360848715009a019c03a802b0a9e043c07f404d821203340268ace806f001c1c7801106a60d1401b8075020e00ac2a7810f02ad041e6e88d152dca373201bcafb020e2c0a008c353042203b43ad992b2b760f7c0d5807f006e0042085c005191104266ae8ce71aaa2b4c6a784a70056153cc288b5c802f49f400b8c78820f2bfca9195c281ff005c5ad40f991962354a0e922b1f8103365678ad7157a53d453740178c024d9c8604007800e005c1f580a7803e3eb200bc353068a029c00b8007000a0334647818919b203e468c816501fe07345cb90e1294d03feac380511ece369a07cccd9042230d40398b4f039a624a066cb05158e2c040668ad481a7054c11840cd8c0a52d2040c3a526ba0594a5a808120a1030e5368a7b00be29e2053c345002e001c00280c3019a1e540c4855b003e00141f681cd014e01d445e814b02a60144286855d1be639c40ce8e7f281e31fa053c1cd0312156c00f8211014e01d40b288bd03ea052c028916d0a1a15746f9870f033a39fc1d28b3e819b1e5400f83ed039a31b403a8c9120522cba061caab0f2a007c1f681cd01862b14564882714d9030e00f80c320a2034c19c805081870e9455d4017868a005a053c3a328ca41443f791b71062522481d80ff01ea07f473f896d1e49005e0038005002e323caa38b3d01f22ae40b094a52d661fc200bc0072a8e007c00280a72f62005c12480eb015a38c41ca83e12b0e01445dc85d72b6229b453d8a7514e6059438c86e908cd02b600d800d017e5bca053c0a7015a0f8406681890ab6551c2b6821114d6030c02884c10a1a5bfc03a88bd029645b4077c31d2d09033600f80cd20a2034cad8805081a7007c70f856d04221434b7f901b04322ee473f40cd874631e40cf80d2815b551c00f958707da01441ca95b1015a030e8f2950700ea094a056ca7914da29ec30092aa814f2aac6368c8d2dce322a040c8f1043665a2003c7f5000d019e0338d4e80e74d7461d88f080cf5c1c6a6405b874a0baa003c34500525ac4002805b000e099c124869700ce32246658ab318ee029c66640678042045a02dc00500d9001e002800700da00dc29c40119f2603346644007800a01b401b82f6800b0d140088007000a1d84c65835107021c3418580512ad626dc040401186a60042027d2b3166d004600380050022003c166876106a20e04295831d009e157c0e7954931560fb49b685890c3619642798265053604a4039404f800a00441a8800706160c7437c82cd00b6003c16698cb07020fb49578bf9009e0e24033800080e7088c0b78e53044a3dca003c0050702001c92385610abe1e0c1f0801106a201cc0568307050e05e2056c051075a0b3405695eb2c12081c07789f72c3a0642056c2cd1fad001e1a28353000d007623b84790832466a003c381000a00743c1924725220a1c957856113da004400798cb009e073cc05835105fa0c24866807300a2073c166800700cf57ac09981190c361a2cc238144800f0434b048207000e586c38880c302bd00760c58011800a0e0400883df059e019c185870b06e658bccc5401186a60d1429580050ec20d44008855f248e06ac18f830b063a014400e83e129ed00762618a1731961d841c08bf906ee14f400e89b720f500761f696852bfa57acb0495f7118e5bfc23e858115ca42c483382251d31004600880050ec20d440d5807280230d141a88011063a007402dc3e11fae57acbcc401d80220c2c002870d0dbe0d4c1a2876131960e041bb819300a2007403f815302da2cda008c353068a14ac002876106a2491c0d5852d0022144cb7f4011800a00441c0878307c2016c1838fd6802300143b08915000a1d841c0801103260ddc1838309068a0d4405680511d5e1e0c083821d006f2acc15b8cc680230e04002876106a60d141a881d321e600440f1803717f20dcc14396852bfa57acb0495f72d3612d40b781451ee100de2b08309060e1384b639685021605f2008c0510702074c002801128f24abc1848307054a01240208d84802300141c0876100220d141a88661006e0dcc19e830702a100de002866103a61d8409c838100220d141a8828702a2056c4fb8037021201fc559415180a2074c0a895eb2c12081c207819082a3074cc4f410d83020544c4683aa820f054401d871080e701fc5d640678702491cb71878280b705e41438fd6800b016c00281cd07020ebc5f083ec80b70d4c1a2800500b604340288381059a073c7ce806719b22cf4afd95b080cf019c0399537167501ce0b095b1251a0ea463d406780ce2d44a488b9880cf05849468cd680b70d141a980051252) (q (ReplayFast.packedGroup 6 0x19aa062c267018907fe152806e83e7197403741ef83fe01ba0f6c29b00dd078e133866483b70b2403740b9817201ba05dc0bb00dd074e12c806e83930c447ee806e838f00546bd40bd998e029c55a800500de02bc053801f1de602f443f41c5b19e17d20e1c55f0f1105e600281ed000a0c7401480090f0644e40e18307063a05e20e1c0050636449c18e8fc3005201bc0e18009007e1e0cb7a8051008e0fac6c240479ffa3d3c023826b1e96132c81a41c3800a07b20cccf4f008e09e47ab9081099642520a6c63502e5008661a818302c21c542b483a9056a5074a69882d0a2a147c3ab875511960534278873b0e7e16cc0cc40178042005a0d9c0212b5104860108120836300841b841af80421ef20d2c0210e410616010818483430084b51419f80424dfa0cec0212ed1066e01098b2832f00849824195804249c20c8c02128d1063e0109680831b00840ca418b804225f20c3c0210df9060601091c082fb008487e4173804216ba053c1cf014d05be2a996c882db0014a754169800a3b9c0374167800a401c037415fa23e02420abc01516c50556388815504d63c3447a8efe82ab41347a684cb209105467d8832d1f3d05160aa8050822f3c1c805826f2095043e01092670cca16a431487bc8217007c90b41098cbe01ba083c6c5012103fe05f809081f307a40f296f32a5201ba077c29d1fb601ba076c005139e01ba074d41323ba0eca06ac04f0fdd0336c31806e8187109474540a98f8e0a84037409185464074037c01518260d4c048806f09ae005496d8c12812f007c7ce40918056306a040c0151ac901fe00a8a1480e7066c74c406f868a03a2036c09d29aa439c2a24067b30a3bc2032d12709b5017e84b80652001016e7bc8fc704f63afa027d0f7236e6364c11841c809b060ca2b9540806f125c301908e8023004455d4023ab3255e41524017a1fe0654011837706020712008ca6b07522aa2003c7150dd25f949f0400586a2001c2948353006e2eb401b8cc9006e005c0038011001e001402683452a2a0724166804f00b629345258c7902ca0e94a5a935d11e220ac19b99711fce07f4931405b80be31da027c037002e3332002c037002e001c008800f000a013c1a2805b171e2e2c02f8b4a80b7001c0078005009e0d14b788c351b9a34541159604809f354c6a68b590e2a180439f834501f101360858037802e00140158353006e01345ea98891629013600380170022003c0158353006e00149b7888d15e247fc0268345009e2c649ae8b08809f153c9ab96fc809b01fc2b08a5717a500de00b802b000a4e141a2804d006e059402792011731013ea3293890fe101366ae8b5d154a339a01bcd1b26b62d3200bc01700fe014400880ed072a6244ad88b36802f09cc008c00500da2eb4008800500da001c1668029068a0d4c6448ccd18ee33243ca8080802300140368007059a005c4ac8c0112ba00dc5248009017600a40fe8010806f0d143d84017800a01b46658353000a01b46648037000e0b340148017076e07241a2800500da64c402689d113a605cc524404d805208a46638be9119a47bca9e8ca6806f001c014801703920d14002806d059a27c44f98a4903fa02ec14d88b9313d005e002806d00520d1464482eb18ee0e8c59b4011adb23bba003c351000e00441a28ba080230d440088007002e157c01b8353009a013c286981b31ae052c02d83a50a2a01bc58a405b96320e8c28a404f806e0624a6d8050809b004400b875b034e06ac36f934900a100de00280071745005e0088007002e00dc1a9804f00a214342ae804d181201bc606404d803e016c1a98c0b009a0352027c16503ea30349b19282806f005c00880072a8e05941a98037162e2c540fa80d500a201360a5916d0dbe02a201bc011002e0e8cad880512b0e0fac00394650fe2494c3f78831236e007ca90814b22da0c7481d8bb2802f0cac0088007000a2f5c00b8bd902ca0d4c5ea928d00a214342ae958311e23dfc9f0401786a6001400380112a8e2c2c542816712a2253c5ea928d00a237ccac383fd07c20fac00b809117a5005e0b384348023001c008835117590046002806d00220e3c804807e80230d4400b800700220d141a98bc317822a0c63c936f00fe22442b080d08023001c0028353006e567c0088bfc806f2a14545802b2c46299a00bc007000a01b41a8834506a62a2c5fe8bc100234f745ff4007800a001c1c78011009e001c0088353068a08440028073002e01d4033803719ce31e40268097169901361d380c3289900de0338017000e0044039807506a60014066804d172235540e683a5006d0136003801100e6005c03a80cd00ce084400282b701de0d4c5ae83a50c362ee430e804c819b0ea4a5380c3ab621fc4028925326d2606a033c01706a60d14108806718f20adc300861b031d019e0088073002e01d400290292dce322c1d28b39039a00decb88bb91cb1005e03980070022005c1a98345042200140618ad315fa2b141d2806714f6635c1778bb900f6180c01b406780ce2b12061c005000e0d140088073019a2aa41a28353002e019c06181cd1fca561c23f805100be18148478ae8819b00145554097839a635c1778bb9055101ce0038011002e01cc1a28c7e80e7001400383450022005c039809700ea0334077c1cd17723982066c0752746) (ReplayFast.packedGroup 6 0x5e4510404983ba3a92023c5d100860802018c05f04ea62b2008c0a7008e05b4142958700a202841a88005003e4b6400883ed039a0e5401880492f62025c03286e911f208dc7fe406581d64b6453e8af306465d547534031802200140508351003e157c92381790061012600292d900a2012453e975115d9012637491e100cd004614295870382001400f83df00921b142c49291052234f435c96ab06a20194050804702da01441a280108383007c142958706a2019402480a107be011c0b6805103820c6c1a28307255e5ba4008c0111ea50706142800525b2007c1e84065800a08ac203976f0812165c087805d80120472024c28501420174ac38351000a007c024822b2ede098c087405d803e3f94362878280930f7c00292d9008e05b4142958700a2028400f834500922bcc1918ee880931ba483c8ef12b7a02d4b568a72808f0a140508735000a007c05392d9008e0f7c024805d09f6250cc84405d850a029c39a80a1000a4b6402383df0092007c0e085330b121b14c84404980920172023c01f07da011c1d78065049d05b614280f106a2022400292d900ee02bc71b40a1850a561c18e8735000a007c05096d1020e043c0b683d0821f001404880ef05b24b62083c10f2d6d0286002801f25463f9496c80a10147041c0cf40a1a6da27a42af801f04ca028c124825f0efa028427a4285800a007c0e792d907d60a1418e8ee6850b1cd40e7800525b20fac023801f1dce0196002801f00ca14dc206835102f20c6c0cc827f8c5e17441034065800a14342ae835100c9011e00f819f0152174418e8f0f033e001429b840d0636011a132c55f000a007c2b6828513b6249c02c421984c209948bd821884bf18bc10b405d800a54c413f926500ba3b2a127c00504b6059a06ac18301aa5502124c00513b60a1c082424181e24b62111c5ad059908864b280ee819f154c067414d83d205320e1c01f0385085e08e8004841f07ac36c817283ff15740f341b18b3206c20f6c48b10c90736bb7840d290a04120cfc9cf03d90336288801f10721c04066819f0f064b6436280f8833f144400f810b0f064bc43ae819e820b26040ff41038a622d1a07ec59d03ca16a41038fda81ef007c74340f581e2039600a824e810704c40444049895200140e6826132ae13dc1414013809200540e88f0b193a039400a804903a23c2c254820f00262ab407a808306de162c049c52f3061020e0e8866d0a6e2ab404e96972f6a3fd4b88840901061ba4049822105b647f45b140939cb6024c164831d114503d610680f5013a5ed4b88829281eb3904aad80f501ee3a840818f1081ef03f4c4e40e5895201240e882610506018627b858a8093004c254801f000a098414184f70836655c41c859b08f218d41f592d90da6081c2e88ee6802712a4009800504c20a0c27b841b1072166c23c86350d7a01842e58351051d004e25480130d7a0ae41b7809d0a5e61b2009c20f09525ec400f801300c2039404e969700923b4416840e589520394167847681cb12a427b82ca810735ac2668ae117ce085c2b7406185820b12009c20f002a12a4bd8801f3076004c13082490506106c89a99bb0b3611e40388ed115b22b84082864d2101004e03084a903d207dc072803901062104009856281cb60ec00a84a900e22ab2041c1d11e1501c60388e99010603da030c2410952027407280612836620411185cb03d2097c0a686ce84bf172c2d087690362097a16dc4990ce90b46c3682cf8a5e0dba166c187092106460c6819081ef03dc72142cb83a2162a0fcc4a9057103ee0fc81fe80e303ec03842c989322f6a163cf8f07aa3ae2162c01f25b22602160c62f0b8a081a15cc47b08f213dca78408381063ebc74c40839f5e020a0a6c5e50299041655883ff15b103de07e80f71c7103ee07d82b880e33aa40828070857f228c10a415182a23e3207acf911d7603d478a41018cde040215ccfaf1d5203cc76f426da0ee40cc136905084e3000c138905e856f00a484c42b580f63a1a158c70d08190aae0148e2885530d440bc42a584861b4a151c02933810a86193831327990a7e01489ce84cf0584a2040bd80d602f42a7834518f200141338183154a439444791b72fa23692133c06b017a00ac59c415f84ce057a14ec2671b6d043e133837c80df099c087406d84ce01b2032c26700c9008e011806e802f005c03740ad815a01ba024c04900dd0486090806e800b0014037425784ce095a018c26700610a6e13393088533099c6cc405984ce016214bc2671c390a4e192806e834b0694037429184ce44e2147c26714850a3613393f88017099c005428b84ce24ea144c26716e50a1e1338fb2850b099c5e6428384ce3402140c2671dad09fe133849284eb099cb07426384ce098a0d0c1a100dd09ce133969e84e3099cb23426b84ce438a132c26730c9098613394d484bb5c74037425b84ce22da12cc26727c9094e1339700831f063c037424d84ce52da124c26720ad08de13396108467099ca0440c184ce0302117c2672af908b6133919c8457099c893417d84ce05f2114c28f00dd07e60fc806e83fb07f40374225851a01ba111c28700dd0886141806e83ef07dc037420184ce080210fc26705b5087613382dc8437099c16f421984ce0972109c2d100dd0836165806e8413099c334420784ce)))) (q (q (ReplayFast.packedGroup 6 0x4ce0827502050006050803103da00a400281690002049c11d815c83db00a40188005054e08dc0fd82d504e100c601480a100620012050c7f5000a096c01480050142273a0f5c0292b7d078e00a95d8800700a400141dd805242d2012c0290049070600a81c100222ab20e0caad005200141a98eb50381073e0148000839b00a482f41c78b8e083a0e0d2d91de506ee0148ee6835f00a4360812909a506860148e5683374b6402f419780521e0a0c0c029315905de256822e82db00a4743405f8052017a0b4c0291cf9059e014810282bb626c14d415b826e05da0a8c24b010d03ae0758228821f18bc0f141038182417a07fc2130da5030e0618e8908564272061c427018503f60f480fc81f708fc14b40f7800a09445d240f5825605da073c02b1931034e05d80fa81830304066c0291de5030613c80b38052425a056c01506bd02ae36988410d9d022e01f80c080ff162c09592d880df0264062401b807e0542006c0ad001a006c037800506ae086a037c00d003602b43d3401f803e02ca00dc511003601fc037800d06aa02243a2834932720afa03fc31d003501be05687230a220014a6f807f1cda01ba03fd1d30036007c18e8166801b28e40538511015a2c9431580ab0036007c00698d50396441c298946f063a01fc110400d8a22006c006808b0956160c298946f0d121a1c0c3408b815a03340458156819b0054066839501ed033628880ad164a18ac055801b003e4ba4c738765063a0882055c511015a02ac31591cd026e599a059c55f2d5d02ae28880cd0b0614c4a37801b001a02ac18e80d281571c8c88c85110b0614c4a3792e9072a14b49fb81cb039e02b42b883550bde1a24285815d0166005405580f481a7007c9fb812b012218d40c340ab802a02ac24b8ca4819b006c05684ab026e441c298946f2b0e14b488d812f08fe1c8c288801f0ae20f7c18e8091220617bc285815d06aa02ce00a80ad0166359c0e380d317c502ce0598ca517b635840a98bf48167325c0a993bd04622f7200dc0ad0a22284c00d8355019a14c4a3791c70166131c2c540b3819a14c405992e907be0e542ae801f003602b41aa81310396039a07bd5b1192d039e00a80f501560ad45ef40abab6202ac0ab40cd8166006c2888941220d02ce00f8a130036144405681a70c560d54391857101661e8cc2f946f10760e54298874b220e160cc7298e3039604b425581050b96185c2f3815d002a039c06680f596d256c40e340e79aea34840fa8d6e819b159c0f68bdb161a03545ef40b3803e284c28880ad034e18ac1aa80b3110e03ba059ca13015a0d544438511015a069c00d862b003e0414059911b10c24ba2059ca13003e144405681a7003618ac0828099014a029c31a83550bca65441ca879b30ba033434783bd0956160c0d4854702960054059804d16d102ce026815703ce02ae01b8b0c80370d5400d407f8c6a18a4077401b8036284c056801f00fe4ba4a3780cd22c2221c08280ef01320db485d81a880ff006c50980ad003e1d9c3b2807f0a2214c488387650ece14ec00d8a13034e0034056801f0ae21e6c1f0862b016602aa066c0ad003e51bc8a89161110e165c11040ab84420f042e580aa816715c40dd82210bce172c0d7407fb14a458444382208037284c0568247003614c444c910680374594974400d83d207940568511003e2c94006862b01dd003659280ad0a22007c03f81e903ca003400d862b01fd01fe00f8511015a2c941a98015016601fc0f481e5001a1674391862b0816638c1598091141a191424b83ff025e428a059c015143902b6288801f019a07ac0f480b301ea02b40819350815b007c06680f50166039c0d380ac81eb07a40f2800f021d039e38080cd016602b6056834901cd02ce059954732aa005448840cd81660d241a980cd01ce0a5407a86df0e0e58cc55840f5819a144400f8a13032e066c5e586bd060e19f411040cd8e463c5c340867d030e088c06640e78e4612bccaa97f327e503360c08a1281670054059954701e20d5407a808901ed02ce066876d01e20d4c056c511015a51bc2989350815b1a0433e80ad01ce1aec05940e7803e056c50940ad8cfa1a043918511003e1ad435c8e6d040e284c05686f5034103360b48a3901e25ec40668353069635fc6ba815301cd05a651c80f12a8e63540668d2b1afe65cc6b5415b863a061c00d800d03d203fa076c1cf000103ae11e821c80331b044a3400f801e0f9c00c800b01da003c1f380eb0c5e00142e882a9040d03ae00783eb004b002c0b4401987d6003e01480250c5e001400782070ba2002c73282c6801f003c0148005004a18bcc5085cf0b9a096c148966300120064028815b1b09003e012862f042e00a41a8800f313603ac132800081d7009431782170012196c0a8802900160b1c0024025800a00a4075800b004a1b144e74025804a00141a885d1052e03ac005816d05b2050a0b6c0051f36139c71b4025800a00a40124151800a0d4410040eb800a00a400589cf000a00a4104800b01d656fa012c00b004903ae0bc82d31f363afa050c5c30ded002ea7d800500164b6416c85c3012f00a437b400b801600142e180292165002e00282bd04b2082496c802905160f7c1f582d329f6082c1a2800b06e64a44185924680170014005830302a1019e96c800480cb) (q (ReplayFast.packedGroup 6 0x41e440c380023282050c033007612a43698001018612a49f980a1042608341b7800125820d62050c001095200cc89a80e509525ec406180d3226a0aac019856d25fa0b5c05080390051028600081e50402165c140817f0a820282069c53f01a5030e01984a901ba44d4061822525b2049c01440c38002037489a82ab006612a401d97b10ada038410c82d90b12030c072c21f047600a2061c00125fa04c41e381e30185038606e9135006612a4109820d011200a206ec033095201b601d86d2806712a49f9806d01ba10fc07081c101ca090c11e803300e103962e58619108217a423d40e1800201b406e843d0a8214fc89a85cb09524fcc0f2803b2f621a5c97e8ed50c32084416b8243027a240c0b98093078e078c03280b304b2083c406822e81bb12a4069d3eb08ed01b62e584a927e6079401d806d0cfe1af4420809f0b12038406e8113015208cca6180d303210386254806d0b121af4341867f0b9600ec2b68001013e07940e880e1036a0654a618033015101b6254858901ca046425493f30ada004c0da80e3037a01b429f82610c7207f409c812080db172c76284750c3213f403681f681cb05ec08c84a9007602a411e80838b12020c00080e502d905ee08c8151807e568a08cc4a900760464367411d807e031208cc11f0b110436124826504d207d201dc4a900761ad407c82b9021a0464502410d89524464bb78030807712a401d91192ede00a207cc58b0b1213dc30940cf89f606e42c54093800208a412f82ff0791018e0888125005900ee049863b095203e40318109223200ec0448015095244640e097b106aa047429b86ab000235b40678d6a80c712a4086806303ca1cac36886290d0605f40bd820680c704340cc86b90c52067c0318150833312a40cc410d89521744086819985721b448b381ea821b174408640f9895203e42e881f3021a0ae408d86d0821b1ae40ee40f9895218ec07c81e50e561b44314868302e605ec00a84a90da21a0c33792fd021905ee0f2875d0abe067414d410d83ca05cc254911900d25ec408693f30a6206c20a8c17b040d03e6254911925fa00ec034863b2f62054408c813103f23b5407c819f0cde18a40b98015098a05ec103810d034a14440c3874882f715b4084855f00b10436000853702f204340a7817b06950436000810d193e05ee38a86e90aa61d34b29942a821b0004086415189520662086c17b02c24ee2049c4a931ba0444092858b0126162201ec5950b2e1a542549119007a52142ec403d8b2a165c34a84a922321af4306860f00d607340d4803d13ee082c0a8810c839b00046f141c380023252051c0a3057d040631d810083333f147df84251f6d064e0fb806a82f3005408e416b83260ee417a825a82ab05545fb959082ab3e647df812f1d7d04ee000813a802300540084145868e01aa08ec001193901e603c806a81eb00040ec40ed8002077a073c6df0385029e32280b28143559c0c6408f80020f3a035c0010429019e360803080cb0944124842704f1014600080e6808701e40b64031852205b4213804a805f000416d4025800231ba00dc001043900460008c9e801f04ac05b400b800200ba002c06b0003002c002800f00020f7c0b34001804a00141a8822b00860c1c00082b300220c6c18e97210289004600880ed06a2003c021802500160c1c000808f063a085a005c025000a002c04c811d0b2e006a005c011000a002c07a800b006100963fa80248087029c0084025804a010c002404783ba010a008c0b707d6004400280670375010e0e680a104e900461a9806700ca00141a8822b337601440088179008605ac11580a9008e09ac0aa404380ca00141a8822b337600440bc827f04360144002822b044606640218d3d0402165c0e7422382f200142ea96d1040200240e74065802202dc14b830704460d44032800504fa059a111c001000a0b74111429786a200144a5983b054605ae002835104360046008800506a20a5c2e8816a85bb0f8c14f4297800a1fd4151983b02cd085e002822b07c20c6c159819909c20142008c00500223ad496c80cc839f085c054416b852e073a057c0af019903060608ee281db04c40764029805205aa051c029014503f601480fc81a700a406942db8052313a024c029009103b601480ec80c700a403142d9805225c216ac029091d0b4e014887885a300a4435428780520a1a167c02909a50666014819884db00a4136425d805209720afc02902bd03e601480f8804700a401140178052005a090c02902410b360148792859700a45fc42c980523bb20e4c029039102a601480a8858f00a430542c580521a7a082c02902090b060148f80857f00a4ae842218052088215ac0291ff9067e014819e856700a495742a98052389214dc0290f090a560148ee8852700a479342918052420a147c0291d010a16014903484f300a482942778052388213ac029200109c60148ff6812300a404842658052399a077c02901dd098e0148de484bf00a41bc425b80520dda12cc0291cfd09460149054849f00a4775424b80523ae2124c0291ced08de0148f2a846300a478e422f80523c92114c02906f5088e0148372841f00a481941fb805240da0fac0291ce907b6014909082bb00a4810410380523cb2050c277016500c601499c10009000601480a1000a) (ReplayFast.packedGroup 6 0xc42e5823d033e200c01f86c7019a057415b804b00a600e4081403f807e00c2022c031044e44b40cf804502b600c400b824d005101160188227002e006c12686c50051000e018800304125c1414e810a80831b14047403f847a006a00bc0410062005c0cf803f0472017a020d2d9002f00fc018801705ae08ac022804100de0602022c031002e0b5c115803f00bd005e01f8031000a0114020812f0256000c33680172cfe02cc16287f305a21a941694045807e01140cb803f015a02ca022c03f016602b4158804480af04dc02d4045807e174c002870102f20244022840b046a0172022c5ff059100fe03085cf007a628402b803f2ede1ccc00294ab008a4ce411a81790bfe045a030c0570b9e00f412982bd03160b3202bc03d0411015600a81d0807f173c018962f007b00c436286c3007900c602b806d0e6600c4001803100da00fc02a80290b8a0184087806680c300c403682bd00aa599c03680312e5e00a202ac03f00e200c4002806d00ae04b410491cd057a05e4b9785ff29f60b0201fc56d006201c4036805703ca00fc2e88055025a08248e682bd31420314031818b046a018404d40558062001401480790bca01540324079805200c403680790a225cba03cc06d006220e4104406780ca04341638067084e09a41384031806201b2038d2d900ad01b602b804712060a8a033c285084e07ea02bc05702cd018e2af800280af015c14f406184c609dc21482a880af015c4a381ba80af011c89a803080ab012c35182b6809b641c0d0403d83da05b4215804a807744d41674039823e02da019c007092a002a018c067059d00b60a98266804f031c0e240178cda1032009c7390c76039a004c057093200540bf4007802a0462000c4a92f6200ec0008007001207040098213020a018c092866f1e1627a406c8178802712a400481c100760004003801305320984082828302620182009c0ef024e0242004c0f1000e0224000803b0012637410681048013000401d819a800f00b43419767002e0054000803b2f6212a400384f70a220a2441f805502f214dc4338105014a009c2fb803103824bf4009800903b205ec0eb818311a100c629b81790062002401940278952001c27b805500d900260468008802732bc0a7815307fe507a004c6e90e2a4112003c02d2ece005c000803b0952001c3f986bd0072057c1648453001210ac2128409051d001e00b802d00760004082822d0cfe08844338099007a11cc28386832ece00540f497b10952160c36985310a66151c2fb80270382004c85d940b072a61740d4818702f214dc01880070065009e01d8017005a0004082822d0cfe088443380a50836141cbb381e92f624bf40c7813905f60e5406981490692052c29b8027009a076201ec001007612a402a8105007a160c2c5852f28e900f601d800100aa041400b97b1095200b4341883f0512074c85d80130cfe15b42c1858b0da614b42978477019e06f428582b303aa071c01e814c80ab00b42548017051200e610980708067058c0bd403182c632ba016c4a92ece00ec36491790061009e0bc97e330f2053a00bc4a92232000401d8091290a000401d80ef02da005c109820d00f2070200bc0010076024407784a903360b4408a812b0856109c01686bd004d000600084a900661574206803900aa005c038c20d0382010c0354017833e08f4014400180aa070401c8001095200cc2978ec50a6214b40f2803b0ada01c405486d30d9e3f8404e8013298619fc11981fd01c6033c0d9801701060a8427c818480ab00e4000803b0952015416b80a9027a02740bb81f680ab00cc29784a900023b14298803b00aa02a436986cf0156172c0a6867f03610156019852f0072157420684a900fe047c02a847880ff00e4019855d081a12a407c80558d7a00a201cc0330a5e12a402a8477083600e202ac055007300e401d84a9010e090c11d86d2800312a4019852f0abe5ec40008ff108f219bc03f92fd024a3c2c0bc813b02ae053c0ec80e903fd01fe254800100764b640df822505490006019803f0abe151cbd8808b25fa000414681131e1605e409d8157029e07640ff83ff0e2a1ba4a4e8605032500060458033120614bc254847709ee000403f8212800312a4019852f08f211dc28384f70cfe4bf476285330a6214b40f2803b2f6215b436985cb02e6024c090800104da020e0f285cb010605ca045c03f0952070496c80bf044a025416a4083836207dc7dd4033814203fc0a88033007612a436480ff01160284254803b031a038c04f80a9041a020a04fc0a1013e1a0c33f808b0ada0474a61418d8952077207fc08b006612a401d80fe823b07940f781fd031a065206cd2fd0cda04ec0ab814f03b203a40f3408b8142022c06c811d01160284019803b0952077c16b811b045600a2045c4a9007600cc050808b0d92077c393816883bf1b3411980a8800300040f140eb800203aa056c00101590776000836e82af00040ab4081800202020a7c001029d0766000834a83af000426641d18002081202bc00100ad073e000843a839b00049a741b98002075a0dac001132106960008992833f000410f419d800207420ccc0011ac106460008b6282ff00046b3417d800235ba0bdc0011ad5048600083c68233000464940e580022d9a070c00116610376000835881a7))) (q (q (ReplayFast.packedGroup 6 0x4a842ff967b147a1fb433783fd0ef659440a586df02ea03d41dd96c10049007e00b800b002a19b417680e1023228f40158011003e00c4034800b00de05e4374802c803f005408c802b0022002c3368a3d003e05e401780a5004e0014000803a8057002c0158031800a125c7df402f802a002c3368a3d0232019c00780050072016401b806a804f0054005866d147a4a8408c401fa7ee002a00dc01503220aec65240178062006c00f800b00b60054013800502323f9400b4027804e002c02d806f005605e4a848010803f006c018800b00b611fc02f8061000a002c00a81190026007c00bc0a70021004e0148437000a002c00a80c3002e493400891cd002605e200dc00b0062016c00a801b00be0184002802f001a4734014801102324934061402f8062002c00d817900be00142ff806108fe18ec00a81190052156421b84110fda0ff41ff8df31479006e018800b00b6009c00d8fe50021009e005805b0cda013a00dc0310016016c00d93f702f1006e018876d004e002c02d802f002a1cd401a95652cf203240288053009a006c08c80290bea01240fe803d00ce01a4425403d801e016402281b7000a01ac8c5848500e500d6374863b0062009c00a839502de00d40078059000a01ac0618601077a237c07a40358062002c02d8015006a018c0338051014a046401dc147005100d6018800b00b60054034803500ca03240288119109600a201ac735001600c402d8055018e009c024804b005e00d400d85f4806b015c06e40278016016c001803900be003c01d803d00ca0a2c01a802709f6162a01ec00b00b6002401c805f0cda01bc0078179007e00f40088003002a01541398a3d0dd20ad201fc00900220054059864d023100e601f80388087005451e8163023100c6018835500d61f44021404f802a28f2018c179006200bc00a93dd004900c60058005000200bc00a804f02f201d4018916d2ca2052c1fe8119004a00a42438170806300c40e7802f0dbe002c2ae850d0002005408c80250052059424380b1086e1c64ac192b910b20952018c70d006101d60bc802f002a14dc012816526924a3436f80310021013e002835500d601d4383804e80eb002c00080150052046402780750585013e0058001002a00a408c88ff147900be1a4802f0ab605e400a800b009e28f40a991e524be1ba407a886d10ee43dc438825723ee33fc0b591ff0f762334471805b01861d2ca098b2b297e1dc438a866f01ee001431d962524fd013e0bc800b0aba14341a3843100d500be0bc80150036002c008938103e2030c07a87590e2a01e41a3806b009e28f4386981b02b200c4002860125be4d1446588d5072a47fc8c88331165600a401780510109013e0c4801501861c543ac85690aaa4b1436f8031000a4b7c466804f023101e600580150296054cc0d8a3c805f0624005801500c2046410180288057017c7f2400b801600ac0174071800a0844301861b0fa2397201cc039016501be02f93f680db03c40ce4067828603b2032c13f01d9018e0a080ec80c312ac076405f895e03b202ec13301d9016e0e580ec80b3076c076405780fa03b202ac11101d9014e06d80ec80a3037c076404d81ae03b2025c0b901d9012605d80ec808f04940764045823603b2007c00f01d901062b580d4807f0024056403d8012041a018c031032d00ee00480fc80730024104403380120972018c0090211006e00a81a48033005407040138e2a10442ff8489251e1ee444e874b0025005e02a80bc8013002400b801932461d8400d82870545006e01880178346006ca7d8017000500c60048019006202a200bc0170012025a00dc00900320aac02c829e8013006c007819f0076006c0078009003200cc14e99230d8a012a019d2d90145006e0018245003500c614e9922801300e40768031007203b42468499094a002400080328073003c0028497000d00ce00a8198803300642af80328063128c24c808080330064052803100be012c01c8003026a08ec0cf4039803200c405281668063012c00c80a5000600c42e880fa806306ec3628135011d006600c92d9000604a402540198abe006401881b91d7d00c601c855f00a1006601880c10ac23c0c14f81bb003210342e88f071dfe10a407d8e3e807300e407692d9055a3b8c01c92d9007a0104781403d80724b6402f8039033e00ee11d80028073033401c800f008e00ec481877f054500ee0078561008e065c20681af009500e600282af02a900c61538154802f08fc4a5400f842602dc0988003802e0b3c0188003048e067a001c003001e00c2014c0150385000e00b816d005200e413880030076109c15f403b807200a4001803d02da00fc11880f301da011401840398092000e01d80390005012601e816d007e00a402480f301da09bc00b82850062109c15f8045826e40c201fc03b0062459c01e80390052023c08f9030807b00e4018803d01e2023a01ec03101da00f40b68017052a109c127403b82da005c01480b3007600fc2138452807f00a401c803100ae023a01ec137049500ee14a827b04e100e6014803d00bd00a600b8031007200ec36286c3005100ee066803102da00e401d80eb002e00c4014808f02460a4c2148236807705b4079803f006203b400b803b005100fe01c80eb006100ee09b804c807300ec0b480b3008a) (ReplayFast.packedGroup 4 0x392001c00d0016004c00b8015001e002400181cf00d2011c02e80110322006c0c181610a1a15748b78c2d02964f643bd4011816a1204127400f801a002c00a8011023200642fb8603000a017c00791190da61b440808a3c80330034008800b002a005c07081610232120400c817900f6423c99f8a3d10a6424c3dd92c2803301ec30297ff26f1004603581f700b20034208800b002a04642ac84370902004451e850d0aba006400e81050046029400f870f2871007e005840b1be5007631d87ed07fa37ca00cc01500d6004451e801706aa05e42ff80270009004600a8119002e5d44070400d8056003400b800b002a03840148a3d00c215540a980110192032a008c00b0002001400a801701c2058406181b500320044b3381790e2a00843ec814500490066005800102a6005400b80e10306030c876874d21ba03d40128019072a010408c401985ea0784165801c801b002c0068179003e004400c818300564aa429b402b801600a40309118804f07340054019802e006200fc017002a1d6c0d580e1001600342af8033035a069c36f92b28027002c00f80610052002c00f800700be00140138011239a018423f93bd0a6e14348da8012804f005408c800b003e017c23f8061000a19142ad8017001600540708029002610dc208800d02f2)) (q (ReplayFast.packedGroup 2 0xc12080ae8003000c0218015002e0384001800701621564005818302c20004849814b21de49a2000c003002e01b4005855d0a1a001c0b180770012000400280b102f201c4068806b0fca1f340fb9337065e052c153981b1ce21deca2481c88003002c00a80012b0e05f2004c003002e002c00a88492b0e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42025 : (runProg 6 (evenMask 217) (s42025,get4 s42025 0) p42025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h30 h36 h64 h78 h87 h90 h92 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u43 (R u36 (R u12 Z2251 12) 36) 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42025 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z932,Z4549,Z932,Z932⟩,⟨(R u36 Z1743 36),Z5410,(R u36 Z1743 36),(R u36 Z1743 36)⟩,⟨Z2646,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R Z188 u76 76),Z3735,(R Z7778 u30 30),(R Z188 u76 76)⟩,⟨Z1124,(R (R Z4785 u23 23) u87 87),Z1124,Z1124⟩,⟨(R u36 Z2050 36),(R (R Z5532 u23 23) u87 87),(R u36 Z2050 36),(R u36 Z2050 36)⟩,⟨Z2818,(R Z6849 u30 30),Z2818,Z2818⟩⟩,⟨⟨Z366,Z3990,Z366,Z366⟩,⟨Z1299,Z4901,Z1299,Z1299⟩,⟨(R u107 Z2234 107),Z5688,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2985 90),Z7024,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z618,Z4352,Z618,Z618⟩,⟨Z1547,Z5298,Z1547,Z1547⟩,⟨Z2479,Z5778,Z2479,Z2479⟩,⟨(R Z3205 u128 128),(R Z7315 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1002,Z4588,Z1002,Z1002⟩,⟨(R u36 Z1841 36),(R (R Z5429 u23 23) u87 87),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u49 Z2687 49),(R Z6574 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3771,Z7818,(R u65 Z237 65)⟩,⟨Z1145,Z4809,Z1145,Z1145⟩,⟨(R u36 Z2066 36),(R (R Z5550 u23 23) u87 87),(R u36 Z2066 36),(R u36 Z2066 36)⟩,⟨Z2847,(R Z6885 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z388,Z4044,Z388,Z388⟩,⟨(R u90 Z1350 90),(R Z5214 u102 102),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u45 Z2308 45),Z5710,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3028 107),(R Z7109 u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z4401 u23 23) u87 87),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1582,(R (R Z5328 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u113 Z2512 113),(R Z5831 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3261 u128 128),(R (R Z7362 u16 16) u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,Z7607,(R u65 Z68 65)⟩,⟨(R u92 Z1030 92),Z4680,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z1939 u102 102),Z5461,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2742,(R Z6732 u16 16),Z2742,Z2742⟩⟩,⟨⟨(R Z296 u102 102),Z3831,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1225 u23 23),(R Z4841 u102 102),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5574 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2878,Z6933,Z2878,Z2878⟩⟩,⟨⟨Z404,Z4246,Z404,Z404⟩,⟨(R u92 Z1395 92),Z5247,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2326 109),Z5737,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z7185 u16 16),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z773,Z4470,Z773,Z773⟩,⟨(R Z1619 u87 87),Z5358,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2531 49),Z5856,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3378,(R Z7388 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R (R Z7666 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R Z1091 u87 87),Z4724,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2006,Z5502,Z2006,Z2006⟩,⟨Z2778,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z341,Z3875,Z341,Z341⟩,⟨(R Z1251 u87 87),Z4866,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2206,Z5657,Z2206,Z2206⟩,⟨Z2947,Z6978,Z2947,Z2947⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4299,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R Z1490 u30 30),Z5267,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2361 109),(R Z5761 u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3141 109),(R (R Z7277 u64 64) u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4514,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1657 92),Z5377,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u49 Z2588 49),Z5982,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3451,(R (R Z7422 u64 64) u128 128),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R (R Z7478 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z984 u87 87),(R Z4560 u102 102),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1779 u100 100) u102 102),Z5415,(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,⟨Z2659,Z6304,Z2659,Z2659⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3741,(R Z7784 u30 30),(R (R Z192 u76 76) u100 100)⟩,⟨Z1131,Z4793,Z1131,Z1131⟩,⟨(R u36 Z2054 36),(R (R Z5537 u23 23) u87 87),(R u36 Z2054 36),(R u36 Z2054 36)⟩,⟨Z2830,Z6856,Z2830,Z2830⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z3995 u23 23) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 (R u90 Z1336 90) 92),Z5196,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u107 Z2240 107),Z5694,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2989,Z7031,Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z4376 u23 23) u87 87),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1554,Z5302,Z1554,Z1554⟩,⟨(R Z2485 u128 128),Z5784,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3209,(R (R Z7323 u16 16) u30 30),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R Z7569 u30 30),(R u1 Z39 1)⟩,⟨(R u92 Z1017 92),(R Z4632 u102 102),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u36 Z1853 36),Z5447,(R u36 Z1853 36),(R u36 Z1853 36)⟩,⟨(R u113 Z2708 113),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3794,(R (R Z7826 u64 64) u128 128),(R u14 Z255 14)⟩,⟨Z1212,(R (R Z4814 u23 23) u87 87),Z1212,Z1212⟩,⟨Z2083,(R (R (R Z5562 u23 23) u87 87) u102 102),Z2083,Z2083⟩,⟨Z2856,Z6895,Z2856,Z2856⟩⟩,⟨⟨Z392,Z4206,Z392,Z392⟩,⟨(R u90 Z1358 90),Z5220,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2312 45),Z5714,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3037 107),(R Z7139 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z4405 u23 23) u87 87),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1591,(R (R Z5333 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u113 Z2517 113),(R Z5836 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3318,(R (R Z7366 u16 16) u30 30),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z87,Z3632,(R (R Z7617 u64 64) u128 128),Z87⟩,⟨Z1034,Z4692,Z1034,Z1034⟩,⟨Z1953,(R Z5484 u102 102),Z1953,Z1953⟩,⟨Z2750,Z6750,Z2750,Z2750⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1239,Z4848,Z1239,Z1239⟩,⟨Z2155,(R (R Z5578 u23 23) u87 87),Z2155,Z2155⟩,⟨(R Z2887 u128 128),Z6938,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z455,(R (R Z4260 u23 23) u87 87),Z455,Z455⟩,⟨(R u92 (R u90 Z1443 90) 92),Z5252,(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u45 Z2330 45),Z5741,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3099 u128 128),(R Z7206 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z811,Z4475,Z811,Z811⟩,⟨(R Z1623 u87 87),Z5363,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2551 113),Z5860,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3392,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3686,(R (R Z7681 u64 64) u128 128),Z141⟩,⟨Z1096,Z4769,Z1096,Z1096⟩,⟨Z2018,Z5507,Z2018,Z2018⟩,⟨(R Z2784 u102 102),Z6788,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R Z349 u87 87),Z3879,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1266,(R Z4879 u102 102),Z1266,Z1266⟩,⟨(R u43 Z2221 43),Z5661,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2958,(R Z7002 u30 30),Z2958,Z2958⟩⟩,⟨⟨(R u43 Z532 43),Z4312,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1500,Z5273,Z1500,Z1500⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5765 u102 102),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3150 109),(R Z7294 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4524 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1665,Z5381,Z1665,Z1665⟩,⟨(R u113 Z2604 113),Z6010,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3456,Z7428,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,Z7506,(R u65 Z24 65)⟩,⟨Z989,Z4570,Z989,Z989⟩,⟨(R u43 (R u36 Z1789 36) 43),(R (R Z5420 u23 23) u87 87),(R u43 (R u36 Z1789 36) 43),(R u43 (R u36 Z1789 36) 43)⟩,⟨Z2672,Z6332,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z201 1),Z3760,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u1 Z201 1)⟩,⟨Z1135,Z4797,Z1135,Z1135⟩,⟨Z2058,(R (R Z5541 u23 23) u87 87),Z2058,Z2058⟩,⟨(R Z2837 u87 87),Z6864,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z380,Z4010,Z380,Z380⟩,⟨(R u90 Z1340 90),Z5203,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u107 Z2274 107),Z5699,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2993,(R Z7056 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4381 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u90 Z1563 90),Z5307,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u49 Z2495 49),Z5788,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3234 u64 64),(R Z7337 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,Z7584,(R u1 Z43 1)⟩,⟨Z1022,(R Z4648 u102 102),Z1022,Z1022⟩,⟨(R (R u36 Z1861 36) u44 44),Z5451,(R (R u36 Z1861 36) u44 44),(R (R u36 Z1861 36) u44 44)⟩,⟨(R u113 Z2718 113),(R (R Z6649 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3813,(R (R Z7836 u64 64) u128 128),(R u14 Z262 14)⟩,⟨Z1217,(R (R Z4820 u23 23) u87 87),Z1217,Z1217⟩,⟨(R (R Z2096 u100 100) u102 102),(R (R Z5566 u23 23) u87 87),(R (R Z2096 u100 100) u102 102),(R (R Z2096 u100 100) u102 102)⟩,⟨(R Z2864 u64 64),(R (R Z6916 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z396,Z4214,Z396,Z396⟩,⟨Z1374,(R (R Z5225 u23 23) u87 87),Z1374,Z1374⟩,⟨(R u109 Z2316 109),(R Z5727 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3045 107),(R (R Z7157 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4411 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1602,(R (R Z5337 u23 23) u87 87),Z1602,Z1602⟩,⟨(R u49 Z2523 49),Z5841,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3324,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,(R Z7652 u30 30),(R u1 Z92 1)⟩,⟨(R Z1063 u23 23),Z4701,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1962,Z5489,Z1962,Z1962⟩,⟨Z2757,(R (R Z6763 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z318,Z3861,Z318,Z318⟩,⟨Z1243,Z4855,Z1243,Z1243⟩,⟨(R Z2178 u44 44),(R (R Z5582 u23 23) u87 87),(R Z2178 u44 44),(R Z2178 u44 44)⟩,⟨(R Z2891 u128 128),Z6959,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4272,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u92 (R u90 Z1450 90) 92),Z5257,(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u45 Z2334 45),Z5745,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3113 45),(R (R Z7237 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4494,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5368,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2555 113),Z5867,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3397,Z7405,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3710,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u12 Z152 12)⟩,⟨Z1102,Z4774,Z1102,Z1102⟩,⟨Z2038,(R (R (R Z5524 u23 23) u87 87) u102 102),Z2038,Z2038⟩,⟨Z2792,Z6801,Z2792,Z2792⟩⟩,⟨⟨Z353,Z3883,Z353,Z353⟩,⟨(R Z1279 u26 26),Z4885,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R u43 Z2225 43) u44 44),Z5666,(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,⟨(R Z2971 u26 26),(R Z7007 u30 30),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u107 Z557 107),Z4328,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1507,(R Z5286 u102 102),Z1507,Z1507⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5770,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3179 u64 64),(R Z7301 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z906,Z4534,Z906,Z906⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5395 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),Z6077,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3463,(R Z7435 u30 30),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,Z7517,(R u65 Z28 65)⟩,⟨Z995,Z4578,Z995,Z995⟩,⟨(R u107 Z1827 107),(R (R Z5425 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2678 u100 100),(R Z6458 u30 30),(R Z2678 u100 100),(R Z2678 u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1141,Z4802,Z1141,Z1141⟩,⟨(R u36 Z2062 36),(R (R Z5546 u23 23) u87 87),(R u36 Z2062 36),(R u36 Z2062 36)⟩,⟨Z2841,(R (R Z6873 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z384,Z4028,Z384,Z384⟩,⟨(R u92 (R u90 Z1346 90) 92),Z5207,(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u45 Z2300 45),Z5705,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3009 43),(R Z7065 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4396 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1575,Z5311,Z1575,Z1575⟩,⟨(R u113 Z2508 113),(R Z5825 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3250,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R Z7600 u30 30),(R u65 Z64 65)⟩,⟨(R u92 Z1026 92),Z4675,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u45 Z1898 45),Z5457,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2726 113),Z6719,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z276,Z3825,(R (R Z7850 u64 64) u128 128),Z276⟩,⟨Z1221,(R (R Z4824 u23 23) u87 87),Z1221,Z1221⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5570 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2870,(R (R Z6923 u16 16) u30 30),Z2870,Z2870⟩⟩,⟨⟨Z400,Z4226,Z400,Z400⟩,⟨(R u92 Z1388 92),(R (R Z5231 u23 23) u87 87),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2322 109),(R Z5731 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7176 u16 16),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z755,(R (R Z4417 u23 23) u87 87),Z755,Z755⟩,⟨Z1610,Z5353,Z1610,Z1610⟩,⟨(R u49 Z2527 49),Z5849,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3337,(R Z7383 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3674,(R Z7656 u30 30),(R u65 Z117 65)⟩,⟨Z1076,Z4708,Z1076,Z1076⟩,⟨Z1967,Z5498,Z1967,Z1967⟩,⟨Z2769,(R Z6771 u16 16),Z2769,Z2769⟩⟩,⟨⟨Z330,Z3866,Z330,Z330⟩,⟨Z1247,(R Z4860 u102 102),Z1247,Z1247⟩,⟨Z2202,(R (R Z5586 u23 23) u87 87),Z2202,Z2202⟩,⟨(R u113 Z2928 113),Z6967,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 Z505 90),Z4294,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u92 (R Z1464 u76 76) 92),Z5263,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5749,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u45 Z3121 45),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z828 u76 76),Z4503,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u92 Z1652 92),Z5372,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨Z2574,Z5871,Z2574,Z2574⟩,⟨Z3434,Z7412,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3716,(R Z7774 u30 30),(R u36 Z160 36)⟩,⟨Z1111,Z4780,Z1111,Z1111⟩,⟨Z2046,(R (R Z5528 u23 23) u87 87),Z2046,Z2046⟩,⟨(R Z2809 u23 23),Z6824,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z359,Z3910,Z359,Z359⟩,⟨(R u90 Z1284 90),Z4896,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2229 107),(R Z5682 u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2979 90),(R (R Z7015 u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z4340 u102 102),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1516,(R Z5291 u102 102),Z1516,Z1516⟩,⟨(R (R Z2457 u16 16) u44 44),Z5774,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3183 u30 30),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z921,Z4539,Z921,Z921⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5406,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2633,(R (R Z6257 u16 16) u30 30),Z2633,Z2633⟩,⟨Z3488,(R Z7455 u30 30),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,Z7464,(R u1 Z8 1)⟩,⟨Z936,Z4551,Z936,Z936⟩,⟨Z1756,Z5411,Z1756,Z1756⟩,⟨(R u36 Z2647 36),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u36 Z2647 36),(R u36 Z2647 36)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3737,(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R Z189 u76 76) u100 100)⟩,⟨Z1125,Z4787,Z1125,Z1125⟩,⟨Z2051,(R (R (R Z5534 u23 23) u87 87) u102 102),Z2051,Z2051⟩,⟨Z2819,(R Z6850 u30 30),Z2819,Z2819⟩⟩,⟨⟨Z369,Z3992,Z369,Z369⟩,⟨Z1306,Z4902,Z1306,Z1306⟩,⟨(R u107 Z2236 107),Z5690,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2986,(R (R Z7026 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4373 u23 23) u87 87),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1549,Z5299,Z1549,Z1549⟩,⟨(R Z2482 u128 128),Z5779,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3206 u128 128),(R Z7316 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3560,Z7552,(R u65 Z34 65)⟩,⟨Z1005,(R Z4624 u102 102),Z1005,Z1005⟩,⟨(R u36 Z1847 36),(R (R Z5430 u23 23) u87 87),(R u36 Z1847 36),(R u36 Z1847 36)⟩,⟨(R u49 Z2688 49),(R Z6577 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,Z7819,(R u65 Z239 65)⟩,⟨Z1146,Z4810,Z1146,Z1146⟩,⟨(R u36 Z2067 36),(R (R (R Z5559 u23 23) u87 87) u102 102),(R u36 Z2067 36),(R u36 Z2067 36)⟩,⟨Z2850,Z6889,Z2850,Z2850⟩⟩,⟨⟨Z389,Z4048,Z389,Z389⟩,⟨(R u90 Z1351 90),Z5217,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u45 Z2309 45),Z5711,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3031 107),Z7112,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z4402 u23 23) u87 87),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1584,(R (R Z5329 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u113 Z2513 113),(R Z5833 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3262 u128 128),(R (R Z7363 u16 16) u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,Z7608,(R u65 Z69 65)⟩,⟨Z1031,Z4684,Z1031,Z1031⟩,⟨Z1947,Z5463,Z1947,Z1947⟩,⟨Z2745,Z6736,Z2745,Z2745⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3842,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1226 u23 23),Z4844,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5575 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2879,Z6934,Z2879,Z2879⟩⟩,⟨⟨Z405,Z4248,Z405,Z405⟩,⟨Z1412,Z5248,Z1412,Z1412⟩,⟨(R u109 Z2327 109),Z5738,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u92 Z3087 92),(R Z7186 u16 16),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z774,Z4472,Z774,Z774⟩,⟨(R Z1620 u87 87),Z5360,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2532 49),Z5857,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3382,(R Z7389 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R (R Z7672 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1093,Z4728,Z1093,Z1093⟩,⟨Z2012,Z5503,Z2012,Z2012⟩,⟨(R Z2781 u102 102),Z6779,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z344,Z3876,Z344,Z344⟩,⟨(R Z1252 u87 87),Z4867,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2216 43),Z5658,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2949,(R (R Z6981 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4300,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R Z1491 u30 30),(R Z5269 u102 102),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z5762 u102 102),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u109 Z3143 109),(R (R Z7286 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4516,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1659,Z5378,Z1659,Z1659⟩,⟨(R u49 Z2591 49),Z5984,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3452,Z7423,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R (R Z7482 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z985 u87 87),Z4562,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1780 u100 100) u102 102),Z5416,(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,⟨Z2661,(R Z6314 u30 30),Z2661,Z2661⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3756,(R (R (R Z7786 u30 30) u64 64) u128 128),(R (R Z193 u76 76) u100 100)⟩,⟨Z1132,Z4794,Z1132,Z1132⟩,⟨(R u36 Z2055 36),(R (R Z5538 u23 23) u87 87),(R u36 Z2055 36),(R u36 Z2055 36)⟩,⟨Z2834,Z6858,Z2834,Z2834⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z3996 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 (R u90 Z1337 90) 92),Z5197,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u107 Z2241 107),Z5695,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2990 90),(R (R Z7033 u64 64) u128 128),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4378 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u90 Z1556 90),Z5303,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R Z2486 u128 128),Z5785,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3210 u128 128),(R Z7328 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,Z7574,(R u1 Z40 1)⟩,⟨Z1018,(R Z4636 u102 102),Z1018,Z1018⟩,⟨(R u36 Z1856 36),Z5448,(R u36 Z1856 36),(R u36 Z1856 36)⟩,⟨(R u113 Z2712 113),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3800,Z7827,(R u14 Z256 14)⟩,⟨Z1213,(R (R Z4815 u23 23) u87 87),Z1213,Z1213⟩,⟨Z2084,(R (R (R Z5563 u23 23) u87 87) u102 102),Z2084,Z2084⟩,⟨(R Z2861 u64 64),(R (R Z6900 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z393,Z4208,Z393,Z393⟩,⟨Z1360,Z5221,Z1360,Z1360⟩,⟨(R u109 Z2313 109),Z5715,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3041 107),(R Z7140 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z724,(R (R Z4407 u23 23) u87 87),Z724,Z724⟩,⟨(R Z1598 u23 23),(R (R Z5334 u23 23) u87 87),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u113 Z2518 113),(R Z5837 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,(R (R Z7368 u16 16) u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3652,(R (R Z7626 u64 64) u128 128),Z88⟩,⟨(R u92 Z1035 92),Z4694,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1955,(R Z5485 u102 102),Z1955,Z1955⟩,⟨Z2751,Z6752,Z2751,Z2751⟩⟩,⟨⟨Z304,Z3858,Z304,Z304⟩,⟨Z1240,Z4849,Z1240,Z1240⟩,⟨Z2175,(R (R Z5579 u23 23) u87 87),Z2175,Z2175⟩,⟨(R Z2888 u128 128),Z6942,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z459,Z4266,Z459,Z459⟩,⟨(R u92 Z1444 92),Z5253,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2331 45),Z5742,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,(R Z7218 u30 30),Z3105,Z3105⟩⟩,⟨⟨Z812,Z4476,Z812,Z812⟩,⟨Z1625,(R Z5365 u102 102),Z1625,Z1625⟩,⟨(R u113 Z2552 113),Z5862,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3393,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3688,(R (R Z7684 u64 64) u128 128),(R u12 Z146 12)⟩,⟨Z1098,(R (R Z4770 u23 23) u87 87),Z1098,Z1098⟩,⟨Z2020,Z5508,Z2020,Z2020⟩,⟨(R Z2785 u102 102),(R (R Z6792 u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R Z350 u87 87),Z3880,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1267,(R Z4880 u102 102),Z1267,Z1267⟩,⟨(R u43 Z2222 43),Z5662,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2960,(R Z7003 u30 30),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4314 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1501,Z5274,Z1501,Z1501⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5766 u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3151 109),(R Z7295 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4529,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1668 92),(R Z5392 u102 102),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2605 113),Z6012,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3458,Z7429,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,Z7507,(R u65 Z25 65)⟩,⟨Z990,Z4572,Z990,Z990⟩,⟨(R u43 (R u36 Z1792 36) 43),(R (R Z5421 u23 23) u87 87),(R u43 (R u36 Z1792 36) 43),(R u43 (R u36 Z1792 36) 43)⟩,⟨(R Z2675 u100 100),Z6356,(R Z2675 u100 100),(R Z2675 u100 100)⟩⟩,⟨⟨(R u1 Z206 1),Z3761,(R Z7791 u30 30),(R u1 Z206 1)⟩,⟨Z1136,Z4798,Z1136,Z1136⟩,⟨Z2059,(R (R (R Z5543 u23 23) u87 87) u102 102),Z2059,Z2059⟩,⟨(R Z2838 u87 87),(R (R Z6868 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z381,Z4011,Z381,Z381⟩,⟨(R u90 Z1342 90),Z5204,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5700,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z2999,(R (R Z7059 u16 16) u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4382 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1569 u78 78),Z5308,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u49 Z2505 49),(R Z5818 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3235 u64 64),(R Z7338 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R Z7597 u30 30),(R u1 Z45 1)⟩,⟨(R u92 Z1023 92),Z4652,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R (R u36 Z1862 36) u44 44),Z5452,(R (R u36 Z1862 36) u44 44),(R (R u36 Z1862 36) u44 44)⟩,⟨(R u113 Z2719 113),(R (R Z6705 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z263,Z3816,(R (R Z7839 u64 64) u128 128),Z263⟩,⟨Z1218,(R (R Z4821 u23 23) u87 87),Z1218,Z1218⟩,⟨(R (R Z2097 u100 100) u102 102),(R (R Z5567 u23 23) u87 87),(R (R Z2097 u100 100) u102 102),(R (R Z2097 u100 100) u102 102)⟩,⟨(R Z2865 u64 64),(R Z6917 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z397,Z4215,Z397,Z397⟩,⟨(R Z1383 u28 28),(R (R (R Z5227 u23 23) u87 87) u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2317 109),(R Z5728 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3047,(R (R Z7171 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4412 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1604,(R (R Z5338 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u49 Z2524 49),Z5842,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R Z7377 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3660,(R Z7653 u30 30),(R u1 Z100 1)⟩,⟨(R Z1064 u23 23),Z4703,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1964,Z5494,Z1964,Z1964⟩,⟨Z2760,(R Z6764 u16 16),Z2760,Z2760⟩⟩,⟨⟨(R Z321 u23 23),Z3862,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1244,Z4856,Z1244,Z1244⟩,⟨(R Z2179 u44 44),(R (R Z5583 u23 23) u87 87),(R Z2179 u44 44),(R Z2179 u44 44)⟩,⟨(R Z2892 u128 128),Z6960,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4284 u102 102),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u92 (R u90 Z1452 90) 92),Z5258,(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u45 Z2335 45),Z5746,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3115 45),(R Z7257 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4496,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5369,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2556 113),Z5868,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3399,Z7406,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z3712,(R Z7769 u30 30),(R u36 (R u12 Z156 12) 36)⟩,⟨Z1105,(R Z4776 u102 102),Z1105,Z1105⟩,⟨Z2041,(R (R Z5525 u23 23) u87 87),Z2041,Z2041⟩,⟨Z2795,(R (R Z6805 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z354,Z3884,Z354,Z354⟩,⟨Z1280,Z4892,Z1280,Z1280⟩,⟨(R u107 Z2226 107),Z5669,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2973,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R Z559 u76 76),(R Z4337 u102 102),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1513,(R Z5287 u102 102),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5771,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7302 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z907 u26 26),Z4536,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5403,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2616 113),Z6085,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3464,Z7440,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3553,(R Z7531 u30 30),(R u65 Z29 65)⟩,⟨Z996,Z4580,Z996,Z996⟩,⟨(R u107 Z1828 107),(R (R Z5426 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2679 u100 100),Z6476,(R Z2679 u100 100),(R Z2679 u100 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1142,(R Z4805 u102 102),Z1142,Z1142⟩,⟨Z2063,(R (R Z5547 u23 23) u87 87),Z2063,Z2063⟩,⟨Z2843,(R (R Z6877 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z385,Z4030,Z385,Z385⟩,⟨(R u92 (R u90 Z1347 90) 92),(R (R Z5208 u23 23) u87 87),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u45 Z2301 45),Z5706,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3011 43),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4397 u23 23) u87 87),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1576,Z5312,Z1576,Z1576⟩,⟨(R u113 Z2509 113),(R Z5828 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3252,(R (R Z7344 u16 16) u30 30),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R Z7601 u30 30),(R u65 Z65 65)⟩,⟨Z1027,Z4676,Z1027,Z1027⟩,⟨(R u45 Z1899 45),Z5458,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2734,(R Z6722 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z285,Z3827,Z285,Z285⟩,⟨(R Z1222 u23 23),(R (R Z4825 u23 23) u87 87),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5571 u23 23) u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2872,(R Z6926 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z401,Z4232,Z401,Z401⟩,⟨(R u92 Z1391 92),(R (R Z5232 u23 23) u87 87),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2323 109),Z5732,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R Z7179 u16 16) u30 30),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z756,(R (R Z4418 u23 23) u87 87),Z756,Z756⟩,⟨Z1611,(R Z5355 u102 102),Z1611,Z1611⟩,⟨(R u49 Z2528 49),Z5851,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3339,(R Z7384 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,(R Z7657 u30 30),(R u65 Z118 65)⟩,⟨Z1077,Z4712,Z1077,Z1077⟩,⟨Z1968,Z5499,Z1968,Z1968⟩,⟨Z2771,(R Z6773 u16 16),Z2771,Z2771⟩⟩,⟨⟨Z331,Z3868,Z331,Z331⟩,⟨(R Z1248 u87 87),Z4863,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2203,Z5653,Z2203,Z2203⟩,⟨(R u113 Z2934 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4295,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1466,Z5264,Z1466,Z1466⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5750,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u109 Z3134 109),(R (R Z7271 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4504,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1653,(R Z5374 u102 102),Z1653,Z1653⟩,⟨(R u49 Z2576 49),Z5953,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3436,(R Z7414 u30 30),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3719,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1114,Z4781,Z1114,Z1114⟩,⟨Z2047,(R (R Z5529 u23 23) u87 87),Z2047,Z2047⟩,⟨(R Z2810 u23 23),(R (R Z6828 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z360,(R (R Z3918 u23 23) u87 87),Z360,Z360⟩,⟨(R u90 Z1286 90),Z4897,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2230 107),(R Z5684 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2982 90),Z7016,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4346,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨Z1517,Z5292,Z1517,Z1517⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5775,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7308 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u90 Z924 90),Z4540,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5407,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2639,(R Z6261 u16 16),Z2639,Z2639⟩,⟨Z3489,(R Z7456 u30 30),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3501,Z7469,(R u1 Z18 1)⟩,⟨(R Z959 u23 23),Z4552,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1777,Z5413,Z1777,Z1777⟩,⟨(R u36 Z2648 36),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u36 Z2648 36),(R u36 Z2648 36)⟩⟩,⟨⟨(R Z190 u100 100),Z3738,(R Z7782 u30 30),(R Z190 u100 100)⟩,⟨Z1127,Z4788,Z1127,Z1127⟩,⟨Z2052,(R (R Z5535 u23 23) u87 87),Z2052,Z2052⟩,⟨Z2821,(R Z6851 u30 30),Z2821,Z2821⟩⟩,⟨⟨Z372,(R (R Z3993 u23 23) u87 87),Z372,Z372⟩,⟨(R u92 (R u90 Z1334 90) 92),Z4903,(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u107 Z2238 107),Z5692,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2987 90),Z7027,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z4374 u23 23) u87 87),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u90 Z1550 90),Z5300,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨Z2483,Z5782,Z2483,Z2483⟩,⟨(R Z3207 u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3561,(R (R Z7560 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1008,(R Z4626 u102 102),Z1008,Z1008⟩,⟨(R u36 Z1849 36),Z5443,(R u36 Z1849 36),(R u36 Z1849 36)⟩,⟨(R u49 Z2693 49),(R Z6582 u30 30),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z247,Z3774,(R (R Z7822 u64 64) u128 128),Z247⟩,⟨Z1147,Z4811,Z1147,Z1147⟩,⟨(R u36 Z2068 36),(R (R (R Z5560 u23 23) u87 87) u102 102),(R u36 Z2068 36),(R u36 Z2068 36)⟩,⟨Z2852,(R Z6892 u30 30),Z2852,Z2852⟩⟩,⟨⟨Z390,Z4190,Z390,Z390⟩,⟨(R u90 Z1352 90),Z5218,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u45 Z2310 45),Z5712,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3033 107),(R Z7137 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z4403 u23 23) u87 87),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1585,(R (R Z5330 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u113 Z2515 113),(R Z5834 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3263,(R (R Z7364 u16 16) u30 30),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R (R Z7611 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u92 Z1032 92),Z4686,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1949,(R Z5481 u102 102),Z1949,Z1949⟩,⟨Z2748,(R Z6739 u30 30),Z2748,Z2748⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3845,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1227,Z4846,Z1227,Z1227⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5576 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2882,Z6935,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z414 1),Z4252,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1440 90) 92),(R Z5250 u102 102),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u109 Z2328 109),Z5739,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u92 Z3093 92),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z775,Z4473,Z775,Z775⟩,⟨Z1621,Z5361,Z1621,Z1621⟩,⟨(R u113 Z2549 113),Z5858,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3388,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,Z7673,(R u65 Z130 65)⟩,⟨(R Z1094 u87 87),Z4732,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2015,Z5505,Z2015,Z2015⟩,⟨Z2782,Z6781,Z2782,Z2782⟩⟩,⟨⟨(R Z347 u87 87),Z3877,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1253,(R Z4876 u102 102),Z1253,Z1253⟩,⟨(R u43 Z2217 43),Z5659,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2952,(R Z6983 u30 30),Z2952,Z2952⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4302,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1492,Z5270,Z1492,Z1492⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5763 u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3145 109),(R (R Z7291 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4521 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1662 92),Z5379,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2602 113),(R Z5994 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3454,(R Z7425 u30 30),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R Z7492 u30 30),(R u65 Z22 65)⟩,⟨Z986,Z4566,Z986,Z986⟩,⟨(R Z1781 u100 100),Z5417,(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨Z2665,Z6320,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R Z7787 u30 30),(R u1 Z195 1)⟩,⟨Z1133,Z4795,Z1133,Z1133⟩,⟨(R u36 Z2056 36),(R (R Z5539 u23 23) u87 87),(R u36 Z2056 36),(R u36 Z2056 36)⟩,⟨(R Z2835 u87 87),(R (R Z6862 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z378 u16 16),Z4004,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1338 90),Z5198,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u107 Z2269 107),Z5696,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2991 90),(R (R Z7036 u64 64) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4379 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 Z1558 90),Z5305,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u49 Z2490 49),Z5786,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3211,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R (R Z7577 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1019,(R Z4640 u102 102),Z1019,Z1019⟩,⟨(R (R u36 Z1858 36) u44 44),Z5449,(R (R u36 Z1858 36) u44 44),(R (R u36 Z1858 36) u44 44)⟩,⟨(R u113 Z2713 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3810,(R (R Z7829 u64 64) u128 128),(R u14 Z258 14)⟩,⟨Z1215,(R (R Z4816 u23 23) u87 87),Z1215,Z1215⟩,⟨Z2085,(R (R (R Z5564 u23 23) u87 87) u102 102),Z2085,Z2085⟩,⟨(R Z2862 u64 64),(R Z6908 u30 30),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z394,Z4212,Z394,Z394⟩,⟨Z1371,(R (R Z5223 u23 23) u87 87),Z1371,Z1371⟩,⟨(R u109 Z2314 109),Z5716,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3042 107),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4408 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1599,(R (R Z5335 u23 23) u87 87),Z1599,Z1599⟩,⟨(R u113 Z2519 113),Z5839,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3322,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3653,(R (R Z7632 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1038,Z4696,Z1038,Z1038⟩,⟨Z1956,(R Z5487 u102 102),Z1956,Z1956⟩,⟨Z2754,Z6753,Z2754,Z2754⟩⟩,⟨⟨Z309,Z3859,Z309,Z309⟩,⟨Z1241,(R Z4851 u102 102),Z1241,Z1241⟩,⟨(R Z2176 u44 44),(R (R Z5580 u23 23) u87 87),(R Z2176 u44 44),(R Z2176 u44 44)⟩,⟨Z2889,(R (R Z6945 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4268,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u92 Z1446 92),Z5255,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2332 45),Z5743,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3108 45),(R (R Z7226 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z813,(R Z4484 u102 102),Z813,Z813⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5366,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2553 113),Z5865,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3394,Z7399,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3707,(R (R Z7687 u64 64) u128 128),(R u12 Z149 12)⟩,⟨Z1099,Z4772,Z1099,Z1099⟩,⟨Z2021,(R (R Z5521 u23 23) u87 87),Z2021,Z2021⟩,⟨(R Z2786 u102 102),Z6794,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R Z351 u87 87),Z3881,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1275 u26 26),(R Z4881 u102 102),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2223 43),(R Z5664 u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2968 u26 26),(R Z7004 u30 30),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4316 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1503,Z5275,Z1503,Z1503⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5767 u102 102),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3158,(R (R Z7298 u16 16) u30 30),Z3158,Z3158⟩⟩,⟨⟨Z883,Z4531,Z883,Z883⟩,⟨(R Z1675 u128 128),(R Z5393 u102 102),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2612 113),(R Z6066 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3460,Z7430,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R (R Z7511 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z992,Z4574,Z992,Z992⟩,⟨(R u43 (R u36 Z1793 36) 43),(R (R (R Z5423 u23 23) u87 87) u102 102),(R u43 (R u36 Z1793 36) 43),(R u43 (R u36 Z1793 36) 43)⟩,⟨Z2676,Z6384,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R Z7792 u30 30),(R u65 Z221 65)⟩,⟨Z1137,(R (R Z4799 u23 23) u87 87),Z1137,Z1137⟩,⟨(R u36 Z2060 36),(R (R Z5544 u23 23) u87 87),(R u36 Z2060 36),(R u36 Z2060 36)⟩,⟨(R Z2839 u87 87),Z6869,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z382,Z4012,Z382,Z382⟩,⟨(R u92 (R u90 Z1344 90) 92),Z5205,(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u45 Z2297 45),Z5701,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u43 Z3005 43),(R Z7062 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4384 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1572,Z5309,Z1572,Z1572⟩,⟨(R u113 Z2506 113),(R Z5819 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3236 u64 64),(R Z7339 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3606,(R Z7598 u30 30),(R u65 Z62 65)⟩,⟨(R u92 Z1024 92),Z4656,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R (R u36 Z1863 36) u44 44),Z5453,(R (R u36 Z1863 36) u44 44),(R (R u36 Z1863 36) u44 44)⟩,⟨(R u113 Z2720 113),Z6713,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3817,(R (R Z7841 u64 64) u128 128),(R u14 Z267 14)⟩,⟨Z1219,(R (R Z4822 u23 23) u87 87),Z1219,Z1219⟩,⟨(R Z2099 u102 102),(R (R Z5568 u23 23) u87 87),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2867,(R Z6919 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z398,(R Z4222 u102 102),Z398,Z398⟩,⟨(R Z1384 u28 28),(R (R Z5229 u23 23) u87 87),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2319 109),(R Z5729 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3052,(R Z7173 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z752,(R (R Z4414 u23 23) u87 87),Z752,Z752⟩,⟨Z1605,(R (R Z5339 u23 23) u87 87),Z1605,Z1605⟩,⟨(R u49 Z2525 49),Z5843,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3327,(R Z7379 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,(R Z7654 u30 30),(R u65 Z115 65)⟩,⟨(R Z1065 u23 23),Z4704,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1965,Z5495,Z1965,Z1965⟩,⟨Z2762,(R Z6767 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R Z323 u23 23),Z3863,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1245,Z4857,Z1245,Z1245⟩,⟨Z2195,(R (R Z5584 u23 23) u87 87),Z2195,Z2195⟩,⟨(R u49 Z2902 49),(R Z6962 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u14 Z477 14),Z4292,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u92 (R u90 Z1454 90) 92),(R Z5260 u102 102),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5747,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u45 Z3117 45),(R Z7260 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4500,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5370,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2557 113),Z5869,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3432,(R (R Z7410 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3713,(R Z7771 u30 30),(R u12 Z158 12)⟩,⟨Z1107,Z4777,Z1107,Z1107⟩,⟨Z2043,(R (R Z5526 u23 23) u87 87),Z2043,Z2043⟩,⟨Z2801,(R Z6809 u30 30),Z2801,Z2801⟩⟩,⟨⟨Z356,Z3885,Z356,Z356⟩,⟨(R u90 Z1281 90),Z4894,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2227 107),Z5670,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u90 Z2976 90),Z7009,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4338 u102 102),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1514,(R Z5289 u102 102),Z1514,Z1514⟩,⟨Z2435,Z5772,Z2435,Z2435⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7303 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z908 u26 26),Z4537,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5404,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z6097 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3465,(R (R Z7443 u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3555,(R Z7534 u30 30),(R u65 Z30 65)⟩,⟨Z999,Z4582,Z999,Z999⟩,⟨(R Z1833 u100 100),(R (R Z5427 u23 23) u87 87),(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R Z2680 u100 100),Z6504,(R Z2680 u100 100),(R Z2680 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,Z7798,(R u65 Z232 65)⟩,⟨Z1143,Z4807,Z1143,Z1143⟩,⟨Z2064,(R (R Z5548 u23 23) u87 87),Z2064,Z2064⟩,⟨Z2844,(R (R Z6880 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z386,Z4036,Z386,Z386⟩,⟨(R u92 (R u90 Z1348 90) 92),Z5210,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u45 Z2306 45),Z5707,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3016 43),(R Z7073 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u14 Z689 14),(R (R Z4399 u23 23) u87 87),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1578,(R (R Z5313 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u113 Z2510 113),(R Z5829 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3258 u128 128),(R Z7349 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R Z7603 u30 30),(R u65 Z66 65)⟩,⟨Z1028,Z4677,Z1028,Z1028⟩,⟨(R u109 Z1930 109),Z5459,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2736,Z6726,Z2736,Z2736⟩⟩,⟨⟨(R Z294 u78 78),Z3829,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1223 u23 23),Z4838,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5572 u23 23) u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2873,(R Z6928 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z402,Z4234,Z402,Z402⟩,⟨(R u92 Z1392 92),(R (R Z5233 u23 23) u87 87),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2324 109),Z5734,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3076 u28 28) u44 44),(R Z7181 u16 16),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨Z758,(R (R Z4419 u23 23) u87 87),Z758,Z758⟩,⟨Z1614,Z5356,Z1614,Z1614⟩,⟨(R u49 Z2529 49),Z5854,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3372,(R Z7386 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3677,(R Z7658 u30 30),(R u65 Z125 65)⟩,⟨(R Z1089 u87 87),Z4716,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1969,Z5500,Z1969,Z1969⟩,⟨Z2773,(R Z6774 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z333,Z3873,Z333,Z333⟩,⟨(R Z1249 u87 87),Z4864,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2204,(R Z5655 u102 102),Z2204,Z2204⟩,⟨Z2942,(R Z6973 u30 30),Z2942,Z2942⟩⟩,⟨⟨Z512,Z4296,Z512,Z512⟩,⟨Z1477,Z5265,Z1477,Z1477⟩,⟨(R u109 Z2356 109),Z5751,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3137 109),Z7272,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4508,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1654,Z5375,Z1654,Z1654⟩,⟨(R u49 Z2578 49),Z5970,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3437,Z7415,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z173,Z3722,(R Z7776 u30 30),Z173⟩,⟨Z1122,Z4782,Z1122,Z1122⟩,⟨Z2048,(R (R Z5530 u23 23) u87 87),Z2048,Z2048⟩,⟨Z2815,Z6834,Z2815,Z2815⟩⟩,⟨⟨Z363,Z3962,Z363,Z363⟩,⟨(R u90 Z1287 90),Z4898,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2232 107),(R Z5686 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2983,Z7018,Z2983,Z2983⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4348,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1518,Z5293,Z1518,Z1518⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5776,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3189,(R (R Z7311 u16 16) u30 30),Z3189,Z3189⟩⟩,⟨⟨(R u90 Z926 90),Z4544,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1731,Z5408,Z1731,Z1731⟩,⟨(R u36 Z2640 36),(R Z6281 u16 16),(R u36 Z2640 36),(R u36 Z2640 36)⟩,⟨Z3491,(R Z7457 u30 30),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7474,(R u65 Z19 65)⟩,⟨(R Z983 u87 87),(R Z4558 u102 102),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1778 u100 100) u102 102),Z5414,(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,⟨Z2650,Z6296,Z2650,Z2650⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3739,(R Z7783 u30 30),(R (R Z191 u76 76) u100 100)⟩,⟨Z1128,Z4789,Z1128,Z1128⟩,⟨Z2053,(R (R Z5536 u23 23) u87 87),Z2053,Z2053⟩,⟨Z2827,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z3994 u23 23) u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u92 (R u90 Z1335 90) 92),(R (R Z5194 u23 23) u87 87),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u107 Z2239 107),Z5693,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2988 90),(R (R Z7030 u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z4375 u23 23) u87 87),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u90 Z1552 90),Z5301,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R Z2484 u128 128),Z5783,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3208 u128 128),(R Z7320 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z7567,(R u1 Z38 1)⟩,⟨Z1016,(R Z4628 u102 102),Z1016,Z1016⟩,⟨(R u36 Z1850 36),(R Z5446 u102 102),(R u36 Z1850 36),(R u36 Z1850 36)⟩,⟨(R u49 Z2694 49),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3793,Z7823,(R u14 Z249 14)⟩,⟨Z1201,Z4812,Z1201,Z1201⟩,⟨Z2069,(R (R (R Z5561 u23 23) u87 87) u102 102),Z2069,Z2069⟩,⟨Z2853,Z6894,Z2853,Z2853⟩⟩,⟨⟨Z391,(R (R Z4200 u23 23) u87 87),Z391,Z391⟩,⟨(R u90 Z1353 90),Z5219,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2311 45),Z5713,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3035 107),(R Z7138 u30 30),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z4404 u23 23) u87 87),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1588,(R (R (R Z5332 u23 23) u87 87) u102 102),Z1588,Z1588⟩,⟨(R u113 Z2516 113),(R Z5835 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3317,(R (R Z7365 u16 16) u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,Z7613,(R u65 Z71 65)⟩,⟨(R u92 Z1033 92),Z4688,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1950,(R Z5483 u102 102),Z1950,Z1950⟩,⟨Z2749,Z6749,Z2749,Z2749⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3849,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1238,Z4847,Z1238,Z1238⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5577 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2885,(R Z6937 u30 30),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4258 u23 23) u87 87),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1441 90) 92),Z5251,(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨Z2329,Z5740,Z2329,Z2329⟩,⟨(R u92 Z3098 92),(R Z7193 u30 30),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z776,Z4474,Z776,Z776⟩,⟨(R Z1622 u87 87),Z5362,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2550 113),Z5859,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3390,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z139,Z3684,(R (R Z7677 u64 64) u128 128),Z139⟩,⟨Z1095,Z4768,Z1095,Z1095⟩,⟨Z2017,Z5506,Z2017,Z2017⟩,⟨(R Z2783 u102 102),(R Z6784 u30 30),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z348,Z3878,Z348,Z348⟩,⟨Z1254,(R Z4878 u102 102),Z1254,Z1254⟩,⟨(R u43 Z2218 43),Z5660,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2957,Z6988,Z2957,Z2957⟩⟩,⟨⟨(R u43 Z531 43),Z4308,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1495,Z5271,Z1495,Z1495⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5764 u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3147 109),(R (R Z7292 u64 64) u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4523 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1663 92),Z5380,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2603 113),Z5997,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3455,Z7426,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R Z7503 u30 30),(R u65 Z23 65)⟩,⟨(R Z988 u87 87),Z4568,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1782 u102 102),(R (R Z5419 u23 23) u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2667,Z6330,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R Z7788 u30 30),(R u1 Z200 1)⟩,⟨Z1134,Z4796,Z1134,Z1134⟩,⟨Z2057,(R (R Z5540 u23 23) u87 87),Z2057,Z2057⟩,⟨(R Z2836 u87 87),Z6863,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z379 u16 16),Z4009,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1339 90),Z5202,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u107 Z2271 107),Z5697,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2992 90),(R (R Z7052 u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4380 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1560,Z5306,Z1560,Z1560⟩,⟨(R u49 Z2491 49),Z5787,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3232 u64 64),(R (R Z7334 u16 16) u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R Z7579 u30 30),(R u1 Z42 1)⟩,⟨Z1021,(R Z4644 u102 102),Z1021,Z1021⟩,⟨(R (R u36 Z1859 36) u44 44),Z5450,(R (R u36 Z1859 36) u44 44),(R (R u36 Z1859 36) u44 44)⟩,⟨(R u113 Z2714 113),Z6624,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3811,Z7833,(R u14 Z261 14)⟩,⟨Z1216,(R (R (R Z4818 u23 23) u87 87) u102 102),Z1216,Z1216⟩,⟨Z2095,(R (R (R Z5565 u23 23) u87 87) u102 102),Z2095,Z2095⟩,⟨Z2863,Z6910,Z2863,Z2863⟩⟩,⟨⟨Z395,Z4213,Z395,Z395⟩,⟨Z1372,(R (R Z5224 u23 23) u87 87),Z1372,Z1372⟩,⟨(R u109 Z2315 109),(R Z5725 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3044 107),Z7152,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4409 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1601,(R (R Z5336 u23 23) u87 87),Z1601,Z1601⟩,⟨(R u113 Z2521 113),Z5840,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3323,(R Z7373 u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,Z7639,(R u1 Z91 1)⟩,⟨Z1042,Z4700,Z1042,Z1042⟩,⟨Z1959,Z5488,Z1959,Z1959⟩,⟨Z2756,Z6762,Z2756,Z2756⟩⟩,⟨⟨Z315,Z3860,Z315,Z315⟩,⟨Z1242,Z4854,Z1242,Z1242⟩,⟨(R Z2177 u44 44),(R (R Z5581 u23 23) u87 87),(R Z2177 u44 44),(R Z2177 u44 44)⟩,⟨(R Z2890 u128 128),(R Z6950 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u14 Z466 14),Z4270,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u92 Z1448 92),Z5256,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5744,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u45 Z3111 45),(R Z7229 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z823,Z4492,Z823,Z823⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5367,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),Z5866,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,(R Z7402 u30 30),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z3708,(R Z7700 u30 30),(R u36 (R u12 Z150 12) 36)⟩,⟨Z1101,Z4773,Z1101,Z1101⟩,⟨Z2032,(R (R Z5522 u23 23) u87 87),Z2032,Z2032⟩,⟨Z2787,Z6795,Z2787,Z2787⟩⟩,⟨⟨(R Z352 u87 87),Z3882,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1278 u26 26),(R Z4882 u102 102),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2224 43),Z5665,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2970 u26 26),(R Z7005 u30 30),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u107 Z556 107),Z4326,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1506,Z5276,Z1506,Z1506⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5768,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3163,(R Z7300 u16 16),Z3163,Z3163⟩⟩,⟨⟨(R Z905 u26 26),Z4532,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1678,(R Z5394 u102 102),Z1678,Z1678⟩,⟨(R u113 Z2613 113),Z6073,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3462,(R (R Z7433 u64 64) u128 128),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,(R Z7513 u30 30),(R u65 Z27 65)⟩,⟨Z993,Z4576,Z993,Z993⟩,⟨(R u43 Z1804 43),(R (R Z5424 u23 23) u87 87),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R Z2677 u100 100),(R Z6457 u30 30),(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z225 65)⟩,⟨Z1140,Z4801,Z1140,Z1140⟩,⟨(R u36 Z2061 36),(R (R Z5545 u23 23) u87 87),(R u36 Z2061 36),(R u36 Z2061 36)⟩,⟨Z2840,Z6870,Z2840,Z2840⟩⟩,⟨⟨Z383,(R Z4020 u102 102),Z383,Z383⟩,⟨(R u92 (R u90 Z1345 90) 92),Z5206,(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u45 Z2299 45),Z5704,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3007 43),(R Z7063 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4392 u23 23) u87 87) u102 102),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1573,Z5310,Z1573,Z1573⟩,⟨(R u113 Z2507 113),(R Z5822 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3237,(R Z7341 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3609,(R Z7599 u30 30),(R u65 Z63 65)⟩,⟨Z1025,Z4673,Z1025,Z1025⟩,⟨(R u45 Z1892 45),(R Z5456 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),(R Z6715 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z270,Z3818,(R (R Z7847 u64 64) u128 128),Z270⟩,⟨Z1220,(R (R Z4823 u23 23) u87 87),Z1220,Z1220⟩,⟨(R (R Z2101 u100 100) u102 102),(R (R Z5569 u23 23) u87 87),(R (R Z2101 u100 100) u102 102),(R (R Z2101 u100 100) u102 102)⟩,⟨Z2869,(R Z6920 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z399,(R Z4224 u102 102),Z399,Z399⟩,⟨(R Z1385 u28 28),(R (R Z5230 u23 23) u87 87),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2320 109),(R Z5730 u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3054,(R Z7175 u16 16),Z3054,Z3054⟩⟩,⟨⟨Z753,(R (R Z4416 u23 23) u87 87),Z753,Z753⟩,⟨Z1608,Z5352,Z1608,Z1608⟩,⟨(R u49 Z2526 49),Z5844,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3328,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R Z7655 u30 30),(R u65 Z116 65)⟩,⟨(R Z1068 u23 23),Z4707,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1966,Z5496,Z1966,Z1966⟩,⟨Z2764,(R (R Z6770 u16 16) u30 30),Z2764,Z2764⟩⟩,⟨⟨Z328,Z3864,Z328,Z328⟩,⟨Z1246,Z4858,Z1246,Z1246⟩,⟨Z2201,(R (R Z5585 u23 23) u87 87),Z2201,Z2201⟩,⟨(R u113 Z2921 113),Z6963,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u90 Z495 90),Z4293,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 Z1457 92),Z5262,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u45 Z2337 45),Z5748,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3119 45),(R Z7261 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z827 u78 78),Z4501,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5371,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),Z5870,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3433,Z7411,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3715,(R Z7772 u30 30),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1108,Z4779,Z1108,Z1108⟩,⟨Z2044,(R (R Z5527 u23 23) u87 87),Z2044,Z2044⟩,⟨Z2804,(R Z6820 u30 30),Z2804,Z2804⟩⟩,⟨⟨Z357,Z3886,Z357,Z357⟩,⟨(R u90 Z1283 90),Z4895,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2228 107),Z5671,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2978,Z7012,Z2978,Z2978⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4339 u102 102),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1515,(R Z5290 u102 102),Z1515,Z1515⟩,⟨(R (R Z2456 u44 44) u64 64),Z5773,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7305 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u90 Z920 90),Z4538,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5405,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2628,Z6204,Z2628,Z2628⟩,⟨Z3467,(R Z7454 u30 30),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3557,(R Z7535 u30 30),(R u65 Z31 65)⟩,⟨Z1001,Z4584,Z1001,Z1001⟩,⟨(R u36 Z1840 36),(R (R Z5428 u23 23) u87 87),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u49 Z2682 49),(R Z6570 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3769,(R (R Z7816 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1144,Z4808,Z1144,Z1144⟩,⟨Z2065,(R (R Z5549 u23 23) u87 87),Z2065,Z2065⟩,⟨Z2846,(R (R Z6883 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z387,Z4040,Z387,Z387⟩,⟨(R u92 (R u90 Z1349 90) 92),Z5211,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u45 Z2307 45),(R Z5709 u102 102),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3018 43),(R Z7098 u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z4400 u23 23) u87 87),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1579,Z5324,Z1579,Z1579⟩,⟨(R u113 Z2511 113),(R Z5830 u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3260 u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u92 Z1029 92),Z4679,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u109 Z1931 109),Z5460,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2737,(R (R Z6730 u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3830,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1224 u23 23),Z4839,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5573 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2876,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z403,Z4236,Z403,Z403⟩,⟨(R u92 Z1394 92),(R (R Z5234 u23 23) u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2325 109),Z5736,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z7184 u16 16),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z772,(R (R Z4420 u23 23) u87 87),Z772,Z772⟩,⟨Z1617,Z5357,Z1617,Z1617⟩,⟨(R u49 Z2530 49),Z5855,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3375,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3679,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R Z1090 u87 87),Z4720,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1996,Z5501,Z1996,Z1996⟩,⟨Z2775,(R Z6777 u16 16),Z2775,Z2775⟩⟩,⟨⟨Z335,Z3874,Z335,Z335⟩,⟨(R Z1250 u87 87),Z4865,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2205,Z5656,Z2205,Z2205⟩,⟨Z2946,Z6976,Z2946,Z2946⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4298,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R Z1489 u30 30),Z5266,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2358 109),Z5752,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3139 109),Z7276,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4512,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1656 92),Z5376,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u49 Z2579 49),Z5972,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3439,Z7419,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z179,Z3733,(R Z7777 u30 30),Z179⟩,⟨Z1123,Z4783,Z1123,Z1123⟩,⟨Z2049,(R (R Z5531 u23 23) u87 87),Z2049,Z2049⟩,⟨Z2816,(R Z6848 u30 30),Z2816,Z2816⟩⟩,⟨⟨Z365,Z3970,Z365,Z365⟩,⟨Z1293,Z4900,Z1293,Z1293⟩,⟨(R u107 Z2233 107),Z5687,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2984,(R (R Z7021 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4350,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u90 Z1546 90),Z5296,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨Z2476,Z5777,Z2476,Z2476⟩,⟨Z3201,(R Z7314 u16 16),Z3201,Z3201⟩⟩,⟨⟨(R u90 Z927 90),Z4548,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u36 Z1742 36),Z5409,(R u36 Z1742 36),(R u36 Z1742 36)⟩,⟨(R u36 Z2645 36),(R Z6285 u16 16),(R u36 Z2645 36),(R u36 Z2645 36)⟩,⟨Z3496,(R Z7459 u30 30),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42025 ok42025)
