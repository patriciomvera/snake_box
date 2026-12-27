import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s19670 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265096195010743402526) (lf 57349) (lf 57349)) (node (lf 1044928033423917192) (lf 8781587005880947834894) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 974871) (lf 3408159)) (node (node (lf 110512261177481) (lf 112162400469046) (lf 110512261177481) (lf 110512261177481)) (node (lf 7852154917) (lf 15838576688) (lf 7852154917) (lf 7852154917)) (lf 16980353237) (lf 3359103)) (node (node (lf 114908697059465) (lf 139651802185806) (lf 114908697059465) (lf 114908697059465)) (node (lf 8412670170696942895236) (lf 1098971775351849002) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13282128667113555558440) (lf 86871082516496)) (node (node (lf 1279038238836817932) (lf 747672308155727880) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 131405532717199) (lf 17114783975) (lf 9298113859841822457880))) (node (node (node (lf 7158066364012550996100) (lf 9298077839840896450600) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 9002749779680795328532) (lf 26941055082509) (lf 26941055082509)) (lf 6510288981) (lf 3195205)) (node (node (lf 11476885643) (lf 109963645616186) (lf 11476885643) (lf 11476885643)) (node (lf 100617260679318) (lf 15972810814) (lf 100617260679318) (lf 100617260679318)) (lf 1585320401457315920) (lf 900812295390167080)) (node (node (lf 5704458261) (lf 16912449648) (lf 5704458261) (lf 5704458261)) (node (lf 110514274869385) (lf 129749620342832) (lf 110514274869385) (lf 110514274869385)) (lf 68727060930637) (lf 900799097828081680)) (node (node (lf 999886538786652302) (lf 93467883945996) (lf 999886538786652302) (lf 999886538786652302)) (lf 53331750395977) (lf 2072701) (lf 1008898681950502940))) (node (node (node (lf 1006706695) (lf 9297978762848117375020) (lf 1006706695) (lf 1006706695)) (node (lf 4228259883) (lf 1062930883168108564) (lf 4228259883) (lf 4228259883)) (lf 680011) (lf 3424597)) (node (node (lf 7527046280383705464964) (lf 918844282663174216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16845856939) (lf 801730896981262372) (lf 16845856939) (lf 16845856939)) (lf 1925283) (lf 12483584058)) (node (node (lf 10671546515) (lf 13154017348) (lf 10671546515) (lf 10671546515)) (node (lf 59928820162573) (lf 1062963868517138488) (lf 59928820162573) (lf 59928820162573)) (lf 139654017663206) (lf 918817891967795224)) (node (node (lf 100616656707719) (lf 765688905688498188) (lf 100616656707719) (lf 100616656707719)) (lf 123709085556937) (lf 14093884496544365527102) (lf 13422362652))) (node (node (node (lf 40134926082057) (lf 954857686519414828) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703057) (lf 97867675353126) (lf 7583703057) (lf 7583703057)) (lf 2056347) (lf 3309923)) (node (node (lf 711647915559436422) (lf 113263388508236) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 565315) (lf 91263626248230) (lf 565315) (lf 565315)) (lf 16443547845) (lf 15033983072)) (node (node (lf 118757524684948) (lf 1098994319501459506) (lf 118757524684948) (lf 118757524684948)) (lf 130305886822541) (lf 16443662515) (lf 7600896311467144855576)) (node (node (lf 57727112241161) (lf 9002812825677532119052) (lf 57727112241161) (lf 57727112241161)) (lf 102762974726248130400632852) (lf 3408145) (lf 92369580261406)))) (node (node (node (node (lf 1204357) (lf 123155906297886) (lf 1204357) (lf 1204357)) (node (lf 837764100167843978) (lf 9932505108) (lf 837764100167843978) (lf 837764100167843978)) (lf 1777863) (lf 3309861)) (node (node (lf 7379454313395251101828) (lf 113261912113206) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7852204053) (lf 11945885746) (lf 7852204053) (lf 7852204053)) (lf 778319) (lf 3473791)) (node (node (lf 114358941237388) (lf 9298167936022699835476) (lf 114358941237388) (lf 114358941237388)) (node (lf 13893181639) (lf 9003074050948594499626) (lf 13893181639) (lf 13893181639)) (lf 128108541542568) (lf 7527046280379342618640)) (node (node (lf 10478164980977407000588) (lf 1044909887320358920) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 8781650092016033906830) (lf 2056315) (lf 1134990677303492632))) (node (node (node (lf 4630814725) (lf 9371900844932887904296) (lf 4630814725) (lf 4630814725)) (node (lf 11611234469) (lf 765693304271880212) (lf 11611234469) (lf 11611234469)) (lf 6510288921) (lf 3375437)) (node (node (lf 15944059559941) (lf 9298086856935755857978) (lf 15944059559941) (lf 15944059559941)) (node (lf 1107986125593821334) (lf 130857453863016) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 106994141370981130044981282) (lf 918828892922937388)) (node (node (lf 83572884127876) (lf 950352988990685192) (lf 83572884127876) (lf 83572884127876)) (node (lf 8560262142083443769540) (lf 1098992666072973360) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1135037413930598604) (lf 918813496337596432)) (node (node (lf 1400995) (lf 9395748876) (lf 1400995) (lf 1400995)) (lf 53331750395921) (lf 1711436586065690716) (lf 918828887084204060))) (node (node (node (lf 13355786375) (lf 102266124582956) (lf 13355786375) (lf 13355786375)) (node (lf 7449600049) (lf 91270471270436) (lf 7449600049) (lf 7449600049)) (lf 614427) (lf 3490135)) (node (node (lf 1171471) (lf 113263120072776) (lf 1171471) (lf 1171471)) (node (lf 2072749) (lf 1062939679261065252) (lf 2072749) (lf 2072749)) (lf 7852597349) (lf 109964249923656)) (node (node (lf 12282159239) (lf 950357388916310052) (lf 12282159239) (lf 12282159239)) (node (lf 100344827939109294114947084) (lf 1062957271447273534) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1144045712696983758) (lf 9297870665461944008728)) (node (node (lf 1035920284480454790) (lf 7231889365801174908940) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1008921229322191048) (lf 1148555360443678942) (lf 1135019264605519900))) (node (node (node (lf 79791760605869320014209028) (lf 123156845821996) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3959873587) (lf 11408965674) (lf 3959873587) (lf 3959873587)) (lf 6510321741) (lf 3457393)) (node (node (lf 927828394321764486) (lf 9298167931624653324364) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1613893) (lf 1044926379994890278) (lf 1613893) (lf 1613893)) (lf 7047274535) (lf 16912769148)) (node (node (lf 1269787) (lf 93467615510536) (lf 1269787) (lf 1269787)) (lf 8707800064226900869260) (lf 2007157) (lf 109961363914776)) (node (node (lf 57728185999397) (lf 936825693676224524) (lf 57728185999397) (lf 57728185999397)) (lf 8117540287063797563540) (lf 3375385) (lf 94568603549726)))) (node (node (node (node (lf 1204359) (lf 138549069316126) (lf 1204359) (lf 1204359)) (node (lf 1053944578863022218) (lf 114359142055956) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 2023635) (lf 3408183)) (node (node (lf 5033517067) (lf 9298113876334496874550) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 507960) (lf 1499191) (lf 1499191)) (lf 1827023) (lf 13087408144)) (node (node (lf 10134659219) (lf 1144030862041284692) (lf 10134659219) (lf 10134659219)) (node (lf 8486430125394151096454) (lf 936846584397054000) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846266603) (lf 9371720687753653223440)) (node (node (lf 10551960982613777399830) (lf 6051198665889813790732) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 62127843434573) (lf 17114833147) (lf 837756396002066460))) (node (node (node (lf 13221568645) (lf 1134999473396514856) (lf 13221568645) (lf 13221568645)) (node (lf 15906218155) (lf 81367618945044) (lf 15906218155) (lf 15906218155)) (lf 14564368537) (lf 3359055)) (node (node (lf 42334217805837) (lf 9371900854828492554298) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825541145) (lf 747687701855387684) (lf 3825541145) (lf 3825541145)) (lf 1876163) (lf 11543273516)) (node (node (lf 1237015) (lf 950352989795991572) (lf 1237015) (lf 1237015)) (node (lf 1663051) (lf 1099009158747635760) (lf 1663051) (lf 1663051)) (lf 1135037413527748780) (lf 113259361976336)) (node (node (lf 95119098552453) (lf 134149814779916) (lf 95119098552453) (lf 95119098552453)) (lf 62127843385361) (lf 2072821) (lf 837769590141796380))) (node (node (node (lf 13356032135) (lf 8265060173910305767468) (lf 13356032135) (lf 13356032135)) (node (lf 4228210703) (lf 11006312484) (lf 4228210703) (lf 4228210703)) (lf 1810643) (lf 3318163)) (node (node (lf 5301854223) (lf 9371900862525073948744) (lf 5301854223) (lf 5301854223)) (node (lf 69823216705591) (lf 9002812838871671652388) (lf 69823216705591) (lf 69823216705591)) (lf 6778560549) (lf 13691805772)) (node (node (lf 10330573011789929414664) (lf 950357389318963242) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 114912724082829) (lf 1099009158747635774) (lf 114912724082829) (lf 114912724082829)) (lf 62129722695761) (lf 94568200896536)) (node (node (lf 31338833174565) (lf 76969572433932) (lf 31338833174565) (lf 31338833174565)) (lf 679955) (lf 2072801) (lf 123152819290140))) (node (node (node (lf 92919001325703) (lf 138550008840236) (lf 92919001325703) (lf 92919001325703)) (node (lf 837769598262853778) (lf 129753781469226) (lf 837769598262853778) (lf 837769598262853778)) (lf 8389369941) (lf 3219847)) (node (node (lf 26939175854093) (lf 139651667968076) (lf 26939175854093) (lf 26939175854093)) (node (lf 117111747322053) (lf 882798990016774186) (lf 117111747322053) (lf 117111747322053)) (lf 15638257863) (lf 684626310076760080)) (node (node (lf 3959660571) (lf 114358336749576) (lf 3959660571) (lf 3959660571)) (lf 1695823) (lf 1135041812513980628) (lf 9298077831044803428376)) (node (node (lf 57727649128457) (lf 8781587004781436207116) (lf 57727649128457) (lf 57727649128457)) (lf 729171) (lf 3522841) (lf 7822257243650597011486)))) (node (node (node (node (lf 1335435) (lf 9297978760649094119464) (lf 1335435) (lf 1335435)) (node (lf 59926672416811) (lf 6272631656766815633428) (lf 59926672416811) (lf 59926672416811)) (lf 1630359) (lf 3506491)) (node (node (lf 13624254603) (lf 12214730806) (lf 13624254603) (lf 13624254603)) (node (lf 93694038668630720082395158) (lf 16375513144) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 12986944728738600517712) (lf 1335324)) (node (node (lf 7748434236364146507923) (lf 15033303136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99135754527527676485877828) (lf 114354578456624) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040943819) (lf 102264245534736)) (node (node (lf 999886538786652302) (lf 666609714423037964) (lf 999886538786652302) (lf 999886538786652302)) (lf 44535523123217) (lf 17114816699) (lf 1134993975837704220))) (node (node (node (lf 11074183301) (lf 9372080988917983051816) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 801722101290909716) (lf 130303739076749) (lf 130303739076749)) (lf 1008925627771322520) (lf 3490127)) (node (node (lf 112709673787525) (lf 138550948364346) (lf 112709673787525) (lf 112709673787525)) (node (lf 11585104749883086422042) (lf 765702100364902436) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1892547) (lf 878304194132918326)) (node (node (lf 10268893331) (lf 1826864) (lf 10268893331) (lf 10268893331)) (node (lf 13758980235) (lf 1098976173398409266) (lf 13758980235) (lf 13758980235)) (lf 8523751535) (lf 9664593936)) (node (node (lf 8412490009117514285188) (lf 738667308461096972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 114912858316945) (lf 16980484317) (lf 12214255644))) (node (node (node (lf 13745036271621) (lf 9371864818334892130348) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288703017) (lf 129753378816036) (lf 3288703017) (lf 3288703017)) (lf 1728715) (lf 3473761)) (node (node (lf 113809185431687) (lf 138551887888456) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228309023) (lf 1062939679261179940) (lf 4228309023) (lf 4228309023)) (lf 15638241445) (lf 14228676692)) (node (node (lf 10330573028832560971784) (lf 1062965521945559082) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 130306960662733) (lf 13577312605488510992464) (lf 7600878297068635340824)) (node (node (lf 26940786663433) (lf 1098955282677366796) (lf 26940786663433) (lf 26940786663433)) (lf 1728659) (lf 3547567) (lf 138546787516444))) (node (node (node (lf 92919001325701) (lf 8264979114614571089974) (lf 92919001325701) (lf 92919001325701)) (node (lf 3825623077) (lf 507952) (lf 3825623077) (lf 3825623077)) (lf 8389369885) (lf 3441021)) (node (node (lf 10035389090457605750796) (lf 9371900865823608832078) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 125908377247941) (lf 8707664936990316838954) (lf 125908377247941) (lf 125908377247941)) (lf 16577781927) (lf 83572547584016)) (node (node (lf 12550660251) (lf 6125057697579801018376) (lf 12550660251) (lf 12550660251)) (lf 100949364644900102929432590) (lf 138554908639444) (lf 9298086838244058185752)) (node (node (lf 128104447402121) (lf 9529966606) (lf 128104447402121) (lf 128104447402121)) (lf 729111) (lf 3473693) (lf 918821192918990878))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954849989938020382) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554691580040) (lf 8781713106670514438158) (lf 127554691580040) (lf 127554691580040)) (lf 103367511432038938879508502) (lf 3473695)) (node (node (lf 110512261243017) (lf 9298077847537477845046) (lf 110512261243017) (lf 110512261243017)) (node (lf 7852154901) (lf 15972810800) (lf 7852154901) (lf 7852154901)) (lf 16980353229) (lf 3383707)) (node (node (lf 114908697043081) (lf 9372081009808703979598) (lf 114908697043081) (lf 114908697043081)) (node (lf 8412670172895966150788) (lf 1062942977796063274) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13282160193960348811304) (lf 9297870661063897497616)) (node (node (lf 10478164980977407000588) (lf 747672308692598792) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 131405532684431) (lf 17114783927) (lf 9371900836136794882072))) (node (node (node (lf 1409359877) (lf 113260972589096) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416805) (lf 9002758786880050085908) (lf 59926672416805) (lf 59926672416805)) (lf 5973385289) (lf 3342661)) (node (node (lf 13624500363) (lf 112162668904506) (lf 13624500363) (lf 13624500363)) (node (lf 135252212596902) (lf 16375513150) (lf 135252212596902) (lf 135252212596902)) (lf 15101305041) (lf 1008898686447255592)) (node (node (lf 5704491029) (lf 17046683760) (lf 5704491029) (lf 5704491029)) (node (lf 128106595147913) (lf 130849266188336) (lf 128106595147913) (lf 128106595147913)) (lf 68727060930605) (lf 109960827043856)) (node (node (lf 303139) (lf 9395634188) (lf 303139) (lf 303139)) (lf 62127843418185) (lf 14020088513050675347548) (lf 11274616860))) (node (node (node (lf 9597689991) (lf 9371765739143089799212) (lf 9597689991) (lf 9597689991)) (node (lf 7449485355) (lf 1098959680723943444) (lf 7449485355) (lf 7449485355)) (lf 1007699) (lf 3473749)) (node (node (lf 918828891648401546) (lf 112163608428616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1126002723126591642) (lf 90163711967268) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1990851) (lf 12482797626)) (node (node (lf 12282159251) (lf 15839420524) (lf 12282159251) (lf 12282159251)) (node (lf 59928551661581) (lf 1062977062656868408) (lf 59928551661581) (lf 59928551661581)) (lf 131407344877774) (lf 10200776728)) (node (node (lf 127005875314855) (lf 6567806579146423091212) (lf 127005875314855) (lf 127005875314855)) (lf 114912724066449) (lf 14093884494345342271550) (lf 954875276826345500))) (node (node (node (lf 79791760605864921497911300) (lf 116559775957036) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695672337) (lf 11140530214) (lf 62125695672337) (lf 62125695672337)) (lf 9224371956932425629850) (lf 3211625)) (node (node (lf 7600770206283894702214) (lf 116561923440716) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1614019) (lf 1044926379994775590) (lf 1614019) (lf 1614019)) (lf 16443547813) (lf 1335408)) (node (node (lf 972861642219094152) (lf 76974940848136) (lf 972861642219094152) (lf 972861642219094152)) (lf 130306960629901) (lf 16577880243) (lf 102264782405656)) (node (node (lf 31339370061861) (lf 936825693676175372) (lf 31339370061861) (lf 31339370061861)) (lf 121510599237781) (lf 3457297) (lf 9297915704756752678942)))) (node (node (node (node (lf 1335429) (lf 9298167906335885885470) (lf 1335429) (lf 1335429)) (node (lf 1053944578930204834) (lf 97866467393556) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 2023641) (lf 3326245)) (node (node (lf 7379454317793297612932) (lf 9298086854736732602422) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7852040213) (lf 114361155321906) (lf 7852040213) (lf 7852040213)) (lf 1040479) (lf 3506559)) (node (node (lf 114358941237384) (lf 9371954912317672259668) (lf 114358941237384) (lf 114358941237384)) (node (lf 15503794375) (lf 9003083058147849257002) (lf 15503794375) (lf 15503794375)) (lf 128108541313192) (lf 774698308261478416)) (node (node (lf 1279072873654419468) (lf 1044909887320424456) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 1712209) (lf 8523849851) (lf 138548666662936))) (node (node (node (lf 9463472261) (lf 123156577386536) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 8707628896098669903892) (lf 95119232770189) (lf 95119232770189)) (lf 5973286937) (lf 3391821)) (node (node (lf 24740957921293) (lf 8265096210403906191418) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655849) (lf 130857722298476) (lf 3825655849) (lf 3825655849)) (lf 1892581) (lf 918841537910636588)) (node (node (lf 116558434312338) (lf 9395920908) (lf 116558434312338) (lf 116558434312338)) (node (lf 7969930299079227113608) (lf 1062977062656868400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1135037413930598572) (lf 112159850332176)) (node (node (lf 1466531) (lf 114358605185036) (lf 1466531) (lf 1466531)) (lf 62127843418129) (lf 1711436585663037532) (lf 94565516541980))) (node (node (node (lf 11208351879) (lf 7527172396562072010796) (lf 11208351879) (lf 11208351879)) (node (lf 4228210727) (lf 93469494558756) (lf 4228210727) (lf 4228210727)) (lf 1007643) (lf 3539287)) (node (node (lf 2080514063) (lf 8265096218100487585864) (lf 2080514063) (lf 2080514063)) (node (lf 16912957612) (lf 1098968476816900132) (lf 16912957612) (lf 16912957612)) (lf 7047258181) (lf 13423370312)) (node (node (lf 1253401) (lf 950367284521107492) (lf 1253401) (lf 1253401)) (node (lf 100344827939107644646129676) (lf 1071971067906097214) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129856946281) (lf 7527028270378879615000)) (node (node (lf 1035927981061849222) (lf 8707628891700623392780) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1008921229322158224) (lf 17114833121) (lf 113257214492700))) (node (node (node (lf 84122371432583) (lf 11543642156) (lf 84122371432583) (lf 84122371432583)) (node (lf 102816619585683) (lf 11409014826) (lf 102816619585683) (lf 102816619585683)) (lf 8389402717) (lf 3482023)) (node (node (lf 927828394254614662) (lf 13691125836) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 46734412161093) (lf 801734195516145706) (lf 46734412161093) (lf 46734412161093)) (lf 7449927751) (lf 16913031292)) (node (node (lf 2080612379) (lf 9127198728) (lf 2080612379) (lf 2080612379)) (lf 8707854109071898132620) (lf 8389566579) (lf 7600977376260437671960)) (node (node (lf 57727112224777) (lf 1062926485121646604) (lf 57727112224777) (lf 57727112224777)) (lf 9003002018649834406036) (lf 3408153) (lf 9297933719155262193694)))) (node (node (node (node (lf 1335431) (lf 139648580960286) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 129752305074196) (lf 1417261) (lf 1417261)) (lf 1728663) (lf 3522871)) (node (node (lf 9597722763) (lf 9371900852629469298742) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930803) (lf 13959299128) (lf 34638441930803) (lf 34638441930803)) (lf 2089183) (lf 1135014318145765392)) (node (node (lf 10403094675) (lf 138552693194836) (lf 10403094675) (lf 10403094675)) (node (lf 1646665) (lf 1062947375842476080) (lf 1646665) (lf 1646665)) (lf 15906726091) (lf 7600878292670588829712)) (node (node (lf 10551960982613777399822) (lf 6272559594774731063308) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 44535523155985) (lf 16980598971) (lf 1008893184392282140))) (node (node (node (lf 10000375941) (lf 1144006672785473576) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 81368021598228) (lf 130303739125901) (lf 130303739125901)) (lf 15101272265) (lf 3408207)) (node (node (lf 95117487743115) (lf 123157785346106) (lf 95117487743115) (lf 95117487743115)) (node (lf 1531963) (lf 8560036937906308562980) (lf 1531963) (lf 1531963)) (lf 1876131) (lf 13087637548)) (node (node (lf 2080579607) (lf 116008409235476) (lf 2080579607) (lf 2080579607)) (node (lf 5302231115) (lf 1062947375842525234) (lf 5302231115) (lf 5302231115)) (lf 1957999) (lf 116557896908816)) (node (node (lf 125905692598437) (lf 6272631652368769122316) (lf 125905692598437) (lf 125905692598437)) (lf 62128917192721) (lf 2072813) (lf 918834384642424860))) (node (node (node (lf 7305658333200028598407) (lf 918828889500385324) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449600043) (lf 11006361636) (lf 7449600043) (lf 7449600043)) (lf 1810635) (lf 3375457)) (node (node (lf 87420906365067) (lf 1008916275210747976) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228341791) (lf 1044925280483213348) (lf 4228341791) (lf 4228341791)) (lf 15906709733) (lf 1135019269370642508)) (node (node (lf 10330573028832560988180) (lf 116009885696042) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 130305886871693) (lf 9003056050843736145988) (lf 130305886871693) (lf 130305886871693)) (lf 62129722695729) (lf 9297933715856727310360)) (node (node (lf 22542605918217) (lf 76969975087116) (lf 22542605918217) (lf 22542605918217)) (lf 1745107) (lf 17047716064) (lf 15033171996))) (node (node (node (lf 84122371432581) (lf 139649520484396) (lf 84122371432581) (lf 84122371432581)) (node (lf 1089973376620322978) (lf 134151828045866) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 6241820701) (lf 3375485)) (node (node (lf 26939175854089) (lf 9372081008709192351820) (lf 26939175854089) (lf 26939175854089)) (node (lf 112713432342661) (lf 1062942977795948586) (lf 112713432342661) (lf 112713432342661)) (lf 15638257831) (lf 7379382255796850196496)) (node (node (lf 3959676955) (lf 127552476479496) (lf 3959676955) (lf 3959676955)) (lf 100949364644900102929465414) (lf 138554908754148) (lf 7822347312344609701912)) (node (node (lf 57728185999369) (lf 9003074034455920082956) (lf 57728185999369) (lf 57728185999369)) (lf 778329) (lf 3375389) (lf 8264979101420431556638)))) (node (node (node (node (lf 1597579) (lf 837761897184313384) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 738671705970737172) (lf 24741897609229) (lf 24741897609229)) (lf 2023575) (lf 3522875)) (node (node (lf 10403045515) (lf 138550679928886) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407855654) (lf 13959299134) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 12986944728738600517712) (lf 1597468)) (node (node (lf 1220629) (lf 1135030259722092640) (lf 1220629) (lf 1220629)) (node (lf 99135164195684672269221896) (lf 127550328602672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040943787) (lf 7527172381168909221904)) (node (node (lf 122056462254230) (lf 8707529812508821061644) (lf 122056462254230) (lf 122056462254230)) (lf 62128917192783) (lf 16846315707) (lf 1144001175226662940))) (node (node (node (lf 13221666949) (lf 7527091331768779194412) (lf 13221666949) (lf 13221666949)) (node (lf 15906218125) (lf 801722101693562900) (lf 15906218125) (lf 15906218125)) (lf 761931) (lf 3539279)) (node (node (lf 112711552868493) (lf 139650460008506) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824107) (lf 765702100767555620) (lf 12550824107) (lf 12550824107)) (lf 1892515) (lf 12215148598)) (node (node (lf 10671562903) (lf 14966734898) (lf 10671562903) (lf 10671562903)) (node (lf 13893197963) (lf 9003074055346641010738) (lf 13893197963) (lf 13893197963)) (lf 7584211023) (lf 1134986279256981520)) (node (node (lf 1026913085091496068) (lf 738667308863750156) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 123709085573321) (lf 2089087) (lf 102262098051100))) (node (node (node (lf 22541666230281) (lf 927836088755142700) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703085) (lf 134151425392676) (lf 7583703085) (lf 7583703085)) (lf 1728667) (lf 3490145)) (node (node (lf 113810124972175) (lf 139651399532616) (lf 113810124972175) (lf 113810124972175)) (node (lf 8523341879) (lf 8707908128071660404772) (lf 8523341879) (lf 8523341879)) (lf 16443613413) (lf 1135023667417153620)) (node (node (lf 119307280490633) (lf 1098994318964588586) (lf 119307280490633) (lf 119307280490633)) (lf 121510062301325) (lf 13577312605488510795824) (lf 8264961083723387158552)) (node (node (lf 57727649128487) (lf 801717703244398604) (lf 57727649128487) (lf 57727649128487)) (lf 1744981) (lf 3293449) (lf 16912449564))) (node (node (node (lf 110511187370117) (lf 102266795671606) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825623061) (lf 13153894448) (lf 3825623061) (lf 3825623061)) (lf 15101305045) (lf 3473789)) (node (node (lf 10035389090457605750792) (lf 13825343566) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 117111747289221) (lf 9002812842170206535722) (lf 117111747289221) (lf 117111747289221)) (lf 15503777959) (lf 9297843639466133225488)) (node (node (lf 12550627475) (lf 738665108900970504) (lf 12550627475) (lf 12550627475)) (lf 100949364644899552838074382) (lf 2023543) (lf 8265096191712208519192)) (node (node (lf 128104447385737) (lf 107761669537806) (lf 128104447385737) (lf 128104447385737)) (lf 778263) (lf 3490077) (lf 112160789856286))))) (node (node (node (node (node (lf 1106053) (lf 116558836432926) (lf 1106053) (lf 1106053)) (node (lf 127554691563656) (lf 90169885884436) (lf 127554691563656) (lf 127554691563656)) (lf 1777875) (lf 3490079)) (node (node (lf 6198790635083801870468) (lf 7822347328837284118582) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3825508373) (lf 16375513136) (lf 3825508373) (lf 3825508373)) (lf 1135030266232471756) (lf 3408255)) (node (node (lf 79724123619464) (lf 1008922872280514644) (lf 79724123619464) (lf 79724123619464)) (node (lf 5302198343) (lf 1098971775351898154) (lf 5302198343) (lf 5302198343)) (lf 13282160193960214593576) (lf 92368640737296)) (node (node (lf 1279072873654468628) (lf 8560036922513145774088) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 8781650092566125297862) (lf 16577781943) (lf 123155503644696))) (node (node (node (lf 4630585349) (lf 9298086847040151207976) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 765693303735009300) (lf 59926672416781) (lf 59926672416781)) (lf 5973385241) (lf 3408201)) (node (node (lf 7453250302387237781643) (lf 9298077849736501100602) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135252212596886) (lf 130855843250256) (lf 135252212596886) (lf 135252212596886)) (lf 1013431976714764496) (lf 92369916395560)) (node (node (lf 117108257235091) (lf 1144052852273938544) (lf 117108257235091) (lf 117108257235091)) (node (lf 114912455598217) (lf 134148203724848) (lf 114912455598217) (lf 114912455598217)) (lf 62129722466349) (lf 7600977371862391160848)) (node (node (lf 1351843) (lf 97865930522636) (lf 1351843) (lf 1351843)) (lf 44535388905489) (lf 1711436586065756268) (lf 1134999473395925020))) (node (node (node (lf 10134560903) (lf 7527109346167288709164) (lf 10134560903) (lf 10134560903)) (node (lf 3288653839) (lf 1098959680723992596) (lf 3288653839) (lf 3288653839)) (lf 679963) (lf 3490133)) (node (node (lf 918828891447050372) (lf 7822347338732888768584) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1532077) (lf 90164114620452) (lf 1532077) (lf 1532077)) (lf 1990819) (lf 13087752250)) (node (node (lf 10671546503) (lf 15839518828) (lf 10671546503) (lf 10671546503)) (node (lf 100344827939109294114947140) (lf 1071986461069115448) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139654017663182) (lf 8264852997332330070040)) (node (node (lf 819747502366670982) (lf 765688906225369100) (lf 819747502366670982) (lf 819747502366670982)) (lf 123709085556881) (lf 115457101795695841518534718) (lf 112157702848540))) (node (node (node (lf 79791760605869319544422404) (lf 9371900847131911159852) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 62125695639569) (lf 11140579366) (lf 62125695639569) (lf 62125695639569)) (lf 1810525) (lf 3309929)) (node (node (lf 927820697673220230) (lf 1008918474234003532) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1630403) (lf 91263626313766) (lf 1630403) (lf 1630403)) (lf 15369543845) (lf 1597552)) (node (node (lf 118757524684936) (lf 78074452492296) (lf 118757524684936) (lf 118757524684936)) (lf 8707854109071898132676) (lf 16846315699) (lf 9297996766251510611992)) (node (node (lf 26940786647049) (lf 1062926485121597452) (lf 26940786647049) (lf 26940786647049)) (lf 134704470204565) (lf 3522833) (lf 7527046288075924013086)))) (node (node (node (node (lf 1597573) (lf 10604118046) (lf 1597573) (lf 1597573)) (node (lf 1053936882281627786) (lf 9932570644) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1777815) (lf 3424565)) (node (node (lf 7379454317793767399558) (lf 8265096208204882935862) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1387139474911428628) (lf 129754318340146) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 778271) (lf 3539327)) (node (node (lf 114358941221000) (lf 14227996756) (lf 114358941221000) (lf 114358941221000)) (node (lf 13490512007) (lf 97860293378096) (lf 13490512007) (lf 13490512007)) (lf 128108407095464) (lf 94567664025616)) (node (node (lf 1302559) (lf 78074720927756) (lf 1302559) (lf 1302559)) (lf 44535523156041) (lf 8389615675) (lf 139648178307096))) (node (node (node (lf 10000343173) (lf 9298167911833444024360) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 9002776801278559600660) (lf 130303739125925) (lf 130303739125925)) (lf 15101272277) (lf 3457357)) (node (node (lf 42333143965709) (lf 954865383100809274) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 134156257230956) (lf 3825655833) (lf 3825655833)) (lf 1925349) (lf 107213927350316)) (node (node (lf 116558232961156) (lf 950352989259120652) (lf 116558232961156) (lf 116558232961156)) (node (lf 8560262138234951729288) (lf 1071986461069115440) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1135037413930401964) (lf 9371864802941729341456)) (node (node (lf 1351717) (lf 129751768203276) (lf 1351717) (lf 1351717)) (lf 62128917192777) (lf 2072827) (lf 11543085084))) (node (node (node (lf 13355835527) (lf 109962706092076) (lf 13355835527) (lf 13355835527)) (node (lf 2886000655) (lf 11006246948) (lf 2886000655) (lf 2886000655)) (lf 104576584825608356753915930) (lf 3359067)) (node (node (lf 43432789811215) (lf 954873079682203720) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341815) (lf 801730897383931940) (lf 4228341815) (lf 4228341815)) (lf 7852630117) (lf 1135017070347386952)) (node (node (lf 31337759285257) (lf 1098994318561935396) (lf 31337759285257) (lf 31337759285257)) (node (lf 114912724082885) (lf 1071986461069115454) (lf 114912724082885) (lf 114912724082885)) (lf 62129856946225) (lf 6862963498122637312024)) (node (node (lf 1384489) (lf 9002776796880513089548) (lf 1384489) (lf 1384489)) (lf 1008921229187940496) (lf 2089213) (lf 13825064988))) (node (node (node (lf 92918464454791) (lf 1135001672419770412) (lf 92918464454791) (lf 92918464454791)) (node (lf 133603213631667) (lf 107763548586026) (lf 133603213631667) (lf 133603213631667)) (lf 6510321693) (lf 3506545)) (node (node (lf 1187857) (lf 1144026463994773580) (lf 1187857) (lf 1187857)) (node (lf 97926681079912863791333380) (lf 93462246850602) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040927463) (lf 17046986878)) (node (node (lf 1946378259) (lf 9127264264) (lf 1946378259) (lf 1946378259)) (lf 8707854107422429315212) (lf 8389566565) (lf 918817894384107544)) (node (node (lf 31339370061833) (lf 8707745985290935238668) (lf 31339370061833) (lf 31339370061833)) (lf 9002984002601856041108) (lf 3424537) (lf 8264961087021922041886)))) (node (node (node (node (lf 1597575) (lf 94569274638376) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 130851816718356) (lf 26941055131685) (lf 26941055131685)) (lf 2023647) (lf 3359035)) (node (node (lf 10403029131) (lf 1008906379606097974) (lf 10403029131) (lf 10403029131)) (node (lf 31339772796967) (lf 15570108472) (lf 31339772796967) (lf 31339772796967)) (lf 1826975) (lf 13087473688)) (node (node (lf 12013707411) (lf 139652204838996) (lf 12013707411) (lf 12013707411)) (node (lf 57729796874309) (lf 1098976173398310960) (lf 57729796874309) (lf 57729796874309)) (lf 15906726059) (lf 100065222246416)) (node (node (lf 10551960982613777367054) (lf 666609713886167052) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 53331750412361) (lf 17114816755) (lf 86868935032860))) (node (node (node (lf 11074117765) (lf 138549740404776) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 1062930883168043028) (lf 11611185293) (lf 11611185293)) (lf 15101272217) (lf 3440975)) (node (node (lf 112709673787531) (lf 12483166266) (lf 112709673787531) (lf 112709673787531)) (node (lf 11585104751532957909018) (lf 765702099828031524) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1925351) (lf 1135014320024813612)) (node (node (lf 3691192343) (lf 14966620196) (lf 3691192343) (lf 3691192343)) (node (lf 13893214411) (lf 1098976173398360114) (lf 13893214411) (lf 13893214411)) (lf 69826572574827) (lf 1008885488885170192)) (node (node (lf 774711505958748292) (lf 738667307924226060) (lf 774711505958748292) (lf 774711505958748292)) (lf 114912858317001) (lf 2072797) (lf 927841584031383580))) (node (node (node (lf 1122313) (lf 112161729380396) (lf 1122313) (lf 1122313)) (node (lf 7449436175) (lf 114360215797796) (lf 7449436175) (lf 7449436175)) (lf 2056413) (lf 3408225)) (node (node (lf 113809185431691) (lf 123158724870216) (lf 113809185431691) (lf 113809185431691)) (node (lf 8523341883) (lf 1062939679261130788) (lf 8523341883) (lf 8523341883)) (lf 16443580645) (lf 13826023502)) (node (node (lf 84628054252196339615170568) (lf 950367284923760682) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 130306155323589) (lf 8781713142954398154832) (lf 130306155323589) (lf 130306155323589)) (lf 62129722499121) (lf 9371720692151699734552)) (node (node (lf 57727112241189) (lf 882782497342357516) (lf 57727112241189) (lf 57727112241189)) (lf 1728707) (lf 3293443) (lf 1144037459110920220))) (node (node (node (lf 92918464454789) (lf 9372080991117006307372) (lf 92918464454789) (lf 92918464454789)) (node (lf 1089971177395601554) (lf 11945787440) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 8389369933) (lf 3391869)) (node (node (lf 26939175837705) (lf 954876378217087054) (lf 26939175837705) (lf 26939175837705)) (node (lf 125908377215173) (lf 1098971775351783466) (lf 125908377215173) (lf 125908377215173)) (lf 16040911047) (lf 7526956208386795044880)) (node (node (lf 10671579283) (lf 129751499767816) (lf 10671579283) (lf 10671579283)) (lf 100948774286038799349235726) (lf 138554908754132) (lf 927825093638864920)) (node (node (lf 92919941079177) (lf 93468018163726) (lf 92919941079177) (lf 92919941079177)) (lf 729159) (lf 3391773) (lf 102265185058846)))) (node (node (node (node (lf 1335443) (lf 102265856147496) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 6567779561946705330196) (lf 59926403964965) (lf 59926403964965)) (lf 9076798002143725928598) (lf 3350935)) (node (node (lf 11476787339) (lf 139650191573046) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 15570108478) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1585320401457348696) (lf 10940039198)) (node (node (lf 1946361877) (lf 138553498501216) (lf 1946361877) (lf 1946361877)) (node (lf 99135754527527676485877768) (lf 129749620293680) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15772246187) (lf 7600959357463881646096)) (node (node (lf 122056462254222) (lf 9002677717688710758412) (lf 122056462254222) (lf 122056462254222)) (lf 53331750412305) (lf 16846250171) (lf 900812289282998300))) (node (node (node (lf 13221798021) (lf 819749697698054188) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 8707664924895688933396) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1007709) (lf 3375445)) (node (node (lf 774698310208405636) (lf 7600977402648716738632) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824091) (lf 8707628904894762926116) (lf 12550824091) (lf 12550824091)) (lf 1990891) (lf 13087719478)) (node (node (lf 10268893319) (lf 1826872) (lf 10268893319) (lf 10268893319)) (node (lf 8634004080183119200394) (lf 129749620342840) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523735119) (lf 138548129792016)) (node (node (lf 1026915284114751620) (lf 8707601870102859120652) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 114912858284177) (lf 14093884496544902529118) (lf 12482723868))) (node (node (node (lf 40133852274697) (lf 113261241024556) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670225) (lf 93469628776486) (lf 3288670225) (lf 3288670225)) (lf 2056395) (lf 3514795)) (node (node (lf 113810124955787) (lf 9372081006510169096264) (lf 113810124955787) (lf 113810124955787)) (node (lf 69823216672799) (lf 9003074047650059616292) (lf 69823216672799) (lf 69823216672799)) (lf 15906676933) (lf 15033172003)) (node (node (lf 84122707067016) (lf 116011630624816) (lf 84122707067016) (lf 84122707067016)) (lf 130306155323533) (lf 16577896691) (lf 100065759117336)) (node (node (lf 31338833174537) (lf 7674647252368028483596) (lf 31338833174537) (lf 31338833174537)) (lf 64327135043605) (lf 3326217) (lf 17046683676))) (node (node (node (lf 92919001391241) (lf 109963377180726) (lf 92919001391241) (lf 92919001391241)) (node (lf 7852204083) (lf 13959299120) (lf 7852204083) (lf 7852204083)) (lf 15101305037) (lf 3506557)) (node (node (lf 10035389090457605734408) (lf 1135020364117442638) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7822338331541218279556) (lf 93462649569322) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1908841) (lf 79172353622032)) (node (node (lf 12550627467) (lf 738665109437841416) (lf 12550627467) (lf 12550627467)) (lf 131405666967695) (lf 8523800631) (lf 954846691403137048)) (node (node (lf 92919873962120) (lf 130851414065166) (lf 92919873962120) (lf 92919873962120)) (lf 974919) (lf 3522845) (lf 9298077834343338311710))))) (node (node (node (node (node (lf 1138821) (lf 9298113863140357341214) (lf 1138821) (lf 1138821)) (node (lf 3959791659) (lf 93468420816916) (lf 3959791659) (lf 3959791659)) (lf 1827033) (lf 3522847)) (node (node (lf 7379382255801213173892) (lf 8265069186607118663734) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7852204069) (lf 11945836594) (lf 7852204069) (lf 7852204069)) (lf 794719) (lf 3441023)) (node (node (lf 936828446616682632) (lf 123159530176596) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4899528711) (lf 8707746001783609655338) (lf 4899528711) (lf 4899528711)) (lf 128108541542600) (lf 7379472327789397770256)) (node (node (lf 1279072873654468620) (lf 74770549178376) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 8191291231262545068174) (lf 1144050111280365750) (lf 10201464856))) (node (node (node (lf 4630683653) (lf 116559507521576) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 6567806583544469602324) (lf 59926403915789) (lf 59926403915789)) (lf 6510288969) (lf 3424585)) (node (node (lf 1155085) (lf 113262180548666) (lf 1155085) (lf 1155085)) (node (lf 135252212498582) (lf 129757942218856) (lf 135252212498582) (lf 135252212498582)) (lf 843877) (lf 11275624488)) (node (node (lf 117108257235077) (lf 139654889193596) (lf 117108257235077) (lf 117108257235077)) (node (lf 128107132035209) (lf 1062957271447273520) (lf 128107132035209) (lf 128107132035209)) (lf 68726792233005) (lf 8265060158517142978576)) (node (node (lf 1368227) (lf 9395699724) (lf 1368227) (lf 1368227)) (lf 62128917192781) (lf 1711436586065756252) (lf 1144006672784883740))) (node (node (node (lf 11208302727) (lf 837764096207568940) (lf 11208302727) (lf 11208302727)) (node (lf 4228259855) (lf 9003074038853966594068) (lf 4228259855) (lf 4228259855)) (lf 1007691) (lf 3424599)) (node (node (lf 918828891648401540) (lf 927851481917931592) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 2072763) (lf 1044925280483147812) (lf 2072763) (lf 2072763)) (lf 8929278100447367282850) (lf 109962102440008)) (node (node (lf 12282224791) (lf 950352990869733412) (lf 12282224791) (lf 12282224791)) (node (lf 100344237589254090412032012) (lf 1099008059235991608) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139654017630414) (lf 86871619387416)) (node (node (lf 1035927981128999074) (lf 765688906628022284) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 123709085524113) (lf 17114816751) (lf 13690830876))) (node (node (node (lf 79791760605869320014209030) (lf 1008900882047959084) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1466419) (lf 11408900138) (lf 1466419) (lf 1466419)) (lf 6510321749) (lf 3375473)) (node (node (lf 927828394321764490) (lf 123158993305676) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1663171) (lf 1044926379994841126) (lf 1663171) (lf 1663171)) (lf 9003074085041038983332) (lf 138551552344176)) (node (node (lf 118757524668552) (lf 81372987424776) (lf 118757524668552) (lf 118757524668552)) (lf 8117504253868195217548) (lf 9224480056519836713138) (lf 900803495874592792)) (node (node (lf 57727649128485) (lf 1098955282677432332) (lf 57727649128485) (lf 57727649128485)) (lf 9003002018649834406084) (lf 3358995) (lf 774706004842872862)))) (node (node (node (node (lf 1138823) (lf 1134993975838375966) (lf 1138823) (lf 1138823)) (node (lf 8633913990596238000266) (lf 9932619796) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1728711) (lf 3506485)) (node (node (lf 7379454317793767399556) (lf 116560447045686) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1387172460663029780) (lf 134152364916786) (lf 1387172460663029780) (lf 1387172460663029780)) (lf 1843423) (lf 10939924496)) (node (node (lf 82814444134824463330082835) (lf 1135023662652325972) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 13893165191) (lf 97860696031280) (lf 13893165191) (lf 13893165191)) (lf 16040960235) (lf 9297933711458680799248)) (node (node (lf 10551960965571011592206) (lf 81373255860236) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 53331750412365) (lf 8523833403) (lf 756691601501437980))) (node (node (node (lf 11074084997) (lf 11275206696) (lf 11074084997) (lf 11074084997)) (node (lf 11611234445) (lf 801722100888240148) (lf 11611234445) (lf 11611234445)) (lf 14564368585) (lf 3490125)) (node (node (lf 42334217707533) (lf 116560715481146) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772715033) (lf 747687701318516772) (lf 31339772715033) (lf 31339772715033)) (lf 1990885) (lf 11543085091)) (node (node (lf 116558434312324) (lf 950349691261059092) (lf 116558434312324) (lf 116558434312324)) (node (lf 8560262142083443769480) (lf 1099008059235991600) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9298226494919463764140) (lf 927820695592353808)) (node (node (lf 88255274378863047984037892) (lf 130851279847436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 53331750363153) (lf 16980549869) (lf 1135001672419213340))) (node (node (node (lf 11208417415) (lf 7600977387255553949740) (lf 11208417415) (lf 11208417415)) (node (lf 7449436199) (lf 97867541135396) (lf 7449436199) (lf 7449436199)) (lf 1827037) (lf 3490139)) (node (node (lf 5301739535) (lf 116561655005256) (lf 5301739535) (lf 5301739535)) (node (lf 34638576148511) (lf 8707664933691781955620) (lf 34638576148511) (lf 34638576148511)) (lf 7315693637) (lf 112163273179212)) (node (node (lf 10330428896601853558792) (lf 116009885630506) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 130306155323595) (lf 1099008059235991614) (lf 130306155323595) (lf 130306155323595)) (lf 62129856913457) (lf 7379472332187444281368)) (node (node (lf 26940786663461) (lf 801717702841729036) (lf 26940786663461) (lf 26940786663461)) (lf 696403) (lf 2089185) (lf 14227767324))) (node (node (node (lf 110510650499207) (lf 1144008871808729132) (lf 110510650499207) (lf 110510650499207)) (node (lf 133602945163411) (lf 127554758180906) (lf 133602945163411) (lf 133602945163411)) (lf 6241820749) (lf 3449251)) (node (node (lf 9346855575561) (lf 138552156323916) (lf 9346855575561) (lf 9346855575561)) (node (lf 97926681115941660810297348) (lf 93462649503786) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577798375) (lf 17047249022)) (node (node (lf 1946378251) (lf 9127313416) (lf 1946378251) (lf 1946378251)) (lf 8707854109071898083468) (lf 8389566549) (lf 112160387203096)) (node (node (lf 57728186064937) (lf 8707800028486463782924) (lf 57728186064937) (lf 57728186064937)) (lf 9003002017000365523092) (lf 3490073) (lf 100066161770526)))) (node (node (node (node (lf 1204363) (lf 100066832859176) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 134150351650836) (lf 26941055131661) (lf 26941055131661)) (lf 2023623) (lf 3391803)) (node (node (lf 11476770955) (lf 123157516910646) (lf 11476770955) (lf 11476770955)) (node (lf 34638441930791) (lf 15838576696) (lf 34638441930791) (lf 34638441930791)) (lf 1843297) (lf 92369915805724)) (node (node (lf 12013756563) (lf 9372081013107238862932) (lf 12013756563) (lf 12013756563)) (node (lf 57729259970569) (lf 4161208368) (lf 57729259970569) (lf 57729259970569)) (lf 16846282987) (lf 7600896307069098344464)) (node (node (lf 86441664369572064459407374) (lf 6567707499954620760076) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 62127843434569) (lf 17114816747) (lf 10603446300))) (node (node (node (lf 13221601413) (lf 139649252048936) (lf 13221601413) (lf 13221601413)) (node (lf 15906218149) (lf 1098959680723877908) (lf 15906218149) (lf 15906218149)) (lf 14564270233) (lf 3457359)) (node (node (lf 95117487743109) (lf 1135009369001164858) (lf 95117487743109) (lf 95117487743109)) (node (lf 11585104751532957843482) (lf 6567806592340562624548) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1990887) (lf 837769597188259894)) (node (node (lf 3691241495) (lf 14966669354) (lf 3691241495) (lf 3691241495)) (node (lf 15772262603) (lf 1062947375842574386) (lf 15772262603) (lf 15772262603)) (lf 69826572574799) (lf 123154966773776)) (node (node (lf 1026915284316102818) (lf 6567779557548658819084) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 123709085573325) (lf 16980549869) (lf 100063074762780))) (node (node (node (lf 13745036271623) (lf 9298077842039919706156) (lf 13745036271623) (lf 13745036271623)) (node (lf 7449600015) (lf 127554355527716) (lf 7449600015) (lf 7449600015)) (lf 1810587) (lf 3440993)) (node (node (lf 87420906365063) (lf 13422690376) (lf 87420906365063) (lf 87420906365063)) (node (lf 69823216705567) (lf 1098968476816965668) (lf 69823216705567) (lf 69823216705567)) (lf 15638241477) (lf 14228414548)) (node (node (lf 10330573028832560988168) (lf 1044951123436044330) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 114912724033677) (lf 62129454063665) (lf 6863008534118911098904)) (node (node (lf 31339370061863) (lf 1062926485121531916) (lf 31339370061863) (lf 31339370061863)) (lf 1990867) (lf 3514795) (lf 917532))) (node (node (node (lf 110510650499205) (lf 7822257256844736544822) (lf 110510650499205) (lf 110510650499205)) (node (lf 1089973376418857106) (lf 458800) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 6241755165) (lf 3416479)) (node (node (lf 10035389073414974177288) (lf 116562057658446) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 117111478853765) (lf 801734195918815274) (lf 117111478853765) (lf 117111478853765)) (lf 16040911015) (lf 684626315713904656)) (node (node (lf 10671579275) (lf 130851011411976) (lf 10671579275) (lf 10671579275)) (lf 100949364644900102929465358) (lf 1135041812513980628) (lf 113259898847256)) (node (node (lf 128104447402149) (lf 9529851918) (lf 128104447402149) (lf 128104447402149)) (lf 974937) (lf 3440925) (lf 109961766567966)))) (node (node (node (node (lf 1597587) (lf 112161460944936) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 738671706507608084) (lf 59926403964941) (lf 59926403964941)) (lf 1777753) (lf 3547567)) (node (node (lf 13624270987) (lf 7822320309438543102010) (lf 13624270987) (lf 13624270987)) (node (lf 100617327796375) (lf 15838576702) (lf 100617327796375) (lf 100617327796375)) (lf 1585320401457348688) (lf 13087522846)) (node (node (lf 46731190542357) (lf 139653010145376) (lf 46731190542357) (lf 46731190542357)) (node (lf 99135754527527676485861384) (lf 134148203675696) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1941613) (lf 8265042144118633463824)) (node (node (lf 122056462221454) (lf 90169349013516) (lf 122056462221454) (lf 122056462221454)) (lf 62127843434513) (lf 9372081034555501134010) (lf 918826688060915740))) (node (node (node (lf 7231862348606289805445) (lf 100067101294636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288686631) (lf 9002812830075578630164) (lf 3288686631) (lf 3288686631)) (lf 761883) (lf 3391829)) (node (node (lf 918813498284261508) (lf 8265060189303468556360) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550758555) (lf 9002776810074652622884) (lf 12550758555) (lf 12550758555)) (lf 1925315) (lf 12482723875)) (node (node (lf 12282175639) (lf 1728574) (lf 12282175639) (lf 12282175639)) (node (lf 1679437) (lf 1044949469739221048) (lf 1679437) (lf 1679437)) (lf 1144045712696983758) (lf 139647641436176)) (node (node (lf 3691323431) (lf 9002749775282748817420) (lf 3691323431) (lf 3691323431)) (lf 123709085573265) (lf 14093884496544902398014) (lf 927851479636181020))) (node (node (node (lf 40134926016521) (lf 9298086849239174463532) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703081) (lf 11140464678) (lf 7583703081) (lf 7583703081)) (lf 1663131) (lf 3539297)) (node (node (lf 113810124955783) (lf 927853680941187148) (lf 113810124955783) (lf 113810124955783)) (node (lf 8523341855) (lf 91263223595046) (lf 8523341855) (lf 8523341855)) (lf 15906676901) (lf 15033172035)) (node (node (lf 972861642219094152) (lf 134154579509296) (lf 972861642219094152) (lf 972861642219094152)) (lf 121509793800333) (lf 16846332147) (lf 9297978751853001097240)) (node (node (lf 57728185999399) (lf 8707664920497642422284) (lf 57728185999399) (lf 57728185999399)) (lf 102762089264516544363790356) (lf 3375377) (lf 7600815249972386922526))) (node (node (node (lf 110511187435657) (lf 8265060179407863906358) (lf 110511187435657) (lf 110511187435657)) (node (lf 3422855189) (lf 15570108464) (lf 3422855189) (lf 3422855189)) (lf 14832804045) (lf 3539325)) (node (node (lf 79724190736521) (lf 138552290541646) (lf 79724190736521) (lf 79724190736521)) (node (lf 8412634141899923931268) (lf 1062942977796014122) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129453998121) (lf 9663905808)) (node (node (lf 837756402512576650) (lf 8560027915313891016712) (lf 837756402512576650) (lf 837756402512576650)) (lf 131405532717255) (lf 16577880247) (lf 116558433779736)) (node (node (lf 127554691580068) (lf 134149948997646) (lf 127554691580068) (lf 127554691580068)) (lf 581655) (lf 3359007) (lf 113260301500446))))))
set_option maxRecDepth 524288 in
private def p19670 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xedc1b24c75891a04cc0c84c738236305a313c66f0c4d31c6610814e98df197c60885fd8c3e17f2636c6530d031a0c3408bf38b1e0b542458bf298d7163c24582d10afa16fa5f2c57d18ca314430bcbe50c2d31a6236858f18cf05c416b8bfd97fa0fe41fb8b7498cb163c1688c3898c702b44d54c518b1e122c6284c61817200821efc3cf07bd317e0568186863b0c1418e4c4d88ee31325f0c12317c1317609181848bab0a0c0c24003800619442ea4c5b88da05ac613c48d184d2e1e0d48b8698b304cc0a94c57823606125b1c48d05ba2d8a61ec48d1879042e21b807f021a042c04980c5006e00cc1958c558832057a5ccc5f50bc1191632e86448bcb187c2f246318d0618c23a7c05b00be1d3a0acc1a91731053e0ac83f9029d314e225843d03090f9e1e983e6979b02b41c980f896f30f4c5e646698cd619a20f9cae303e62de2606c479023a30c4606815296eb122c5ba4c5185aa16fa627c1711861105e20c841705493136056818285470cd423142a18542106c1514c4b8bf6197433e4b7596ea06425ffc13f086205825fbc49517ed113e22b844f17fd312603f8504988f01cc0358020853b0a74308c2b50c22311633b86169887112c5fc4c418d1218de3358636987f01744c34c1f891a0b7460f4c3d85b22d8a61dc0ad135930e61348b70986f122c16f8bf282a30a240a84499884e0eb424c4c3587ae118a619c58b17f130c608e818497c701740a84bd182d6162c16b818517a22f8a617c18517a21a025b4c49516d130b624a8c2b0086067a615c49518022f3c0ba8020983f162c60f8b629853109c1d7849a882b105420d8b6897eb11b45fa4bbf87a62efa613cbf50266197c0c886078c3e181a612c47d078a1292611c46d08522fd40a98c218cae17b633785ec983f2dcc5fc46758cee19d42d44c03890e05cc24d86530d0604cc1698c02980b30142ff4c1d86fa150a60dc0330252005c0624c19892616642e443eb87a611fc1f54c1787a60faa1f3c2f107cd3056269852a98270f4c1f3465b8cba196a608c1710309303e0c28c0d8bea17aa5bbc16b02662f540c8408f96ee054a046c08d000a023a605c48d019606525f0c3cf17c130262c685a6980f0ab414e4bfd89162ff2602c6830ca52f8e2458be2980717fc0c84c01892a2ffe0a3819a97fb1274329868317c717fc3408be2833305dc06981988c27187c3094bfb8d061a025fcc48b0afa0b742df4bf7828e2da25fac42909392fce29c85c097e305cc2c6848d026e09a416782b50c2e19dc300819097df19dc33a4bed8cf219041f0463f8c8a197433e85a6863f0c7c312c63f0cee18925f5c63916cd1906337864097d30f3c21083e10a062d9a5f3c67517cb19dc3424be3832210042df4be187c2190433785f7030918e631c867497bf15a42d346058cba18125eecb7f030917d633b85f497b704fc5ecc58305492f5e2c585a697ab06145e9c5ff17a31a0c2f94531891e14c25e7c177033506be01481ae979b11fc17883e889f7025c5c344f989f613e420e4277897a130408b8276979700cc06245ef8cba17ba5e4c4d30a112e4626a8508818f145404b8233041d030e0618007018d146e27b851b1722072a5e3c51504152f0e0d58bc2978b13842b94bc3822a2e3a5e0c1ab04ed2efe23d83ea977b0274106435386a60d8c2314bbb806604a25dcc30d00412ede17083dd05dd2ed6217841c87cb00ec1f2812c9767143c2954bb182fa05ec0104baf89be14aa5adc035037b06940de45f1834a2d6a2ecc5d90be10c0e1718302975b014420e41b5834a00d411a81b49757012c0e44ba98b6215da5d3c1a5007a13940dd44f589da1422026c2e5009a0e0c27a8310974b14442898462974705241534ba1845206945d084ad095e0aec13b8017041d2e860d281bd000e002415d8277097a083a5cfc5b30a5d2e762d885729737069427181b6973314541064b9785c600f427282fe972b0b8c01e84e506012e4e0d284d9036d2e46007820c86df1034153436986de114c1b44b8f8ac209da5c6c1a503692e2e0d2803d09ca06e25c4c51d0146083a5c3c51b041914c623d842d094914b629684ad0a61237e2ef88bd8d0617fa074c4d70a0d039e073800f01d11c964068739019a23ea38ec71d11be1c941d1838d0e5d1c7645e87250e420e4438e48bd917a23041c988c6917b0eac1cf88bc91bf0ec41d2839911bd1c963928729072e1c6a5c2c81509fe21325c1c20303fa1364283450d891e10cc1e384a48a171434255850a92ff123c1e9842d0839155e0ed81cf12fd155628d85428aa315442ab85551685154658d855116392e062ce859b098d14660bb80208a2f146428b84628a0b10dc0b245038caa19dc31f44a78a0a129c2814b7f8bea18e633b8654840306940d382008baf175c31c43fb88020fec2df4b7d8612123c1dd838696f716642b2827696f326044c381df1311151e28d82108a8b151c25a854496ef17fc34185e896eb16fc5b9c6050cba1a2a5b8c1710569059e28e846282bb059c206815c96df0afc050820e96db05040ba81a096d713542834b6982f2066a147c269051d2d9e243842108ce12725b2c19b02ea04a25b1c13703212d8623483a9068d2d7e24383b30852128204cc4290931025604a809908c52d7626084ad16b700e40de4b59822a09d25abc1a3035d) (ReplayFast.packedGroup 6 0x190433c8c089aa7085411089cc9aa300e463ac4e30379023e099808f18e913c627884ef08390c7e1d1831e9a9f1dfc21489068473137c11c81bc9a9b0bac1ef46458c8a2f5a5a4c52705d62d226a5c0070419184e11981588bdf184c34641538bde054a4c6c17108f2061a4b2c98d12ca03d44fb4d498766127a6a3c083027e14126a2c2ad1819121e08e84869a5704746954d158b160b5c6468be70b7d2d5e09b8d14825f17ec30c412b825e0024095460999b20de2001c0030c122d5a279c4f30395350e2fa8c7c9a83188c2f94c9396c6181434582dd0afa324a69fc5cf10e534f608e8d3b855a121a254c003095134e616388489a6f00d405e4d35813a008229ac58b17d912a629a84a88bff17fc3294baf8a2a2eba699c5f5030934c663e8d2f96fe2fd2696ccb706f134ae15681529a53025c1064d279886194a425c3a9075e212a692c2e708c5348e068818e9a43197c2f280fa98170b7c6054d1f88ce126a68ecc0516cd346e5b985c29a33098406580fa9a2f15bc6044d1585b2302a28ec2cf02e6194c45e8c8e81471474051820c9a270b4c0c94d1182e60b5c2c78bfc99a7033466983769a1f033407b4d0d819a063a685c17305a631d23d4c5210f51026602d80988c17187430540dd82ee03740d04b6382d62d8a684ccd10192067a683c16b03213416188841c9a0717cc45e863106eb0dd40c74bcd979a15341a44b6b89aa2dac680c4b70ae533fe15a861b0cfd33f66778cfb96fe127267cc093017933de09f816499eb0c241c24cf38caa32662fa8bef193133c6223834899df05ac0c24ced8cb6127a675c3330c4533a620d816099cf0c146154ce5980a126a671c07d02b9338603e816499bf09b42b34c558812315266ec57d19350c0e272830299b7106c0b24cd98c6e196266bc13b02c90dd61ff837499ab0b3c0b98c8e99a711240c74cd197f618c42c585370b7a0ff41bc4ccf808e07fa666c6370d12170a18fc2eb08de0c7c1ef45e7891604d42be85e70d1616f2665c373188216f2664c6830409331e23881210ade0f825ecc14717b1331622e836c998700c40434cc1814e0db265fc5830b9132f631685f89977021c65cc011025132de31b8602996b162c2de4cb3806602f2658c4470b79310e45e8bfb18862d8a657c017025132b604e8b8698e715a463943818a2e0e0419e4cab86720d9a654c03105f9329e13080fa8cef136c2954149829219da652c2df18b5328e099816b031d328632988bd031d327e17583df068a18b4321466d86f231042e0462588de0bac31283de8baf14ec2acc3730ab2175c3364c9d8282008264dc58b0b7d326662985a6992f14842ad42ff89c20bfa64ac0c9060a0de22bcc53b06f115d62bc84af0ae9324e29c85c29923152c1b94c8d88f230225d1c1c11745320604b80c4986300f4616c4e5037930ae1998372985317d43254c2388da3232601c03b05fd2fa619a838697c314e416d85c297a314dc1b94bc78b1630da5bbc30906512d9608d83ea81330abc04c4683805a00c41f4467782860082338c431190119be2398be08cd7051c6154661828e30b232ec47917a1121e2438c22891b12345bb4651892a2d92327c429180519362338be88c9711e46184649890e30a20d7c4d1035d187e23c8bd68aaf06a45e3451b8352146a250c1d90aad064e246819285db121c25042e185c20bb2177c2e105dd0dd6244837487c30f3c1f0449f890e127a2dfc48b0b7d065e2468196831f12340c74195891a06522e0c48b0b8116f624585bc8b8b122c2e2437b89120dea1bcc48906f10dce244837286ef12241bb461b8c3e186a226c65d0899179e32e85e68bf719742fd46218ce21882316c66b0c59178e33585e28c8f19bc323460d8cde1832315c6770c55188e3418648821f1a0c08746158d06185230ec61d0c45176e32885da89531984254444d8c9e1132324c64d0899100e32584028c8f191c20145e78c92100a087c5e7021d12662438498973b13545ce4c8f826e06462468190991b10a424dc48709350f9e217847f07cd322e09d819a8b87122c2e14c25891e30925e7c495179d2ef60d48bbc9757069c5d544fb835213ea5c7c1ab171d322627b855496f706ac5bd45478352151a0ddc1a503750c0617183008acf0f5c2b34b6f83522dba08cc3d9023106de0d281b6837306940dc41cb834e072a104c1a90411129624784a48393069c0e441c7834e071a0e2c1a703890fbe1e983ee87d30f4c1f443ed87a60fb219ec2e706790bf617182fc85ff0b8c17f438789220e1a188c2e5062108460d48210841706a4105420f8352083a106c1a904190e162488384871312441c445c98926172213ac1ab04e909c60d5827084e706ac1394b5983562d620cfc495033d066e24a819a833b12540ce4c7f886631fa063c1a9018d2e260d48b8896db12545b64c878272057a0d0c49503410c2e185841c813304d4214848702ae308404c4c85896e1422641c49106121072640c16102ca04946234199892a06624afc3dd12bd2fb62b78bec98ff123c23e83c1094931f623c8c1098f315bc63c4c7b82d6307a317c67d0cba18ba5f6c3cf08f22fb2322c6450cf92fb62d3812317d91896312831897eb121c5fa40d381a6035c01045ff8d0617fc61e4c7988f22f82607c13b16d11276243849c829f303c0a74c7788fa)) (q (ReplayFast.packedGroup 6 0x12b425e85729c2f382c6bf4e15952e25d6509814d12e92cae0f18b2a968b2c745a1854f1689384e13c8a3c9c23101c2314e0f8ac237ea706c4db09ba0fba705c4af097a14a2704c4df0379381e29385a49c0b138c0dd4ccf999e0812701c639181138062ba8a4286df102c1b74ccf999e021a6ffc4ab039537f606d819c9bf7138c2b94df987421c8262cc207056d308662c8c211ae937de22581929beb1a0c0af4df38a7635926f8c005000e0382678c5a9087a33c26f7cbc1055137b610784ad0379377e17283d50839321e05980b700412c9e2188125190d2b7656e8b27044608545844b27965e087457a4b0793b20f744ca4af195e2089410b8b0695e32c9c10f8af0823304e408c4dcf880a104c0b04ce9881633a26d7c99b1322088c4ca4069842e36ba033cc4505690006033800100d136f609f8ce09a9b10cc1dd84a48fcf148429387e695530efc2528409081a0e1c22f81a088df11bc6a645518aa22aa26afc4751abd317e23b8c5e9a5704d4695431f88460c7a677c4d509e92f862be8be087a311b4677410f87a2043a115c0970455331e04e8208835f109466341a3834606ba2b1c563097a12dc2a185650b912ed62168dce88cf04fc6de43818246119a190c2b50c32311430286851bbd0c461e98bb4813f118c04f83808093012419083109bd731e42258bec8b2705e424a85930906118a6e9c1790341329e02e8ca688cf119c2108cfc8d6b0ef46e946ad8d5a1ad436985250dcd1b3e25c84b10a1118fe2b7863e8d5b1b3c29085270d591b3e36785230d5537a65f78bd698ef0b8c1738c769bcf10b423d8c1295d30b9c25f82e509720efc574432985c60b9425c84b108660f1c194832b010214226f2c2eb0a4e27b26f1c3c31ba5324617184c3096210c42b98c1295d315041c24a21943a290c13c8a20894313fc57441eb8a820e220f2c1eb1922128455981e51309378619685049bbf05cc6eec2d71bb716fc6ecc4010321375e6ea8aff04462bb26eac215043a2c72312c5830c49374e17182e500fe10dc1954dd193a2279410c89c4992307ac4c48ac703a62b8a312c13f08390cee6118b7f189d035606a833b070d0f7e182847708560bac08f83df0c4a18f43188c90992f0eac64b4dcf88f60fa26e6c0ab015a1f926e5c005025116ae1318dca8b4b169421e85aa9b97148c2ad4bfd82d62ff26e4c49f180a064a0dcc2090416001c0dc4613812e184a042c047010906e625681b8926f24dc49a4939812e082249bc939042a24da4a2c935128a088c49c4ccd8666162c6664dc789ee071a6e2c04b03891f2e29e85390f95356e02381c89a3f011c0e240638082018a5a0cb410b812ff62c58bfc98cf11e42c68c6696a313dc0e44b31813a151a585c16b08da060a582c4211a3d094e27b8baa849309245928af504a62cc214dc1231ab509261248b5104862c12124c24104922c2a14cc29b08020a6260ec50f09ee30726e1c61d0bb9370621a8c249b7f14ec1cd83769b7b10d40b04dbb884e235a049c02b01fe024a6dcc28504f62b026dbcdb7050a09ec5674db795aa09fc5994d0f8726343a6dac427072a126a04dc113013600826c1c4271b0536860258d869b0b051c0cf4ccd873614dc5a085bd07ee0ff424d8cd906e52d06344868b0c6e196c1b983f509352cfe29b8bd10afa3332555c43100e6049c0af4aa996822c642a98b3e93032aac5418553155108ae1158035018925ee156889692f3361432c41eb83d6079c0ed81f112f107ae4bd81eb03aa26024bdcda112f52ba616681bf15d12e165c2886a9b6700b40454db18bca197a6d7c225160536b610a8219042e2b34599823913b536ae04a8cb29b532dfc0c34da797ba127256ecabf15ba08645654da5937e2b741128aca9b47096c577407180f201c40104da183c22aba697cd2f189d367e3de82690f713676548827914a535b66b687ee966b22cc134889695a3005c0964a39812a35e405e4a1d94722cd4568828914392cd61438285147d28e659a8a3905162b326cdcd9b136e08544e74d9b8436085c5604ab793862bac1108ab69b33036c2a14d9789be06da0c5c0330259062623b80b1031106060c0843f0315161e27785869b2b0ddc21d849a9b2711a424d4d9188d20e9c24d4037806e024e04980be9b1f00e41f74d8d807200f41f44d8b897212fc2a14d898966002c26281290ae6305a6c3c1cb0b0213dc2e44d279a4e12726c2c6690ab5360e235849a9b0314e459144e1885a11ec6bd856116b213826bfc4db0ae5346e6098d1b182d35f623f83ee89c315cc27083e89af7305c60981151a3700ec0944b6385ba346c5b14b79885e2de26bcc033006e0fa2069c14101a614660a0819f033a051428c4239806a08e26bbc09301c935d6214849c9a3b05e40ce432d881a10641964c8f9a3a323a6b9c30f01b20e1a6b8c223157505060ba8141033535be2b7864c9adb09a43fa460b8c160b826b5c14116d1121e09984868ecb0b3451d475f8ebe09a43b24d698caa2fd26b3c38f1acb0ccc1bb4c9f8196098407c4c9d828a32725e8c3a306660c145e84c9187460ccc6488c9e931f02b44c74d638a7a27f26b0c53b11f1357e290858d0b510cf619e84629abb34b40cb4d5b8ade2912226c44d0cf9356629083330ab118fe31f83e09aaf276410d8af49aab1094238856f198e) (q (ReplayFast.packedGroup 6 0x302294c011002e03921dec529179107960f2807f0a0a057409c83bd016e04b2337c5371d1918ee0b58ca1093d186e2fa83d08c1f15bc33744bb834a069c0fe41e58c1e01fc0d281a7097612cc0fe850903ca1a9a307ce3b00fe183c25c84bf0d6a336c1648c9108aa174c2a185c88c1f01fc59383bd190e04f462443bd859201fc08683bd078e0e2c08280c91c7e14140ae8cb1026204fc08d82c50c36183c440889710f611a416987b08c1f0b6431d88ff0fb623bc490816b0c1d18ee31d88b30f7a11ac6e4463b8b1a05cc74986010bea311415a8b3507a2367a30dc7ef0ff61ffc4088797101a1fd46b68df30b1a05c416682b50c3618ea3d8c7b102d63724443887f0c1e22523d8c7b50f661edc3d881730c1d37260b58dc89b6336c407c4bdf97be2efa52bcdd914ad370e26583170002370c1704ae184be2b8274fcb7f18f93a7633e865b16093a6e0b28161008600b404d4e43834a390c0dd4e99805e13640dd4e9799c601f42f881fc9d2b0f641e9812c983b0d9c1b68c1d0b92174a674c4c3001a2f040968ce9054937d621881271be93a4e0b98137059e065a108c09d04213a460218087000e03926c3cd871b4205140d04e8f8cfe169a463c39d118d3a363188bfb06ed39662f9867318fa323408d8e589d172e1c00781c8808f011c0fa808a95a72b0c56981db1561295e5268a5103de295a728c2b10ea1287e50f828315ad37666ec81e703c62a526ecca7f03d229da682c4f91a0933ae08e848c996304ec28243758c6222f41ba4b77876a2dda653c4690752127a554c48908d233aa2bbc113025110fe1e983d70aed0e1e1d88ca686ef0de41bb83fd19610dee06d8aa908a6115c1c38419034106561ce8cd30ca610fc7284193832a064c1ff84010892112c1bd8c410b892f361998393019a11dc056816b031e376430086030c56178c5e64e898276067a743c31705c13a166768be08cdf05c4337407b827e141403d86609d0711b424e4d95818630ea669c631117a334a1fac6031b2a18dc1fa83789ca3127c176843b1ca13a06235849e9cfb11ac7384df3872237ca08cc17b0231337e2bf8cde88df108c2374a3987a628e26c4c01d1b11351609a8d4487bf0e441ef48c787660ebc4634e0388d6380c71c43fb85be0fea739c46b1ce537760b98bfb117a163c6ee4df78ade22ba5bac13716e90fee45e8df707f539461fc8dd89bef032c6fb443f887e127a6ecc0cd1ca20dda605cc431cf9170e45e8bfb0b82170c2258dd887f72fec45e82df07f6302a73fc56f068939f6329849e96af2d5c73dcc05093d39e626c85f09c8331d472081bc82af11246df415182a2055a73bc3d907ae09d204cc3b301312dd62be8b74984310a46104ced99da1a2a692c3d51a4939d61d982ec86d30db41b483350795046613581189ce718e42d44e718b1a124629185a8854712441514e6f85f60fa2736c6210cc5334e0668cd307fe0de2613c2d3184d344e0b98d129cd70cd41da8cf4986b131c5c08c349c5b0ccc1bac0cd06e9365630188bd0c6e194c6ca4d138196344a67ec46d19f917fe2ff849a99f738b43424b0b88da33ec5854cdb8816336a734c2d318b5191e04a80c488870e8c5e8853706660c1431a8ccb0886191a733cc1707de10bc5cb4e2d988a0ada100ce2d0401399608a8e63807204b2730c2271501397e27283009cbb00e45c6403f886e049c01f4e558b060f6408981151906395272dc16b030d0aa60d581a7055139662b48bbe9c7f0f0c71f4e5785be064a72ac58318320aa464482c29ca7137426d8c129ca318ec303818e9c9b0e5c18280d11c99393e23c85271c8e312c2d44be987722fa2462c56907d912d625a852a872b23141d6839511e92316466839b11892dbe28a8b6e8c7f11c431f4e4d85a614ec6ae4e4b8a3e374410f822515d9036623880d8984f11ac6134c2188d63082724c3c50a61391e23b80b1030d0c3e18781929c8b05cc1904e4389620082720c2f907dd38c619a83b906d533c6718865490df1484437483d8a4e148441e45a38156061a1a2c5230b4905261a281490b4500fe17b86831af2363401f4ce78a4211e405683ab030e32f62fc85fd0c5a19fc678438d871a339a1a3c333197a0d1a71fc0bb021938f61db84a49c770f1c2984e3988d612725e2c3e9178a305a71bc4750b52111c1a24e279896061a33dc6690cf5340e06683331a06061a3b3ce190a85190e3ba8ce70ecd16fe31e864317f618b471385be861716141854e358b063062719c52513590d2e0a4834a977f10b45df430988660c241dd832a97730b945dc4e3197de169265bc5df01f5237e08d8bb4861f237c07c414985d215a46f340d9824218fa029c053004101b62c085c880a705240e0806d01b20c3c029460f872203440cb8cb71be5054e0a9860e9c5f12cc26285729a0304341be8104968712ac6804b2b8962130c2b94529895614a256dcadb16562d0a716c4b30976141a0f5c4b905ca12fc17381ea9c5712cc25d85089c5312cc25d81a7034a141c0ff4e27888e0d1a712c04301c1388e15382a10afe2f02181c03d0605388610884ad096a142270fc03903750c9e193850a9c3b04545e04311972e379a027c1c5038e013c27c42ff885a2efc17f8bb4861b0c34188420f8a2a083a294c4b50a5121be293886e9c37102c20682a49c33) (ReplayFast.packedGroup 6 0x212c38483a10e0d06460b583d117a60642266cb7f18bd132e2be858f18ca185c2e2416782ce0b0a264c9871306073c4be44a7896e16145e082a486bf00b465d431588da05ac2ff430f84c202b4187423f962e08fc57241e795ce079c56f42ef8396080a170c18f0ca60a7e1fc849a853b0b4c0e3429980760bf2126c0c310ae1ebc3a9870f023a263a122c4291a55071e23c8cea82ff184414c415b838e37140e284b9000a1462081c01b003e05fc69240ff8e9e25ca070c05b029d023e2178c13182e0bdc328408199a632da020c16b02663032013c16b011d008e1fb829c800301040008219149a008c000803d043229ea011c0010432010452680230002086453f8001043e147c346821314b9008e1748001043e0864020821300460c4c18b8315004e293401c8d51134625ac53e8103018602f41ad800f002e021c096815b1825018e2188c12804f000410c8a090082000401382191499009e00082190a3e2a0c542828914ed008e000821f043201040118a4d036a268a011c0010082008c012821f043229344b581f5004e093452f40238002087c10c80410426008c2748a4d1346297c01a81f518ea29dc542828904fa2d6c5048a75095e04545ac829f025a04a42188164804707342678001043e08640208213004629344d18027006a25ac63a8a85099214041228a088047133c000824d0046198c33286210bb60b8419f81cd000208640208a4d14be03840fa80ed00c625aa011c1cd0045009e1098a4d134627dc01780fe8047133c280400194d20104525851f042600045418a73171a00e41448a068003010452582ef14da133c0008313039a147c1098b8b14ce1a3401a8c7514e62d6c26c8a6f0aa6129c3318621004e281c01189690102020c61b83e70255009e0138bb685df0104525803d807a084c61642458cc6188401140018082292c28f821317161a3401a8b8d04260104525851f17161a3401a8a6718ea29cc266824512d2073400085f109b213945378a6d062e154c7368023804a0c5c17784cb07b60cfc09680171795000610980411496147c5c5868d006a09144b48a07000229b45cb8e5f06be3902000c023039a084c0208a4b0a3e2e2c346803513ea18742ee8a69029a000418b8a6f14bb13645ad49f58046084c0208a4b0a3e2e2c346803518ea29cc2668bb7062e29bc26c81bc848b0104525851f042600bc5c58a670d1a2e7c0fa8a5d048a27d407fc0ff19f12e7e1098065805e2e32020c223043a299a000c065000201040768cf913e92a0e10984e316b61d065c5868c8deb0af413b46f18dea02bc05886f08deb1bd405587408f872a0c05580af0f8d16e672b80e1134216e401787c3042e25a407a8a838e5602c437f47c39cae03844d087c3186d268654189a1042a267a541c221042e292a3e1c9a109be084c5cf850f048626ba2dccc3704263822070ce57186e084c53389a30436293475780e1007a3822070c2130436293426f85f1141216e42978e19150a143c5418a7b07ba1f0c10d8a4d0426137c2f885b907da103470482cb16d2001c002825501c139b673684a69d5f268c10d8a4d09be084c75785738b6e15cc25e852e9d5f084c26f85f1141238245428d8f007a29ec1ee87c38e6602ac05787c281c303844fb4e578426030a61bc2131716030c3464b8b9716089410f8a66971729c410b8a808d1b268c4d682191341181e5c583ec8c0711b40b880ab1b52127a1bbc6070d1a180c31b80cd0a6e0dda5b9ce5716e630da0e9ca5f149a074c4b5462f8c5e11ba6c7c03d1b1d158e2b18bc09d5b30042308cbe993b327420e4eab8b060a9a754c3fb0bbe34621ccc07d02090de6182839906f119b629e866c8c5f18f4316c6310719111e31785a8869717e42fe862d0cfe16a42d284470695343e0bc8462830702b435385df1a1d047e239811f03053a461db8e909caf032c72b4ea78236313259fc2d50d0a311459f4db19b62127a681c16b015a0e4c6814ea59a262f4c4c6489588d20e3c44a4e8785e62de401f857685e7117c22b83c305e602e41b34e1f86fa1512443c13b110d371e2718e1e864710741918164835706ac0d382a08997132c743406d838e371c0364ea388fe0bc41b24ea185be30dc5b98d069d27020c2824c7198e2127271fc279167537de6fb88b88033004c00c80e49c7b06ac0d482c29c5b0f5c5e04dd9902215bc40240ef934603bc4b54625892618926e9cdd314992ad610f8ab4896b12ac25a4dd394ce086c4d14dc9924215bc4864d9f886a36f26c9c0db1b09120e0618483012935761828399019a357262ec47318b9039e1c180e68993008c264831707ba0bbc73685009adb04ec6e94c2b8c622fec61583fd0b792186293852110c134c623e8e3c996311e42484cab97e6321e5f38d5e964f18545934c598c72364a190c58f02e60b5c1904c2782e6309a5dcc11d1a612d0616987b4967f05c462c4b278b1a3162554c58d16e1225629e83331681221e21a87b78f6e3a2243fc05103911ede74d819a8f6b163467f85a68f6714e42e147b188f61a0c17f46b5871e364c55486528603135c180467585ba2cfa319c52108f2162c5e886750c651a9e31888bd02d638b21a3c477177e379c08d82e9068e06021bdc3bf06f500fe03f843708fe0bc45bc83c3007e0cac0928bb9016a32aa060c01b001a)))) (q (q (ReplayFast.packedGroup 6 0x12c4372852b1b1614ec291825b1659047e194869505c2038c36a869b023e1b84236839d05c9047e0b582e305ce0f1423e8367014e047c2f988bd05c9047e171811f0db2237c0c0439d917a194c6ba433b98521952170c2e106621b141948c0f0d3d0ca636a83310d8a0ca425f801b097200540c680eb0dca150c4204329819203446b6869e85c31b54368833301c60cc4362869505c21b841c7869b1846194c45e863105ca1a7c19480c91a390ca66df86e485cb04cc0b58d2285c31a6c37286950da20ca436583df09d21b62071c0150036039436a83310d8a1a4417082e51a3a1a7c07185cf0ddd038e2dd869b02d6038c34a81330d220b8436a84bf09721b9429f839f179a14dc3088a0107821b42172c0c9019a0b92170c01b002a039419886c505c20b9668e869e85c31a4407186950dc21b541ce80cd02661a6c0b58ca11845038e19886c50daa0cec071869f0dc21a6c2368691073a033431d86910d360b8429981370d7a38d429e86ee85c311b40b5839d019a0fd466982e081c71a4419d869f002a006c07182e487830f0436542e58daa033425f84b905ca1bbc2a48d6285cb10d417184c307aa0b9425885cb0c4a1a6c37587070d7a05ac23c86d90ae230f44fd89ff0c020f74699433b86621b1409d8179003600543a943318daa12fc25c83310dca167c34f85cd0dde14fc2c78537079e1b841cd86b50d220cec34a869b154a11b41e5849f0e9e10dc32986bd0d522fec2bd85bc86770e6c2e686ef0a6e163c5af86530c622fec2de83fd06e61a6c21d833a8d6b1b5437283cf0dc20e6c198859f0d3e173437785370d6a1a5421482ed0ca62fec7468c6b0192361435e46b58dca0f3c37083310b9a1bbc2c786d50d3611b45f982d5112a1a2c368865b1bc636d4365459f8d360cc41e786e118d2173437743cf8ba20cc637286eb0d3611e40b886d5079e0cc4383883b0dc21b446af83770cfa0fc432d8d9086630f3c34d86eb0daa1a54198859f0dc10cc60b8858d05c610a45fa86550d6a1b4423f83308b3f0b8c42543cf8dd6163436c83cf0e161a521e7c6d50dd61a6c0b884790db20f3c1bb86d1109e1b8423e848f056612fc261801b002a37042e7859f02060394744484f8dd61b642c6884d88422fb2198cbf506621952425cbb51bce211e08d856909110cc623c82e305ce17d45f78187066216a2422cbe70b511ad65f785f508da05c42c6898d0d6a16a41a18940908314ec4fe483d82763122244c47918fa17f433f8c08871b364466c838c86ef1634244833306ed20ee23f8c908fd70f5417284310c491f9e5da8d511bcd1ebe0b98e4c8ea703940d046ab8d56287413e8281143d198e3318ac51576085c4dd474f99da31aa388cce51a0d1c3e1428a868b83163c29b85c08e17109406c4709801a007c09684668e0f11ec64846ab943a288413d827f15ad07ee0fd8e988d5312540a38dde8d4f108c63c468d85be2ff2332c0b900ee0432331c6630442086c577466393a608544e346519af233e2310c4811825185e16382c50a59092e5fa811d19e508fe11f824b04822b7a304c46b1d3a345a301c3b30c0503c607889628bff27444dc8215138917be156811d141913ce6db8a40899b12f413a44cb83fa13cc10241cb83962e0a232c1351a790dc629d8db5060a1822168c2d10afa0dc4635430f87560c3a0e8c1d11635114e2c78e44878f17444384391800e06f21b8c5ef026a09a4603426d8afe09b415243318a3e3302126c4cd194d060e0568ca716fe0602040c24d109a1eb463f810b01861744296808103060cc42e78858866302b44d685cf10de21d20c1c5cf0e210206085870d18fe042c06185d101020cc4607818306e21aac3548853108a01ec29b883b05a2132a1b8c3710b7611dc056833312560e4429b8545135d0e46245886d108e162c0b88d411319060e63f85d1066204ec2968183015a26b41c88d4d08ae066a1c8c85b0a42217a0c1cc7f10a60f1c427408198fe042c06185d1086a05ac2ff813f1a8e119c0b28815023601540408617077635341c8845108a611942c58c8319ea15ec2998c2f0b79020604088530726060a040c0cd0a6e09941cf80808c2f14b4427862110b517fe63f86171082215c4368391026e2f342ff439190da1c3c1c888568c43188442f444d9b3a2a221e3cc7f0ba214b41dd8d4d08ae215405683ab13de148464587ea86ef11346af410b98fe0f1c08541938a6e0ddc066819287230eac631424d909a21ac2e888710ca21eb412685cf10e614842e88c7f0a5a0e44331837b10b90e4629085d118fe14b42e78371072214dc33183c70a8a2d52331c0c318761c32328cc7f10a909363d6824d0ea118862908500849b34fc2e8824d0fd221c42c581330c423a84385462182d638ec431861d884a31e2126c5d118fe0934198461782d6307c41d852d107a1402198c0ed01861fac6e687e50a5a1f9c4d6424d81da174463f816b0662215c126811b0256313423d85310be635341c586a710bd0cc60b5813318fe03b4061848b08f2162c42a80ad18be340c49585f30bfa188c45e867f0662063c2d480c90a422df442d4611860a14dc0668d2d1a1917fe1dd885e8bbb10ac5f14299853232a40ae45db9992333a2e2cd8d18e914665d68d048a0303b46ca430f82d6032c18744e9803e003409482fe899f) (ReplayFast.packedGroup 6 0x3a0c46788e3001219541d685f505da061c28f80a709720c041b646499132116421886488e1f0e9c62c8d5e8def39c459386728c9305c42ab890c8c0f20245f8889683f711e424f81fb0ca916be303849e8aaf108463c41c383860a9a272c007195d0c466fd831089af11e462f8521015a32f2204c4090b3222d2228c1351a7510260f780d9081216642e788b28813166423084090ec604745fa86550cae17d42f683d1048a1fd4600887a881316542c8859908c21154645840908f216242d385a90ad237dc29087f50862228c0b581fb07ce195424c88a0881319f42fd87f507020f44457811b060503662cc87bd08c2114464580d903de1ee41c2cbf10f2d036606c87430b9e07bc22e84590b8e102421b843109ae1f4c1c286090f9d0e161c583ad07360e143df44d78b0604fc152826708b210c42308c0103de173c2c887950fa237240b9846b168111662ca8599027e2f6c70e816088a31d0c06cc0d90b9e1f4a06cc0d9055a1ee42cc87bd085207bc2308e390ca622f46858c010f2d036623080d9180216643de81ef02a7309c3cb40d983de16643de80d9085216542c8846108aa1ee409a8bf10f2e11442b4819b081a2f1408d8153051d11460a5840588c211540cd8141081a346a06cc42903de162406c87ce83df07bc2308451191610142c88458880b16442028810887f135c26a8c12880b11442ca85910b3211542728583027e0a941338e1d060622e42c884051d06194c30a8589087d13962c8859909ca17cc2fa88bd0caa3a0c1fc8d0711720b3c44d44e58b2211542ca84e4862b109c1d6831489cb05ac1e88c5d02360c0c48944598b9e2472228c4510b9e164448e85910b3211b46b485f5189e22e2228c5910f1510fe1698b70881f048c3b244058842244a1ecc46d1a5d0f5e169830e86d704fc624434388da1922197c30509fe3562097cc7d025e2aa2192c42d17890c0e2188bc4846315bc44741fb88f2162422a85f517de061463985a683ef04cc3d741ef8b221f6a0f6c3d91c5906ee1188556836707fc0e7881482c7143c0a6c4db0b5e14aa014c1f51ab500960148947004a07ec0dd8029128e255c4a9894f03de058c496814d12aa116422884df12b20db41128343103e06cc42a41bb8052251c01281ed12b6254c01781bb03ea1d4c13e895083db0f5c1e984e31751058e0148947004a00bc11a8c7512b60c5c498828912a50536014894709ca1c441e98029128e2e54012832506061164228836b046e30c2012c9530052251c3878931004a24b401a823518ea0a244ad402583ee255c4948029128e1c3c498814d080a104c0b1894f07a6103c07a802506062e54618832f046e0f0c4ac85530ded00964a7892901ea07dc4ab8029128e1c3c498814d03da2554012834312b20a2421f895a83ef24a401489470e1e24c40a684050826058c4a781ed0e9e1ec40fb892d0052251c22c845117262e9c11b895506da25641a1874a8f631d4c13d89508ea70f5c1ec841108260a9c13a474f8052251c26c8711806a08d40de470f87a60f6473143e589ae0caa014c02912a507a62b7886280530a14143893112b61c444ab81e9062e24b41ec83e50e1e25540148928862f00cc74a4029887e25643888957062e089c014443f8b6e10fa388c3d717391c3e1e983d9005a04b237ac4051c211b5610982190be2264a362ce4b1ba2085c57f46b59c962c72359c6b30442089410b8abc8d671aa44de821513951aa610c8223136519965cb8dc7182518ee1438e3e8c2305ac2c58b72887f136c21f4541895612b42a0460b875e0ecc4604607980a344a2ffc5ff07560e9c38f45ff8e360ecc45f4029868600a22e5cb0713a90bb673982ec8b3f17fc2cf8ac3042e2ae22cfc22104362bb20d1c9a11ba503e613180f8804b00946e140298052068a2c9c3c30cc915ee09f8eaa8ae310b43d8422d845a2eba2a7c50f1829011e017804683d707ac071454d95d2038a2a4c23116dd14ee63b80e28887122c22144d182223952264c47f1c8111c62388d1683e700e409441f18b7a31041bc41e788da1c420f1c16b0b4507860d8820483bf04ec55580d283bb166c66f41d99736181a0d1c4d10c16068a08bc2bd022e2e3a0ebc6f50a2d07561118225133d074e0e981d703aa29220ebc1d903ae13220edc47f1cdd07560f18a6283a307440ea81f303de07b44c241d583a2260c56f81f115cd07460e881d503b2076c4c541d583a2261c0f08b1a83a3075c0ef81dd1311073e0e881cf15a6075c0ef8ac683a307440f381e303d22b8a0e8cab1155e07bc55941cf839e07540e84415998e1052274c999133a09f44cb44b9930212e42a6854f154d12e6540854b14fd10560ce817704110ff613f870e87eb051c71143df895e32121eac0db1a39009e0968021027a19c2011c269059e05cc09b82ad19d6009c21e8022879f04fc2188ce0879711b412543c18b1604cc75040f9815603e21cfc12907dd0036171800d003e04a459583ec8663015407b432980022a0218ec0af13dd0b9e068853b14050b962348ccc85c33014740411f89fe0c72071c2e707aa0cc436282e1023e1a7c2c986eb01c61a6c23c86d517ee1af417280bb0dca362c19486e107363a14377839d882a3062194c2e305ce0f1423e836685cb0cc4362811f0d3e12fc35982e707aa0b842c986eb0daa)) (q (ReplayFast.packedGroup 6 0x2cca0e0c001152d01a603482b50b66174416382c9038208743a041c19272070410385811019081e63485811231070649c80010d8a2a7a034c5ad0b6616c416382c9092a01a40e08415090507060a081c105220b6c138833d04b622d20e0c4150c32070435b86b901a507060d58d9301c6034a034c141056a16cc16382c917ca105416a82b7040e16042a9825900d2271c44c882f0dc61b9401a83f5038219aa30cc621006a1d02241c0010e8218844a184831a6d0a5614a8ac28a8300cc01a86aa856f081c15b42b5858e0b2415a84150f7a16043eb42b785aa2bba15ac5b30b9a16c416382c9056a0adc3c844818862120215bc7bb04b614e416f8b17164a2c8c14382890a822b142f88a32856b1e5c2c7817305ae0ad430c8c450c0a1a146ed42b5856e0ad4133884a8aa7154c3e8486f971a397431e462180021acc3108a808d6700045384621842a296210ec2091272075610e81d514b208844d6421d949a39844d141a18d660872050c0a1034117162c7820705aa33ec6284481890230c42e2862090db12041f7485f842e28bc51b827d1461216e1128aea90b321645148b0105062bda42cc859145a09ec57d4859851209f4513485784fa0e42429ca25044a264a1c8caf5139a0894584420b8416085c10f8a348417265410c899a8413082c10484ad07211b1616f87f48d6b1b1435a484b867a0864425484f8b8a304a425cb37167a09f45a7421d843608741138ab4843b26d410e89c08fa31f44562483b9bae20ea420c9bf042e2afa41dcab904322b52279c2231b6e384c279481f8446277c13c89e4902f2fd43b144f189f213c40e7427f902e207c518827f1619207e1428279145d205e5618db914351f8600b800901791f46590821d15dd1efe0038ad08f6b025c5e547b184fa25223b2c22515a90a2e1458a31042a28a22c0c20705aa368a19ec33d162d154e2a98ad9042a2c0a2a9c2191ae114262718b5a8823104c20882a4867b2c9413e8b0e852b375457642559462290410c8a28808b01144bf41e989ca15dc19e41ad8b9a1d940f48a9f035a294c1628a79152209545518d511c1e283c13d8a8884ab2a44144886b141e154c2f884d91539093e14a8a88835b093c54e8a91035a0a1c55141ad835a2e742b0844c849f07a454f8765058a29e42a9886a83d30b140f442438a1213d42c08c1883d31d9449f85cd0b32124c438852d04861454223867708fe07a455142438486294c535824f02c62a8c1438a90849f166471a8aa1049e09545328da113f1090e2e684df045a14ac535850f1542090c53c47658b9a1d9454f87b1045a1ec43b28a9f14d608e44d4821714f11ec652987b114d6085453c47b194a61d9454f86131352088453c476594f200041098223044a294c4d48097041a12b45ad475b89b214223a9c0cb0ea50b8668983b305c11d4e1d98d2116bd1d3e2c18147054e1d2e7568253033d1d1633e85fb03011c4652a8a9304f22a2a324c141028e067c1fa84a7175518f6039815c8c3b321c635434186821f82303c12307c10d0640e882b102e11ac1678173026e1e8c0c88cd5191e046c30088bd104e17d45f78653030e11ac2c68c8d093a3a042d48569083e0d041f5881e8b2f01f474b81fd09b2080a14fc3ab0a4207ba038c07102b9063e2ef85e3117a196414f818e8b2b1664161421b8d662b24579821b13ad164623c83ab015a14840f78c5e88b311b46378b66847f08fc57e4447841a028c105817d08c510262048447162a09e45654447850e09f4560440f939e09f44ec4409963e2b0c1408b0c880b2c4458c827d16510d2623c8c988537379c6018bbe846f29f44b880f51355084623f82a283f7137c11b85f083df11242258447069106be0b88ce680832034020878681b3353c21084250f09019e0d7806703f603640f7840902e2155c5dc877e835f07ec033812b081203640f781af053a173c2c8877b05a615d414d41af83f611840d782110b9e30043a242118b9e036403381ef081205c430e8906835f07ec033812b01b207bc20482110b9e04742cc859504e605c42c481af04d2187444641af947628bc166888d035e090431e8615057108462cc859504e6173c3ad877b04d2103a033c067042207ec0cec5cf0f0904c608d82ec80cf08440ce81fb03de10240338458825f09a416687b480cf08440ce81fb01b207bc20487470b0616241698a9100ce04c41fc82a51c06099c144812e80cf05c468381910c0209ec0334211881203640f78bb903de0364204829d033a173c404419d83f616542cb85910b32118422a819b02820674202840d042235fc6fd8bc5025235e411e82ca8b8f05c423c8e27191911762168d1a87cb0f9428544598e8e2fc43ae417f855609a40bf4301800a32e2070c11d056203820bfc2cd037e05fa176c17117aa344a0fdc1ef01b210240fd85cf08c2322c17684590c0d0bb62e785890862107c5f6890683f71184645840901b207bc176880d03de036420482ed08c2322c2c885990b1221340fd8459086220120fdc589109a05c43f78805086207ec380826908f20c043fb84990ca618541668aa883f70ecc0fd430183ca0b2a176cbf10c9205c42ab8bf105da1aec447843103f60eb41d383b310fa220401f871485db05c42ab858908f2117422a8583027e1164152841f086e10c45bd85c70e1e) (q (ReplayFast.packedGroup 6 0x11b448688051226233c24c86530c2a0b4c55445b58b9a16be402888f17e2244a25bc46d121a0ecc24f865317f612da253c29b0922160448a85ad056630040d5813b033e2f3c0a0817108da388c67484a71d36107c24e86550bea061408d815d00e2356a2d6cbe5111d160648a8c69100915c673d8cd48abf15f42e24559876616ba27ec0f514ed13c616980b98ca6195430a85f517de02e225bcbf31219124614d846587b21dfa1e2cbf311250a6e3e7829b115d0cce29c82df0b86194c24f84990766227c1b587328537238c14d8c0f100a0ccc1e284430e660b14236890d10c6032c1d98261015636c2221c36b08da125c1628913121a174c71a8533119e218c24c83ad0a46096c4bc43c583d20b1c177891286670ccc1e28c0f10090f16447815512290cce6078805111e11b42be8d2716c6109c48685330a6e233c73588f685370a6c3e7415782ae192a193c53d07363a3214dc29b115d0bfe32a8e8285370a6c5fb877f05fe092e5fa846d049619542fa816b0c96244a125c8071bb2092a17fc77f05360bfc5fb88ae862306140b48c0085ff173416388b1194a1fc2177c46d0d190b9e05a8c608563168c2258cb085371f3c3bf8465111d07de055818083d3173448a41df85be1eca0aac2d90359052621a8cf70cc200b423340b982e22aa423c85d5191901062e780b9124602e471d85d11c9207a41e285cf0a9a14c41df838b0b1623ec46b83050082077c0a4404f824e18f2020c47b0a620efc05c88fb1c76235c18281e90b161744724829b071610b43c38041055a0ac444c882f02aa0bfc2bb8c010291010605c847b1c76235c3c3842b1c9207a42e8829b078a173c2a6842d0fae010402780d302ab3634664404f817220bc71d842d08f639242c085d105360f4c24781cf009e2fdc32441498886203205cc1490a620efc2e7847b1c7617447248155062212dc25e853f085a0e2c05c81e905362404478852103ee22741738b45055a1e34670807d027a0bba0aace3b08f639242e785310716174405c81e905360efc48088f10a4207dc44e82e711b6081402a857100fa046c3c6842b055a04d40aa8b450bd214cc31642e791e20ccc29088db060a0b9a0fbc5cf0a620efc4808e4911e20ccc71d88db060a0e2c0fb82e7906e13fc2eb41f79c761744724847b05360f1405c85cf0a9a14c41df842d07a6123c6de855f03ee081440986830cc10a6e23d842d16d610fc14d41f7920208142a2810105cd05260f48e3b0ba239241e2847b0172173c2a68531077e10b40fb81df0292232447087ff08ea1484220888908ce33dc6de8665064e208c27f8ada8883162c4228bf8829314c42e7854d1c76174472483c503ee077c0f4858b0716052446187fb04370c1422141f783d2162c298838b1c9238ec10d84410292230c3b783050922228c0fb87fb1b0a032416a866c892311047248e3b0a620e2c0f4814911860c1410d858b17ee1fec221c2df01a219b2220c21b03d2392423d8e3b0ba202e429883bf0b9e238429085391956229c5fb87ff0a8a0b7c5a642d18d0219ca10dc5390a620efc71d8e49071607a410d877711120b4445388e108ea15f42c585bd0d0a2fbc24882c510b9086e2c5853702922204461876f0afa0c142158ccb0882179a0a4c5370b1611d42908333185618a4339814883d314c41df85cf1c92174471d88d9124e248447788ff08861e2c21581e9113615f410d41e98ba224842e789271c9223bc29883bf11fe38ec46c8bd10c6e1a240f4881117ee2fcc45c41e98ba214c41c58e3b11b211ec49083bf11fe173c4938e4911de2f4431a86270f16047c41a86370d1202e421683d3091e13c427e8559117216b41628205078e15c4341852503d1156616b85c089e317442e789270a620efc47f8e3b11b21e2c72488ef124204cc1c583330a6e0c142ac852510e20b143d788b8823f10ac030811e8887174423d89210b9e249c72488ef0a620efc47f8e3b11b20f142a6842d07a6123c0ef88110cea226c233813f19ee36f4332806b064e20d427881c9039d086e09a844283d3306c094857704360454160816703d116b629883bf08f610b471d83d3091e157e5cb8d8d06222ed46f384bd0abe07a22c0cd8d0cca381473343c5896638bc14d40b9885a385c729829a8063300422f844f028e0dec0718c25078a102c15480d301720d9c018810c8acb125413a82711cee15946874567885231c200bc0170315154e5398a5b042a2a12262c3d31af2191a241c4c50906088c31d44c584f209f46d24483936e2b041128ace882b366c55b433d8b3e102413c827d10810316002800f01890ad604b82b4856f0e840f34017802e002406242b580560312137c4c50afe00841378566852b12dc2c28dee852306d4011cb8d005e041200ec11d0045002e005801d0259096641d829483730044002812c80d301a42e687dd0522096403485b30b9a16d416382c9056a11b41c081b90bea1954741849f084e1bb44918915074e0ecc46d88f1007e1cfa0dcc46d02d60f440c38e470236029c0558b8b03aa2e2461881b906da338c39642b580d217342e8891e852301a42e685d1058e1f7448f88bb07b21e3212cc0690b6617342e882c70592204c3ee88bb0dda247c37789230c060f6439f878d0276067c66380d30c7a00cc10ec0390341081e5868acd0446) (ReplayFast.packedGroup 6 0x46c0c0439597f6326a1bdc58b0e150de60b581710fe90dc615d82a486d71bcc1adc4230a690d462be8b6280eb01d42654333827a01ac0b2432f883a13e443f431f81561d14658430f924a23cc41c82b311b90c2632283e085cb15bc48e42b389fe0c7a067c8a308fa31fc69884a51142229c1c58305019e15e2125c0b10ff5091e1ed85a10ade3802122c179058502862a38b31014107e61a8835b08c507a608d8d4283bb312c2d2418f868220b20aac3410fc505160918d6e823f036c5f440eb872e047a04fc485013d037e68080ea81bb037406f8020806f30a43424031819e0de2014c7cf028a0b1c0148037028a303c01888e302aa1ccc65386550bea063c4018591100d063e01888e3005205543998ca70caa17d423b80ad1cb505560a28037181e20140c78145005205540e4c4970ba5063e0a28037088600a20aac155111d00a61228029094e00dc0a28c0f1226124440240bf8a4a21c2014c037028a303c01888e3027e06ac253857503ba174c247843508ce1c2467b87bf005a04b474a801104d605ec150841709f2063c39980bf015a38940e480291a8e07e416286170532139c5c084c70586059c5c380a309460e2438e844d13e1063e150843519ee367c6ad4145921a22bc01888e3028a1ccc0c781e90ba212dc48341e98b9a1744056817108ee242c6d4815e831f00c447181450e6606bc4894145806e063c2e881e9028a00c44718245074e16b42dd836b1b2611342a283c905aa2d2a122c5d1120d063e0f48037028a00c4471818f0b760f145f2889083d307a40a28037027600c44718245086a042c2e7837b19c2234448b844d11f220a41d1832e848b00dc0a2818f0062238c483813b08ee067c06480db06e205c423b8394831f04ec6c981410356038c44382b30ba505160a2818f0ba20914456880318d22412122c037031e17440a2803111c611dc12287f111560e9c24f865318860ccc43b4245831e17440a285bb048a16044004245831e05142e88c69120d063e48688af028a00c447184770b1e063c403852105a216a20c7c03111c6244c2c78477178e14844224145922a1734125803111c611dc01b81450e6602b412288ad0fe20eac18780cb193e0b642f0818f10ee17d44558ea708cd091647180ad048a200c752890e848b238c0d78246828b22bc48a890d0b9e092c01b803111c620142d7847706d62f6c0a28267048a127c32a8bef1abe244a122c9090b1a0b4c67f8d5e821707940854145874e0e8c4654093874e3a0431c8d5e806f1f3c17282450062238c1e085cf1a3a2fdc5b4814508ca1ccc05683d70efa244444c84d705b626a4049803712de0c2402e88cc87af00c423282e5048a174416283d689af11342a28d77135d0f5e39988e3015a14b406183d710c230ea232c77f121a091401882e50782173c0bc837b0a9a1744471855908aa38f4069891508ca01dc26b446588ca23da2acc24505ca0f045b4840d1a3a129408084d688cb119446744d7848a00c447182c50c2e04ac70a88610a4a0f1a1e0c2450ba20f02226c44d0a7a14e447a43c18efe09142e78915121a20141e0891288cb18cc489444d9ac22442172c2450ba20b921e2c61d1abe2f9c1e242e585ca244a1ebc52d018638cc1e342e5848a1564457803111c632ac486424b82d605c43f8424787ae201a122c7cf048e0b1c0188247090a092c122877b0f021df44718477074e0b9439980ad053e135a172c179092a238c68e819b07aa104c3b982e50f06166404f839c848b1194123824b0062238c4838bf50ca6195c31885ed048a113439942459a3a0f540648245113237cc4424465848e2fdc125444d823a060a125c77f0496241a02fc3a70a42017a12bc1711c8d091e3e7890708ca22ba02fc24704ae156a018c05f0ba2113402f803118fe11f42e78913121a245440288cf0b162fdc5b48d1d111e1034064857d184a129439983b703e223da226c05f0ba2017c63f803108fa173c2e28dc1086a12941c587cf089a1244489444d8e6610d42338cf7005a04b4008826b01120a840fa82c50b6a0b7c22645b5922216d443245c58f9e017c2e78913121a24541e0877e8b8704742ee4491922a31ec4474031806222ba0c9c5fd0ad23a3a018c90d0922017c23e80311b8210d439984a507160edc07186d7122a23dc4438193100900c63e7877f00be17442488c7f119e2454489812b17ca0474447865d100a00c40a38733033e0ec402e8a111d22259a2e0ccb10cf616aa2dac263015610d407ec46719ee046c02a8181173203f20a4c1ab029115662e7891483e314dc0f8451d8b1e2cfc5f944a78b9e241a248c5cf00bf0cfc02f890683270b5c0c942b38b06158c152405f80be1f3a153c51d1ce90a6e1d98b5682bf11b46a4405f89220a6c0b8846d0566129c2ac813b191605045e7819f08b6017c2c182a71d5a1d2c6a3804d0c4a107c24e86550bea06ac0c28ce9023601c207dc2771b31017e02f85cd02e211b41ca405f8276067c0648bcf028217342da8733122611b436c86d7121a0ecc24f86550cbe17d42f28c7d023601c4413826501f6015402f815f086e233a2dac13b033e032423680db06e307941b84395911e24344318913059a1bda1b8c395121a23dc1b888ce8ab316d4399829b08da24342ac88048b6b124414d84a70b6a0dac5ed85cd04ce))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc45e8ca30082032c39f4197855a22720c9c13305be3a8421e848c81a30b7c0e3407580ea21a403a8031058a0b2448f891d11660b5c068416d82d6020462185f318a5034632e8ddd08a619cc141861e80eb174403a408185ba2dd203ac03102da0c24018807500520344438835b0101034601480d103260b140cb829f886a33dc02a846702361cf46e0810b1b3e23bc46c8921056620d20cbc5350ade0fdc2118d151142042c38c419388ce046c014847306250346014819302d60a7a03ac031008201d439e843501a233dc02a853107163aa449040d19242324c44d4075808200c403a8c7b107e119c19a870c80eb010421a807519ee01541a382c50b1611e4298838b08f605ac39c871917e60b4c34286870d162fbc31386050c3e16a46af856901a21cac031819718fe0ba41fc83ff06361c8a1a3c07508ce0cd608d8479062705ac189818480eb14c402080750b1611e40b58715026e0b7461986850d162fbc30285a9032e034639c852101a21cac1db873086131d443c5816b061e00a418482c50ec50c3e14f878a82db00c43c6834702da21cc0148123086a05ac19a8cf700aa1cfc6e0810b1b7a0c3c35388da868f0d1c01481230726249c43982c5091222ea1a3c03110e614c41c58435066a119c67b811b00aa249c0b58479030a17e42f18d1912450cd6162892711762fc444e431387f617ca186c2bd05490c266ee8e58853f15bc62e8c4b0c3d01d60b58c1f0c222262018c3950061017619a8ea2806f00140d88074806300c42e9805d1022047402e8479061211e402e804110261c0401b880d053e31fc3fd403780821c0421684790fee203401b829f0ffe34c43fd4309805237642128309102502a6020847b177e1174272830101ca2db202ec14b015221c402e84330626051c600819f089e05a40648d4d094a0e2c493830d0052317449088ff0cde17ca186c44f1a9a14340a38bcf033e123c0728443061a15fc192405d823a052c1898bf7124e01741a380410e790176493831317ee04740a5805d068f04ac50782d51171017607689270626051c0cf811d029614c470f88d91242017429c84708627064c4934307829604ac2f7889a83270b14056416f894e2262056c89b17ca22e2054c0a9062602040568bf70326162c0b740ad98fe0c1c2c5870b005211ec0208d4d058a02b439c872b07821c52056c34717ca02b4451430788f20c1c491829f11e10c1e162873f008200a4385816f8b1a22ea0b6c0410e7d02a60b6858b0e1600a4020819302de020441f86af0d621c34054886a83271c2c014847b08f2052c600814102d211740c9864a82df162c3858029008210b4162816f0e2a0c165f2871882df05bc43e8899006e0d1c698888882df2f9409288a10d861afc054416d823a052c43988db085637ac014847b058a22ec0a084a3091100de1828036815315f409a848b023a10ac2ee8d450bd217ac2ec844502da05bc5fd85f50692100c65a80a9030100de1d8811d0a6e00dc20085dd0bd217ac31885f509ce0dca01bc58b199616f42248036815313ac183856b0ada02a42544471942a0d7c4bb43b9884a37aa018c031072b17441648868825f0b545504031806221a401883950ea21fa40408871077200a4211853505b604bc42143b985b621c41dc884917ca20fa1dcc3b910850e563a88c0f0fd10c0e218813f0606305c2bf856105490e4e2b78926819f15bc30f40318062033c2e942318862324474d40cf858a033c16d8813102211e43fa82d5046200a40208701101a09845f98685188a2fbc5548bd704fa2c5a16dc13f02921c1c26842318a6a11c41fb83950ce5033e16287471802115c0ba878d0f1611e43b1878717e61a145f78bd708e215a422e8028806300c40678897123e2f9445940cf80621e14607880880630b141c98559019e226444d843508f221ec5f986850d122fbc31b8bd71abe08c4440804118fe34c438a887d00622222067c559086a2f9416d88b917ca11e40678cdd00521a142b78de8819f010438c812504c214e45f086890c6e19a464b80ce8ab32274097c92708f20ee4014856f117605c409743b9917616341668c390c2a39621c9c2c507261d720e1c5850385041e19a83b91ae6041a0f5c0e301b607aa29ec0c308fe28e223bc47308ee238a0eec52303ba03c2280c2250d51076672e81d8848b166412244db845e1ed217fc43105fd134600f8ce8867f0cfc280434b88ea0d2a191c43706450e362cc84d083c7109c1c6415b834e056a079c4db0ae503c623c81e281df259407780f301e1110e27284431b960392226cc310fcd0e4e3b18be50f190d561aa8de6868f11e42268880824b248c5f288b4820f0b9c08340ad815a11dc14f88b511f6171c1c983468233049408c439788f217d45f7839717bd00c629e80308a8f0f6445d45298f16316c40844f98ffe0c143fb44e78892192a26bc91f112e202463d891c896f109c3fb44a797ca22da251c56908b9124613e8a7488cb15a45b242ff824e076a0c8c3d1032217d41fc82fe868f15a41a3444d853e2262221c52916d90f6e6538183049a0f6c32a811b08960ba45f788c50b4d0f6e0568ca7049a1954224862b16c109de13b851687af0e3c1eb8d66853f02b414f8ce687af336424f42f585ea0fb21e4cb79108e0f9a1e2cba50a550f0630e8718872f) (ReplayFast.packedGroup 6 0x1d0c16a82c502da31fc18e42d585aa1ef216ec43519ae33dc3cb82dd0f710c7e3d682630dfd0c763d687c10dfe098c61f416d8a5a05b454b43139686150a187c7c71abe1ef2183c62b17de38da17cc3ab0a4a0c72030c7c100c21d0a16dcc1b07d90ade706852a853f13dc745425d8426083201ac0350fc204a4264425b884e0ada0c0c4ed030102f610980bc84971154662421b876217fa0e3c47f087d065e26c84f48327125464e402b80560812042c02f010906361a087a48113097437e4043808602220c4c18902030ea43054089820202220c4c189074e37e20c4c729075a1c6a0c0c37d0aa905be1d1872682db03443d587c50a4e1f62068c0d1078e14943e440d18a461ea205fc0d1123602fc47440d181a2219c2908850803310d400c8d3101c5006621a88871d1234c400c413d895e12f4295413994e62a1410b89b0824b000450940f189da080a015c02b199d0346291852711c902b6106800080eb394c2954031806201a403a803104260b2c0788bf7015a01d448f880901a22472056c0ad0052052c095821305962fdc08e83b9141e204416f8926815b06ac08e8213089a0104216847b091e0b2c0a5800d0a6202b42728cb307a6084c0d181d5057e03f672983c4815b084c226842d08f6123c1658325015a166c3e184c50a5a36ba078c03100d203c207bc225134d03c6018807501e2135c0188213059601d4078897b023a052c6b58a77141a07cc0948a51006608844d340f181e203f40148069084a052c095811d01ee14d4408816d113503f62e88041023a03f4156819711361c542c5831f113103f610982cb089a0f4c247821314ee294410a8223044229a454b89a705820afc07cc3530a5903c60788069005210940a5812b023a03dc29a830681ef065c123892681e3052c109847b085a01042e8844d059634746b5845d1c3219dc0788651034103c62168041091e084c160853d03a9033e1108764819701945c6803902b901d603a8031042602c603482ca80eb0b1c03a40ab9c32083203ac0750ba502a609c867080eb01d401885d10152032c0b580ab019e00a423b812301e203b408580f701f223bc14f88d90162226c1d182eb08de0b742be85be81f3048c73f85350cfa108c2fd8189118503de09e892081e300a409185750426030c29680f101ee1cf419f852511dd03de10980c30a4615bc3e189f281e315d46e481c70e71033e055821300821134061852d03a902ae6e08c7f0156033c01485751b92048c09e81c70e75033e06780ab9b8203c439e843508fa12941c58d310156064c13180f901fa222a078cdc102d611e42c585231962110433e85fb01e21c5462b8466819f10d423e84a5071634c46e080cf0e7623f40558193019a22642338cf7023601540c08b9901ed033e21a847d094a0e2c6988c7f1b82162c067872104361cba067c58b086a11f4252838b1a6237040c680ab03260e5c44c85e119ee1c9419840cb8196033c014812b0aea0c4a067c0cb04260104061852d06121e1c19f86f8819705ac065830f0051032e21680410f0e11f42528d3107161be407c8776815b084c226847d091e2efc5da8b431c32053417c8357069a068415f8c348153174405480cf019604940b782130a5a00a40918575015a37643fe80b10a4a291c00b89f2815b303c16d80ac82df084c2968029024615bc29182130aea291c1658017181e092c4f94125901a303c16d8124819f032c21a847d094a0e2c6988c7f005205bc0678811086a34c40718334819f14d406784230ce61fdc464813b1a1105be21a8d3101c631fc0b7813d8a6a108c46b40cb8426010409e80c30a5a096c06583470e061ff4292833e868f148c380833f8156098c4eb425b842607be60782ca8197084c09e852d0e0e05bc1098041018614c41c5844d08f2096c3fc80b10a4e032c0f789bd03120a144f2413d827a20443838335981e0524056413d80821c1c298838b086a34c419a813d0e02162c2e085370ffd04f62c58cb10ce610d4698853107161c1c020813b181e0524684813d0e262f9438b413d8a620e2c09e416f901e303c0a4816e866b203412dcc0f029204960928898815302a412d430986121e24293876c84b700a4095857504b60c4e109852d02460acc3c38a470613148c292877084b700a463f85750256084c091878705660b2c51b826306123094206841f16d2096a184c36b0df50ace2b7878a84b714d43a440a98f0e096c02080a904261bc40618747042611341658bf713a226d427081dd84f2273a054c2130f0e10b43a38c7f1a6202a45a18e1916d619dc29f84b8832705ac62180810be610f42d1413d8b1614e42e04075806201d40c9891e816b02d43388139027a0b9a0c9c78d0ba2064c2ba802902d6048c1c981c703ba062449385fd0cfe381a0eec73f1b8223c20e3c21301da02ac50b89b10fc2062a0c9c0410ba2064c39f85310716084c0e3892501f2240c1db88f30a5a149419f40f982d6033407c85df0bc20dd42fa843b0b45071e020821301e2032c0e380c30a5a23b429189ac838f14c4491852303ba098c540856906a9064e02080ab0e7d032e293834a80eb00c448f80750ba2084c16540758f1a303c4094031806201d406581c7023a064c48c41c781a2174408e81931241032e0188075123e032c2e88926819705ac1dc864b0052)) (q (ReplayFast.packedGroup 6 0x303c04f8899025e03ec03281ce82db023402581eb181e027c44c812f001704ec0cc883d02ca0574285843103a2002c00281c4825f20cc5f2881a813f02340f5813b03320724025809f00233a4c03e8ce3040200142658039039612ac16481bc800b00140088026813f027c07dc2c90391027e046883d0a16012c607809f1a3e01940e781b3106e147440e409f811a20f428581c90096057472e815b00d206ca025c08d181e04ec60081ab089e067c0b4804b0b9a027a06cc13b033e300460780fa813f08c4014809b8aae032445c404b811a125c2e9804b013e00a2025c13b033e303c0a083f50096113c0d58c0117fe37d404d82e30b62018a04fc46d024603645b3408d811a2fd432a85f5023a027c21486570bda34ac0b6871503ee04bc162883e82db2fdc097c08d08da2fd432a85f5023a0c4417e40d98caa17d4188408d8f0e04bc0b685cd011a03620bcc3d304210236162808c82db04bc0abc2c7039104be3b1812f0b9a1e2c04f81570df216343ae878702be194c30a82dd1871055e3b1812f0b9a1e2c0b8809f025e17340ab81470b061be412682a908da125c2c686950f0e1dbc0af847f079219542fa8bef1822061c64685a9014e0a2428f836905f619840b641578052048c159864c825f1d8c3c680d9054e1e1a06cc09f0df103260918458813f04bc04f80d9085217345fa82fd0ca6195432b83d51a3a18c42fa85ed019234ac44c889b02ae2222088ca9b15160a4c54940d9825e027c2e68067092e160c600844f1d5a2fdc6c28d9302d214cc14a80c917ea19542fa83d90c9622a416b88a4813f0b4409781410b9a019c24a8497033603640bc839d16d20f5468e8e3d0a661034209841901c6034c04f878702220bdc03b832d065613b40c08543099a0912088c7770ed2078c3b740d985a204bc0a085cd04e203641e981111bfa036c22b845f02ee067c2068419083600346c48193071235e43418d008223066c3b787770ec604bc0b887870b9a1e2c08883f10e1d066e168812f028217340338495021a066c0bc839d16d2361c206841304d200a4095857505e6048c1598a430616291414b8a2284d311fc28b83131a35066e09782d10282173413880d904d20f9c5bc82f1085e0f0c7178129005a0cac7438419033509a6168875d0f0e1d8c09785cd08da1da424c86530c2a1e2c13482dd15510c2e44c839b0eb103662368029025603642ba8123056619045218a45147e19e4149875f18121d5a168c12f0b9a019c24a8497028e160c600844f1d5a2fdc6c28d9308b60a5416882f30ede0c3c217808f06161d9a187c0c90a6611b4026841d083e126c32986550c622fbc6b286430ec2357c3bc42f3805203642818b0485a30bcc1d382d085e71db41cd876a852b364c07181470552034c6c280d708be116c5fb8141092a0b9c179804d083a10e417d836d183a143c14a8d9881b311b424b802901b20acc303412f839204bc18782c705f90c3e0e482c70f1a04bc3b18be50eb904be5fb8d851b260324097830f07b222d2187c54717ea194c5fd832717e6229a097cd930a8a07243c3878d0a722fdc03482c9025e1d3217ecbf50cae17b42148d2b07b221ea17ac84d00510b76166875c811b1d44046878a80e711e4039421b844a0b72076c0ed043502160fa8084804f009c09441678b3a059a145c28705150b7636a850084ef07b413b42d788d20f5a137c4c304dd0b566a9884085a30e3c3ba42b182761eda07ac1a701e9083e10981a3041e0752153cc6d02bd091e74f8e3884771fa463487ac83e300642e941db80321f4a0b9c427054d023623c808c823f12d45e4411188ea0dda086c0db023e10640cf40f5839e1a8a068c42f05e9033600c8868811b057c32a85f517de0ac2043cbf110f901ce2c681710c45012609f8160808b0d9411d83668033173c24b82dd0ba2173c07a84970032010401480310aea1f6c16a856f00fa01cc03f8dc10f46142c17e87c10f8e13fc1758b528033173c24b80310fba173c24b80310ba21f6c2e784970062006402282c5010e0c3a022c0190b9e125c01885d1009100662e784970062174407a8c7f011a0b1400c835f008a034200ccc7f0b1610d400c8d310dfe1ef43e08797048e1f2c3e6817303e23572046cc7f0f5a0334046835f021a034616a8028819b11f421a80191a6212941c586ff0f2e1f2c3e685ab019a3344333408785a21ef2024c52d01a21eb4061831f0f86275a022cc7f08fa10b40ed8bbf176a0c946988087168601242ae8044821b10b40ed844d177e2dac66740f5822203d42e785d1008200a408682d585ae1f6a088c4970b9e00c207ac111092e173c2e880f500621f6c190831d092e00c43eb86ff0fba0b5c15680290f7214c45fb814705aa067c70f82611b010c7624b803106390c8621a8cd6863b1a6434d88870e8503d624b85cf006217443eb86ff0fba1e5c07a82c5063e0b7c53c40f58f2e1f7416587bd048e0c8407a82351b390b7601887d685af1d0c1bd87dc848f1f743de82d70f2d03d653c89a901ea25ba0f8c0cd080207c20b6c96d09fa269a07ec3d301f9044624b85cf0ba200c40b680410052043409587db0e860484123410d808200a421a8dc1021605740b2811b0222062c08683bf0fba1f1c3e087cd0f9618ba0b6c4970b9e00c42e887d7092e00c43ee8a9105ba) (q (ReplayFast.packedGroup 6 0x222064c7d70f721bfc16287bd04c20b3453c40a3805e073a04cc43107a6028a02cc0590fe6016416c887881131bfc3e987d70f2e1f6c17087bc80f701b4064405b80b60b140a7405b8032174c03d85cf00b60b1402f80890e6e22cc0b880e11239022602f819c80b702643a7807b0b9e02243a186ff0fae016c3e987530f2d026600c8099058a048c0bb4099858a01ec04c805f112e0b1403d809900be1e1439b8919055e099453b409981321f4a03dc2c500f6053e3d1805f003220aa03dc019029e0b1403d805f006222cc39b874f1232202413282d314f101ee0a781ab027e0b143e986ff0fb61a6c3de846b02aa1f746888797089e30040cf807b04621f0401483af02c105563a787d705c21e5a0a7c019029e0b140bf812302a905fe162818100be225c162818100be247445981710b1a05fa07ace2b01e906063dc814f058a1e5c3de86990d36056c15884370a161f5c25087c082ef063c02f818c829f0064162814f00be22cc44b8bf11239053e37f87b90fb61f4c3eb846b053504d60e38242821f06e40ae4091901602343cc401d912e007440440738f7a1ee41c287da80c3017c0184059859a0b4c3f6405782ee0182001c11d026a1b7436f87371166247459a817108f2163463e8d45029e17cc2fb83f307e2016402b8615021e183403982b9051e0a34048856d000505de1f387c682e710a43e9408984be022204cc7db08d602620b0c7db0c121ef209bc46d0acd038623c80e08263252c49783dd129902663a187b90fae026437f40c981921e5a091c82b00221e8a064c7b901921f5a07dc82b011a1e8a068c6ff0f2e06543e640c985b206fc57040b9892e10c41e985d3014704fc2498583065e15ea04fc2c500bd024e28582430956090c5c880d0810f028c5c3838880bf010c0088087102100fe02f8171008600fc477889b059e335409b825b0c0223642fa825718be21c40f2873c810f021c02f8043007e11b4477892111360e9c2b840878022010c408805f02e2010c01f808d07a623bc6348927010e10c40b2824d0e79021e021805f124200fc47783a708da193c3c5405f9172010e02f8043007e00443fd80931019017e064804381f6017c01f809f0b1a05ac5f888811c9e093441f871503ca0b4c04380b90085027e046843118ce05ac1e9809f02ca048c475872b09e2057a04fc923012623c202fc03f011a017c21888a3013e22d2091c093049a1ce207dc05f1cd203ec049878681f700fc02f8e690edd017e3b180fb102e194c45e8ca318b61964334805f116903ee01f88a2813f0e9c2908e810caa17d45f783d10b4a15a408d83ed05d20c1a01fc123117203ec0b580dd013e048c07d8177007d027e098812301f600fc046847f0ec60c0c5ed811b17860f441f385f50caa027a098c1231172048c45d82ef01f504be09985c28247023409180fb007e11b4097817316f2046c60881910bea0b3c32a815f113104be01f80fb025e023423f846d02620c0a096ca4f04f62942091c08d007e0f240968431024605846dd856902be0fac0f48654825b02341e4812d01f700443fa8011102203ec046843100220f2425b812282e7248446c8173113505de23688b5053621ea0b0c123191a36ec33e865b02bd05160b285d2807f072404683d30022051421881610e3222d436087f5007e0594450831510f50586046843107a600440b0873d0dd22044490803f02ca236444d8427075a04dc16781e682c3023421883d302c20f2409184270e46021c0b2c493027e15ec2c18dbd065d05862c6808d08fe0044236880d0d3a1c0401f87f7084e12641d686530caa195c3188bef0c4e323473e85a90ad21fa428f806301760ba471887ff09f20c6c18c80550a9632540824145825e22e43b1801106f20372097c0fb002204bc1698528825f03ec04683c9025b0b4c2368c5b0f0e02e424c876881f7004407d41239c06119412340fb87b21d1a06ec33b17e902360148381011a0b1c0148123011a1084008846d1bb20f84320867910220b1440683450fd1026e24b85a10ba50236014808d01ba03240b585cd0135037606e808d00522d9c32988bb03be22d206ec08d019300443fa408d819200a2025c46d07b5010e1d08d828023010c046813b0022067c64585cd01b9010e046813b0022067c645816908ae173402180c9005210c4118816102361a3c07d86e28087023409d8011033e322c0bb817508c2117c0b484570b9a012c41e80d701b636840718565019200a40968df5046201f4021812f0016044435283ad0d41002e41e850b001605b40e7412f811a04ec008819f1916115c2e6804b11361aec2c6823105e9037622b808d181e04ec36088b9028a08c4014409f88da12740af8dba8023023464581690276027c7498011025a01e406e811b02c210c4091802881bb023464581690276067c0a0846d030a03ec2fa8655093e0d0c46386c90d8e0372096c08d027611b40b2815d083e046c6d3409f8096023409d8495092e322c22d812d013e04ba0b6c02f1c8504be2e98069059220540328a56813f027c285412d811a04ec5e78141181e125c0b2815d0a0a10c4285812d031600e41078a570ba60b2440a40fb88da2f740af409f87be161c1914011811a012c0088c0f0e2a0c1439f40118392012c046813b033207ac008808d02da01fc285804b1a3e) (ReplayFast.packedGroup 6 0xb423f802f0a120b6a017c741057632b415081f5020900b6618884e8047174c71a8493000600bc27d86208017000c00a8023102a3944005842f0a162e1454a400b8b42017c00a80030046002c40a804b0006076471a8a570126142c09a838d0252306c016810504a6074a006c52d08fe003409e84b51afe394c6bd8d1b098e2e040bd85150585008e2d0805f009611ac001809b092638d4029841f06de38e414f82530caa00042fa8bef0b52112c0c380a70046068a029c00303b2168402f8051800600bc02686210c2e0d8c2878074809b0aec14f82a08097013400187ad00b2000c00a804d0e1a168402f80530136019c65f85830926125c025840d085e386c1b781c3061a021402e80c3099e0f3411b404b8006016400a804d0e1a168402f80530136019c65f85830926012c028885503860a94032c30d00b901660018015009a1c342d0805f0136014c0338cbf0b06124c24b8059081a10bc70d81c3061a017406184cf079a318c42a405d87a611fc15181d70a85016638685a10a7a012c42a847f00b20f9c5a18e1902c601742a140598bb6125c27680e90a0e2dac0e383ed099e0f341af823680a7013400a8003102a1eb4386805303b201945c9842f170a03fa029c04d0006026c2d0805f0e1a019c65f8003102a295c67780930a160f9c08d808f0306195430d87e4809b026c2c180150b42000c02c8c31009a103470d8e0f05960dc41358052809b000c02682ca80b3019c2c1849307a6168402c8061881a011600180450595016603385a1006f000c01b82ca80af11fc729405383e635f42dc404d8006019c65f858300a209b41b8804d1bf60f9c2dc4051986210640a181f307da0fa45a18e1918ea383c22b8543000e37c404382c2809b160c24983d31d5614641b8830d02f216e2022c371061a18842dc8353034500de24980030a7a00be00181d50346185c15f847f01f9002e001800b0fd100ae04b8cb2802b10c41e985a1092e051400a8431027e0f4c015809b0b06019c6418cbf0a660342015c5a10006026c165857b07a610c43128051092604fc2c1851900ce32fc5a8837f009a000c29e81ab023200aa00ac0151a8e168402f813f002a10c46de81ab0232000c1e9809b0926019c2c186250af638d429e85191746039c1bf802b80f205f41b880a4802b168405c400b82d60bbc06e875480070b240f880030032247400182c50055000e1628003002a002c5ec81411b26158a005c00b005e076c00c82c51166027c00c8784805f002c162805f058a1ef40a98742803b11ac3de858d0e8605cc6aa80290f2e04cc6ba8e030cae39cc3d187d70ad217b4290805702a1005600582c50032000c00a801d028200dc094804500be0504138802f0dc2034a022c003028209c434d80d3005f069471786aa803b0b1400c802f003a1f4a017c2c500be01ca00ac00b00ce0064001804502b6016400a86e100f6034c0918061014200bc0e840158006056c03382c50032017c091805300c202840e8806f005e022c00a80d280df0504037807702da006c06940a1832e1d6c27785c880c30b1400181cf0d9e0ef40698007016e388411e40598006006408680e300c2016403dc1a501e90186001810d01c60b1400c805f00a6016606985930a16048c05181d080a7069471581cf0d2d0116162801902ee01cc02f80608017019c24982c50032000c0058bdb0af606ac65f81ed09ee059406c8431008a02dc05d80b3090a040c0eb84f70006150c02c8ce3022a014a02cc4f716a2356c08740458006002c1628bdb03da05942188067197e15ec27b80d90b06000c0228ce300fa2e8c1cc87bf01bd011627b82531ab60412005c00303ca002c671807d1c52028411a80b309960054002400b8006019c00c806d008a04ec5e78141033e036c005404580ce01b400181e50a160b1400c8177039e08a403d804500b208fa03dc067058a017c03d400b81c6035c00581228143000c0f2806700fa0e6466d85c91b4203c45c1406388fe018a03dc07b0f45027e14e8808811302240c4871f02de1cd2047c15f194e23aa02ec3b500b9000e16480028113040407688d3074a2392030c059008a2a4202dc2e5120d011615588968007006400182c5123a00ae02f87da80070064044806101120b1402f800300b6160c5d180670b92124c04f814702822f640708c01089e070c0cf8bcf17822e3c0f688b308be0284072837d070609bc20e81b1083e00ac047860f005100ae25785070056081411e8cc3008a382a04fc05f08f2027c4598737123220243c281af189e355447385f700520f242f6812f11a9027e23c8d47019200a45ff811b0e6e202417688b280f30f4c3f584310042189403c812718a9018616280608007022404f805b039a084c1628117112e1e141568002803b22cc00e8784822f0b14044809f00b6045c645813b08ae117c0ba8e93033e15947148231005215d42b78897166a22cc1668b38822f0b14044809f112e20245f888b2819337ac21188d48113174c3e987d70192019c65f805b058a022407086ff17b2099c0a381c309260ecc13087bd0e8605842c6817316be00a453c8e030e1e194c32f85690f8e18542f283e708fe1f0413b83870a8609440bc8169057103860a381c317b2160c5d18c8b0282351c5e78461022e2f04257826f0a0e01e40f04089858a)))) (q (q (ReplayFast.packedGroup 6 0xaf40bd80890066009c6d5408984721aaa041c003126e008a03dc08d006101e6001813d1afd01c623f8d7f07dd01ae144828300d501a642f84e8809b2d6413a8a29145a00241438e09143100be10b8990802f1ad40528219043e103a007c071002e000c03a8c310032008c055804d0be22d7473c84af005e01e405f8309001601ec5ac800f000201a404480831bc1022604483cd080a08944f489e30526277203cc0170006008c03a804d013e00e41638ded000100be001801700460004026807502961394001802e80c303dc53b404d80a201e401480ab00e2005c00180751862013400c8023059602fc005807b01420c240ae808319c6030c04483cd00c20aec08840a182420ab412a822b014101e60388017000601d46188019004621b405682cb017e002c03d82ad000208ac15d8079150e02be1418a98815b21b41f6843106110186056839100c20f7442940ad8432087c2e540ab800601d45c68007036e12b400b80ad004501c603a800300e2082400180230002005a051c0a3014a09ec10d8a24814b216c4e140a38416086410f827b139d02865188225133101c600d80750006354463a80071736011c00480710a12005c026801900460b1c05f8309001601ec15680ab0d69027e3df848109c9024e04f86b4811f1ad4049827b011d021e04380a116660a0c5a340a1810e0a2413d8b3a813f024c13e8b2f13e6085c58440939626277c10b8af8802f013400b8a9680d3000c5de8398802f000c0118069059601d402680170a1235443a08a13057609ec54640178006008c03482cb009a2ab4144827d14262a3400782bb0e81003e03a80031cba030c06280171836165c1e7800e811f082c5154087948e28f413e8a4080f313a41128a3080eb01d40268003004601e40438620811700c43c9408789b60ad40ae407b91321494291888280eb0134001802303aa000c011804d00e6021c03a82bb00f6306c502827b149d021e026808580061884011407b80e60134001802304b2294403ac2bb00e901e6026804480ef000c0d0802280eb01d426d807700f2089c0ee89d080f32c4c13c8b1c80ef088440f407589e609fa039c0030162008a037c4090906081c06789e7050226e2026c003009a14b2035cdad1619019619e841480c32bc44e4405385aa355c56540478006008c0d481a50c4213042598003004601a42954043803606a469a400f834e003c0e24013802601ac002815c803f01f425d800f8006338c03e8005003e132c6ff85f0800b006c0078004803f080c73c81fc80370144375869b00321b8402180030d3601443758053097e130c00f801b0016004435e869f02d631ec13a86ef01ba1a546488457008d014e029805101c60b8c25f84b100c21b6c001802300ca14bc36985cf0dce1ab42a68693018202bc17c89ed07760bac366406580a6014425f84b10a5614ea030c053000612fc25880510a5614ec36886e50046038c2e7854d01821a4403082f907761b2a030c2e30db21b4434880af1bc9014e34d808d0dc10146001804d80d2008a023c20d0b29011600181d5004500fe5318a6104f2292201bc233190100d619b8ba506c9008e06687ad0016004441f87e900461d4401a803f10e20b6400887e902d6307c0d68872806b1eb400885cd006a34e2011c2ad090d00361178d28801700340348023001a000c2e6800b006d008e0068011004500de4248035847621ca011c00300d21eb200ac28114a10036005805f00a1002e00681570b9a002c02c400d82ae160c01180150006002c2e688710b3238d4249849707a60f3c006840d085e386c1b781c306e200d4032804704d600040f9852d152e25d43c5403586e20c340018053126e03e40d140238016000c0ab85cd10e2011402c85991c6a000c2e68037006a008c3a084df176500de2c1849307a6018401b401582ae002c2e68835000617344388e35000601340378d97002901be310811f14ad01763df8b86808b002c0ab85cd0b0638d402e800310e201142bd813f00a607d43ed808d086233da02ec0030a5a058c287852b09ba018c02cc08d0fb501162e6804480a31f6c005c05100160234014856f0fae148c5f585a480a3002c04680030f59012e00181ee808b38d403385830926000c2bd829f027e000c065804503460c5c6e74035806a030a011cc31057e0b0415d80231c360fb4272802f96ba0832015c1d50056188200ac1b50e81002e2d0800305962fdc001800b0f5a168400a801d80060b2a00ac04b003a002c00a85a10006125c00684070816103470d836f04d6026c0338e3500a214b40298c311c1e07d401783e306e2070400089750e85014e1b8862080a3070c032401d8016005424b801d0356002c02580150006014420f842f1c360dbc71c826b0cae189c04d8e3504a60a7c2d0800300b2014c296405980060a44310405388fe1684287852b00de12c41808db3020e1e8c3e087d70e8603ac3e64051813638d424980030b420764028400b802a000c00580590caa17d4029805c80df143c15b405d87a21fa202ccbf50ea1014e08e8750805f363c1cf40239c32383c63a8d4b0585002e00585a100be125c2e984930b06019c71a8023081a386c0e18371061a01742d080030a5a017c0d686b304820ca2011c5a100be002c0258015092e003600181ab001a174c71a80231862) (q (ReplayFast.packedGroup 6 0x4ac2bb8179004616542058e1b1832322410180551022005c3c389190f2a00c409b40178006148c01740118002000c0fd8007007a014400c801d002e004c0318011012237642918b2f04c61c0200bc003000e00040fd801700560172010c0190052024403d84210c7e162c3cd401d8002000c0fd800700a2204401785270ff5000602880050006000401980248003001c0108ba1000200740e04021804200dc50b827b151d00de13e8289141500b6016802f044a01844d2827d136100be5468aad04fa2a5a016ca85092229da00bc093002e1ad401b827d044a00b2010ca87015e283200ec06715590036036800300a20074017800d057600cc02c8041000e1ad4010804c80670144032801c801b00bc0018033173a001c25e8053001a011a029c003000e0112019c02f000601b400480590082021c019822500a629da019c03309d101b626c84d309aa01b40018051003a011c15d86ab00de386c26d8541012e071c05e8013025501b626a84d9095e01b45ac80098012000a038c01300c6395a036c4d909aa1aac257827300cb0aec023405d89ca0972029c053051209ec58a4053946e09f4517404d805a0a241058a24804711fc01140378d6a024c207821910ae0292019c03313c209ec4f3403385120a0c4ed4021804200cc10c824113d500ce00380210722264c14486b48043085c3594015857600da004c01500d200240108032808f01440028084806b0a5c127401f808e007a018c899055a1e1a003c05d00a600d401885b11c1e3864026800704ba023a02ec06509c6147c02e803100a6028c0288e0e80cb16c4032406b8032226c44b87b907961d72032c035000e386412e405d80a601740308a96808716dc021847f0ae901762db805d1bf501362db8e190099006e00d8e56806f0afc0324033949e000c004c279050e002401985410812088c10a8b3b15f600dc2a480c705820d4a019c279050e2c54110803280d324d449e82791275005654c8015150d019e144812480cb059c027405f803201442e9402d87222cbc10f89d88037084c00d4023842600b2001c00300450176109813c80b7084c6594059842639e2029c2130a11013e1098446809b084c0a6404984263972021c21301e501061098b5a806b084c63a403184263542015c21316b9006e65983170f7e11fc04a40118fae006c40680111231006e00d880d181e22d200dc7d7101a173c491801b02e22264001855f0045009e001802b0045008613e8a5a8037006c0a4401f8036009a009c03100fa336c25d8ce30006008c0288013003e04fc6cf83cf0f7e001400782cb06e2008408981150b2a174a010c01b00420b9c10e401f803e00c60288049006a010c0208031009a1e92018c0350062006c024803500860104023804f08620ccc158809b00a5015e00281d480a7006c416883110721f8c005805f08da05ac40c8bb106a2302c0408537074e162441281791041010e01a807b006a01243d28043009b026c3d04043803600d402487a70f4a1a5c01480030046042c6e088870f3a14b414c879f0f1e0b7c5a44035801e000c1658dc10926012400180230b3221bc0028047002603ec00d83d305fe11fc05a8bb10342118c0218339006a0412021c01b013a02a40214049839a000c437804d039e014400280030596006401185d300a6002c71a809900920a7c2ba8adc80a71664036404d80a20734001886f00ea006416585d30a16090c21b8c49078601fc20c83e4806b02a4623402f8b660012012c02507fa04b2012ca0b141a09e4502400980121ec44a6400984f20a1c4b040058032000c011813d000a00942a78c15173a145400e800903f6198c017800b1c6a2fdc0188034801300740018025182a145409e8b9d0a9e001400c80091c6a174a004c0030a9e008c0178e09001209d4124885900d601a2024c01900b500960128005000604f400780230032147c1658d7f0ba6019c0248c311c12137c0fd8071001214ac014850f0a2638d413a82c308ae0d9c1c5804d05ca04e2026c02900b22c142b78cf08093000c01280050346008a01ac7d505be1e4a017c59f00a60194144828716b201340178a1a804b00940dd40338066279c14089da806709e414389e0804b000c28a8677045a0aec355800f0006145429580190ba6009460c840b00ae1efc0ac402585760b0400185150a56137433b8549045a001409e800f195a00cc70d851b039e07fc012803508fe0f9c03186f506020d3c6d9810901de1c12012c071004900ce019854900060aec16085150a561374116800f00ae00d40128c89053e146c5c382a316ee012420b800706b2035466740258032009201ac00300b900ce00182bb045a00641e984110a3600960e781ff01f5001630982390006009433b80050006008c0198a4d14ee0a2c1428a368067000c0118033042a00d41458b00806b0854142828b145900ce001802314a228141448552800b006400280670ba5001600d800305960c5c0198239001e0d8c023808300090096001813d1afe006c288800f06c6000c09e8239004a0b2c0238083006a00cc18b80059b560d4c0028bb0806b08e41b08071005200d41a982bd0d5500d64ae895f1265009600182cb0472003c1b08003004601e4041803507a6009418b8029042a04c201ac01b0a22003c1b1836106ba000c0238035012a) (ReplayFast.packedGroup 3 0x104c01d84950006003c002824b08fe005403b4011801601cc0008051001a011c008805f0032001415f82c10256003c0bc849307a60aec02281f90e2220344048a5709720e6c64481ff0fbd00460288001023601cc0088019011600841e980130016011c16082bb000600240348027008638640274011802601cc00580470582000400180510926006c02b400b8002000c028803d000e004400581151cca07cc031800e8023050402581f28017000c003803d0002046c02880190022005c045802100e2002c08d87470fde11443cb4017802200040018049007207ec00380730236014400680190926166400d800f0026))) (q (ReplayFast.packedGroup 2 0xa8401a806a8023001402240078002000c0288005002200e408d8003000e00f40288005001e002c00a805b003e004c08a812b0046107c70d80a7003200bc00b87db1616247200bc5230f0e24640188c20802b139403187be8023001c3a08ba10059002e028800100e6002c008814100962da40948bbb0256) (q (ReplayFast.packedGroup 1 0x144002800f0006003400c856900e60afc1608011062e025c02d8013128a07e400a8787123210a467e87d6802b0afc160812b02f212e42a88c89007e) (ReplayFast.packedGroup 0 0xe00cc00380090002046c0058007008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19670 : (runProg 6 (evenMask 217) (s19670,get4 s19670 0) p19670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h26 h60 h64 h78 h87 h90 h94 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u30 := (R u94 Z1519 94)
  have u95 := (R u128 (R u96 (R u94 Z1655 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1664 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1666 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1667 94) 96) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19670 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5298,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1039 u92 92),Z7160,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u43 Z2224 43),Z3462⟩,⟨⟨Z186,(R (R Z5684 u60 60) u124 124),Z186,Z186⟩,⟨(R u26 Z1316 26),(R (R (R Z7339 u16 16) u80 80) u88 88),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u109 Z2361 109),Z3880⟩,⟨⟨Z386,(R (R Z5851 u60 60) u124 124),Z386,Z386⟩,⟨Z1781,(R Z7595 u92 92),Z1781,Z1781⟩,(R Z2652 u60 60),(R (R Z4781 u60 60) u124 124)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z6794 u88 88),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z2038,(R u107 Z3042 107),Z5045⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5395,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,Z7200,Z1107,Z1107⟩,(R u43 Z2243 43),Z3633⟩,⟨⟨(R u65 Z237 65),(R (R Z5722 u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R (R Z7374 u16 16) u80 80) u95 95),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,(R (R Z2460 u16 16) u64 64),Z4278⟩,⟨⟨(R u26 Z475 26),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1867,(R (R Z7663 u88 88) u95 95),Z1867,Z1867⟩,Z2748,(R Z4872 u120 120)⟩,⟨⟨(R Z776 u95 95),(R (R Z6919 u16 16) u80 80),(R Z776 u95 95),(R Z776 u95 95)⟩,Z2060,Z3158,(R Z5083 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5452,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1150 23),(R Z7253 u92 92),(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R u45 Z2306 45),Z3710⟩,⟨⟨Z296,(R Z5792 u120 120),Z296,Z296⟩,⟨(R u94 Z1501 94),(R Z7423 u88 88),(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u113 Z2517 113),(R (R Z4542 u60 60) u124 124)⟩,⟨⟨(R u107 Z551 107),(R (R Z6265 u16 16) u80 80),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1959,(R Z7755 u92 92),Z1959,Z1959⟩,(R (R Z2835 u87 87) u120 120),(R Z4913 u78 78)⟩,⟨⟨Z970,(R Z6959 u88 88),Z970,Z970⟩,Z2086,(R Z3235 u64 64),(R (R (R Z5162 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z161,(R Z5495 u120 120),Z161,Z161⟩,⟨(R u23 Z1211 23),(R (R Z7309 u16 16) u80 80),(R u23 Z1211 23),(R u23 Z1211 23)⟩,(R u109 Z2327 109),Z3773⟩,⟨⟨(R Z347 u87 87),(R (R Z5820 u60 60) u124 124),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7504 u88 88) u95 95),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2556 113),(R (R Z4700 u60 60) u124 124)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z6526,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1988,(R u113 Z2928 113),Z5005⟩,⟨⟨Z999,Z6990,Z999,Z999⟩,Z2178,Z3393,(R (R Z5205 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5304 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1089 u87 87),(R (R (R Z7176 u16 16) u80 80) u88 88),(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u107 Z2228 107),Z3495⟩,⟨⟨Z190,(R (R Z5690 u60 60) u124 124),Z190,Z190⟩,⟨(R u26 Z1323 26),(R (R (R Z7345 u16 16) u80 80) u95 95),(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u45 (R u43 Z2393 43) 45),Z3884⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5855,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u107 Z1815 107),Z7628,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2676 u120 120) u124 124),Z4805⟩,⟨⟨(R Z696 u30 30),(R Z6824 u88 88),(R Z696 u30 30),(R Z696 u30 30)⟩,Z2048,Z3105,(R Z5052 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5407,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1126 94),(R Z7217 u92 92),(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R u43 Z2249 43),Z3671⟩,⟨⟨Z258,Z5736,Z258,Z258⟩,⟨(R Z1412 u95 95),(R (R Z7389 u16 16) u80 80),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u49 Z2505 49),Z4338⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z5978,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1884,(R Z7676 u88 88),Z1884,Z1884⟩,(R Z2781 u120 120),(R Z4879 u120 120)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z6924 u16 16) u80 80) u95 95),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2064,(R (R Z3182 u30 30) u64 64),(R Z5094 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5461 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1157 23),(R (R Z7293 u16 16) u80 80),(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R u45 Z2310 45),Z3722⟩,⟨⟨Z300,(R (R Z5799 u60 60) u124 124),Z300,Z300⟩,⟨(R u96 (R u94 Z1560 94) 96),(R Z7430 u88 88),(R u96 (R u94 Z1560 94) 96),(R u96 (R u94 Z1560 94) 96)⟩,(R u49 Z2524 49),(R Z4608 u120 120)⟩,⟨⟨(R u107 Z558 107),Z6306,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1967,(R Z7799 u95 95),Z1967,Z1967⟩,(R Z2839 u87 87),Z4935⟩,⟨⟨(R Z985 u87 87),Z6964,(R Z985 u87 87),(R Z985 u87 87)⟩,(R Z2096 u120 120),(R Z3263 u95 95),(R Z5170 u78 78)⟩⟩,⟨⟨⟨Z167,(R (R Z5500 u60 60) u124 124),Z167,Z167⟩,⟨(R u26 Z1255 26),(R (R (R Z7322 u16 16) u80 80) u92 92),(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u45 Z2331 45),Z3829⟩,⟨⟨(R Z351 u87 87),Z5830,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1731,(R Z7541 u95 95),Z1731,Z1731⟩,(R u49 Z2579 49),(R (R Z4722 u60 60) u124 124)⟩,⟨⟨Z618,(R (R Z6766 u16 16) u80 80),Z618,Z618⟩,Z1992,Z2946,(R (R Z5026 u60 60) u124 124)⟩,⟨⟨Z1004,(R Z7010 u95 95),Z1004,Z1004⟩,Z2203,Z3432,(R (R Z5219 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5310 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1094 u87 87),(R (R Z7182 u16 16) u80 80),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u107 Z2233 107),Z3574⟩,⟨⟨(R u1 Z213 1),Z5696,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1360,(R (R (R (R Z7354 u16 16) u80 80) u92 92) u95 95),Z1360,Z1360⟩,(R u109 (R u107 Z2419 107) 109),(R (R Z4040 u60 60) u124 124)⟩,⟨⟨(R u65 Z434 65),(R Z5859 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1833,(R Z7637 u88 88),Z1833,Z1833⟩,(R u113 Z2712 113),Z4812⟩,⟨⟨(R Z747 u16 16),Z6902,(R Z747 u16 16),(R Z747 u16 16)⟩,Z2052,(R u109 Z3134 109),(R Z5062 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5413 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1130 94),(R (R Z7228 u88 88) u92 92),(R u94 Z1130 94),(R u94 Z1130 94)⟩,(R u107 Z2272 107),Z3680⟩,⟨⟨Z267,Z5742,Z267,Z267⟩,⟨(R u26 Z1427 26),(R Z7401 u92 92),(R u26 Z1427 26),(R u26 Z1427 26)⟩,(R u113 Z2509 113),(R (R Z4359 u60 60) u124 124)⟩,⟨⟨Z512,Z6182,Z512,Z512⟩,⟨Z1890,(R Z7685 u88 88),Z1890,Z1890⟩,(R Z2786 u120 120),(R (R Z4886 u60 60) u124 124)⟩,⟨⟨Z921,(R (R Z6930 u16 16) u80 80),Z921,Z921⟩,Z2068,(R u128 (R u94 Z3197 94) 128),(R Z5127 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5483,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1162 23),(R (R (R Z7297 u16 16) u80 80) u92 92),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u109 Z2314 109),Z3756⟩,⟨⟨(R u23 Z320 23),Z5806,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1585,Z7442,Z1585,Z1585⟩,(R u49 Z2532 49),(R (R Z4640 u60 60) u124 124)⟩,⟨⟨(R Z587 u16 16),Z6406,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1973,(R Z7815 u95 95),Z1973,Z1973⟩,Z2852,(R (R Z4963 u60 60) u124 124)⟩,⟨⟨Z991,(R (R Z6972 u88 88) u92 92),Z991,Z991⟩,(R u45 (R u43 Z2115 43) 45),(R u128 (R u96 Z3306 96) 128),(R (R Z5183 u78 78) u120 120)⟩⟩,⟨⟨⟨Z175,(R (R Z5506 u60 60) u124 124),Z175,Z175⟩,⟨(R Z1301 u90 90),(R (R Z7328 u16 16) u80 80),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u45 Z2335 45),Z3868⟩,⟨⟨Z356,(R (R Z5836 u60 60) u124 124),Z356,Z356⟩,⟨Z1768,(R Z7571 u88 88),Z1768,Z1768⟩,(R u113 Z2604 113),(R Z4733 u78 78)⟩,⟨⟨(R u45 Z628 45),(R (R Z6773 u16 16) u80 80),(R u45 Z628 45),(R u45 Z628 45)⟩,Z1996,(R Z2993 u124 124),Z5034⟩,⟨⟨Z1008,Z7024,Z1008,Z1008⟩,(R u43 Z2210 43),Z3439,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5361,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1099,Z7189,Z1099,Z1099⟩,(R u107 Z2239 107),Z3595⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1381,(R (R (R Z7360 u16 16) u80 80) u92 92),Z1381,Z1381⟩,(R Z2456 u64 64),(R (R (R Z4178 u60 60) u78 78) u124 124)⟩,⟨⟨Z455,(R (R (R Z5863 u60 60) u120 120) u124 124),Z455,Z455⟩,⟨Z1858,(R (R Z7646 u88 88) u92 92),Z1858,Z1858⟩,(R u113 Z2719 113),(R (R Z4856 u60 60) u124 124)⟩,⟨⟨(R Z772 u80 80),(R Z6907 u92 92),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2056,(R u109 Z3147 109),(R Z5071 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5417,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R Z7238 u92 92),Z1140,Z1140⟩,(R Z2294 u124 124),Z3686⟩,⟨⟨Z286,(R (R Z5750 u60 60) u124 124),Z286,Z286⟩,⟨(R Z1491 u30 30),(R Z7413 u92 92),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u113 Z2513 113),Z4472⟩,⟨⟨(R u107 Z542 107),(R (R (R Z6248 u16 16) u80 80) u88 88),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u109 Z1925 109),(R Z7710 u95 95),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u23 Z2796 23),(R (R (R Z4898 u60 60) u120 120) u124 124)⟩,⟨⟨Z932,(R Z6936 u92 92),Z932,Z932⟩,Z2079,(R u94 Z3204 94),(R (R (R Z5135 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z152,Z5487,Z152,Z152⟩,⟨(R u23 Z1202 23),(R (R Z7303 u16 16) u80 80),(R u23 Z1202 23),(R u23 Z1202 23)⟩,(R u109 Z2322 109),Z3761⟩,⟨⟨Z333,(R (R Z5814 u60 60) u124 124),Z333,Z333⟩,⟨(R u23 Z1589 23),(R Z7464 u95 95),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2552 113),(R (R Z4684 u60 60) u124 124)⟩,⟨⟨(R Z591 u16 16),Z6434,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1983,(R Z2861 u64 64),Z4995⟩,⟨⟨Z995,(R Z6980 u88 88),Z995,Z995⟩,(R u109 (R u107 Z2141 107) 109),Z3339,(R (R Z5188 u78 78) u120 120)⟩⟩,⟨⟨⟨Z181,Z5658,Z181,Z181⟩,⟨(R u26 Z1309 26),(R (R (R (R Z7335 u16 16) u80 80) u88 88) u95 95),(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u45 Z2339 45),Z3876⟩,⟨⟨(R Z377 u16 16),Z5842,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1774,Z7584,Z1774,Z1774⟩,(R u113 Z2616 113),(R (R Z4748 u60 60) u124 124)⟩,⟨⟨(R u109 Z660 109),Z6779,(R u109 Z660 109),(R u109 Z660 109)⟩,Z2021,(R (R Z2998 u90 90) u124 124),Z5040⟩,⟨⟨Z1025,(R (R (R Z7060 u16 16) u80 80) u95 95),Z1025,Z1025⟩,(R u43 Z2214 43),Z3455,(R Z5288 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5299 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z7167,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u43 Z2225 43),Z3464⟩,⟨⟨Z187,Z5685,Z187,Z187⟩,⟨(R u26 Z1317 26),(R (R (R Z7340 u16 16) u80 80) u88 88),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u109 Z2363 109),Z3881⟩,⟨⟨Z392,Z5852,Z392,Z392⟩,⟨Z1782,(R Z7608 u95 95),Z1782,Z1782⟩,(R Z2653 u60 60),Z4782⟩,⟨⟨(R Z693 u16 16),(R Z6796 u92 92),(R Z693 u16 16),(R Z693 u16 16)⟩,Z2041,(R u107 Z3044 107),Z5046⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5400 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,Z7213,Z1108,Z1108⟩,(R u43 Z2244 43),Z3641⟩,⟨⟨(R u65 Z239 65),(R (R Z5729 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R (R Z7375 u16 16) u80 80) u95 95),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,(R u128 Z2475 128),Z4294⟩,⟨⟨(R u26 Z478 26),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1873,(R (R Z7664 u88 88) u95 95),Z1873,Z1873⟩,Z2749,(R (R Z4873 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z6920 u16 16) u80 80) u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2061,(R Z3179 u64 64),(R (R (R Z5085 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5453,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1152 23),(R Z7255 u92 92),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u45 Z2307 45),Z3712⟩,⟨⟨(R Z297 u78 78),(R (R Z5793 u60 60) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1518 u95 95),(R (R Z7424 u88 88) u92 92),(R Z1518 u95 95),(R Z1518 u95 95)⟩,(R u113 Z2518 113),(R (R Z4543 u60 60) u124 124)⟩,⟨⟨(R u107 Z554 107),(R (R Z6278 u16 16) u80 80),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1962,(R Z7759 u92 92),Z1962,Z1962⟩,(R (R Z2836 u87 87) u120 120),(R (R (R Z4918 u60 60) u78 78) u124 124)⟩,⟨⟨Z971,Z6960,Z971,Z971⟩,Z2088,(R Z3236 u64 64),(R Z5166 u78 78)⟩⟩,⟨⟨⟨Z164,(R (R Z5496 u60 60) u124 124),Z164,Z164⟩,⟨Z1217,(R (R (R Z7310 u16 16) u80 80) u92 92),Z1217,Z1217⟩,(R u109 Z2328 109),Z3794⟩,⟨⟨Z348,(R (R Z5825 u60 60) u124 124),Z348,Z348⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7507 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2557 113),(R (R (R Z4710 u60 60) u120 120) u124 124)⟩,⟨⟨(R Z615 u92 92),(R (R Z6715 u16 16) u80 80),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1989,(R u113 Z2934 113),(R (R Z5009 u60 60) u124 124)⟩,⟨⟨Z1000,(R Z6995 u92 92),Z1000,Z1000⟩,Z2194,Z3395,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5305,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1090 u87 87),(R (R Z7177 u16 16) u80 80),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u107 Z2229 107),Z3496⟩,⟨⟨Z191,Z5691,Z191,Z191⟩,⟨(R u26 Z1327 26),(R (R Z7347 u16 16) u80 80),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u45 (R u43 Z2394 43) 45),Z3885⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5856,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u107 Z1818 107),Z7630,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2679 u120 120) u124 124),(R Z4809 u120 120)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z6843 u92 92),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z2049,(R u45 Z3108 45),(R (R Z5054 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5409 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1127,Z7223,Z1127,Z1127⟩,(R u43 Z2251 43),Z3672⟩,⟨⟨Z261,Z5738,Z261,Z261⟩,⟨(R u26 Z1415 26),(R (R Z7392 u16 16) u80 80),(R u26 Z1415 26),(R u26 Z1415 26)⟩,(R u113 Z2506 113),Z4340⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z6037 u16 16) u80 80),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1885,(R Z7678 u88 88),Z1885,Z1885⟩,(R Z2782 u120 120),(R (R Z4880 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6926 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2065,(R (R Z3184 u30 30) u64 64),(R (R Z5098 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5473,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1159 23),(R (R Z7294 u16 16) u80 80),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u45 Z2311 45),Z3724⟩,⟨⟨(R u23 Z308 23),Z5802,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),(R Z7432 u88 88),(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,(R u49 Z2525 49),(R (R Z4612 u60 60) u124 124)⟩,⟨⟨Z565,Z6322,Z565,Z565⟩,⟨Z1968,(R Z7805 u95 95),Z1968,Z1968⟩,Z2841,Z4944⟩,⟨⟨(R Z988 u87 87),Z6967,(R Z988 u87 87),(R Z988 u87 87)⟩,(R Z2100 u120 120),(R u128 Z3293 128),(R (R Z5174 u78 78) u120 120)⟩⟩,⟨⟨⟨Z172,(R (R (R Z5503 u60 60) u120 120) u124 124),Z172,Z172⟩,⟨Z1292,(R (R (R Z7324 u16 16) u80 80) u95 95),Z1292,Z1292⟩,(R u45 Z2332 45),Z3830⟩,⟨⟨(R Z352 u87 87),(R (R (R Z5832 u60 60) u120 120) u124 124),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1742,(R Z7567 u88 88),Z1742,Z1742⟩,(R u49 Z2587 49),(R (R Z4724 u60 60) u124 124)⟩,⟨⟨(R u45 Z622 45),(R (R (R Z6767 u16 16) u80 80) u88 88),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1993,(R u26 Z2953 26),Z5029⟩,⟨⟨Z1005,(R Z7012 u95 95),Z1005,Z1005⟩,Z2204,Z3433,Z5220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5311 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R (R Z7184 u16 16) u80 80),Z1095,Z1095⟩,(R u107 Z2234 107),Z3579⟩,⟨⟨(R u65 Z221 65),Z5697,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1361,(R (R (R Z7356 u16 16) u80 80) u92 92),Z1361,Z1361⟩,(R u109 (R u107 Z2420 107) 109),Z4044⟩,⟨⟨(R u65 Z437 65),(R (R Z5860 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1837,(R Z7639 u88 88),Z1837,Z1837⟩,(R u113 Z2713 113),Z4842⟩,⟨⟨(R Z748 u16 16),Z6904,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2053,(R u109 Z3141 109),(R Z5068 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5414 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,(R (R Z7230 u88 88) u95 95),Z1131,Z1131⟩,(R u107 Z2273 107),Z3682⟩,⟨⟨Z276,(R (R Z5744 u60 60) u124 124),Z276,Z276⟩,⟨Z1466,Z7406,Z1466,Z1466⟩,(R u113 Z2510 113),(R (R Z4360 u60 60) u124 124)⟩,⟨⟨(R u43 Z519 43),(R Z6186 u88 88),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u45 Z1892 45),(R Z7693 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2787,(R (R Z4891 u60 60) u124 124)⟩,⟨⟨Z922,Z6933,Z922,Z922⟩,Z2069,(R u128 (R u94 Z3199 94) 128),(R Z5130 u78 78)⟩⟩,⟨⟨⟨Z139,(R Z5484 u120 120),Z139,Z139⟩,⟨(R u23 Z1163 23),(R (R (R Z7299 u16 16) u80 80) u95 95),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u109 Z2315 109),Z3758⟩,⟨⟨Z328,(R Z5807 u120 120),Z328,Z328⟩,⟨(R u23 Z1586 23),(R Z7448 u92 92),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2549 113),Z4644⟩,⟨⟨(R Z588 u16 16),(R Z6410 u92 92),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1979,Z7825,Z1979,Z1979⟩,Z2853,Z4964⟩,⟨⟨Z992,(R (R Z6974 u88 88) u95 95),Z992,Z992⟩,(R u109 (R u107 Z2129 107) 109),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R (R (R Z5184 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z178,(R (R Z5507 u60 60) u124 124),Z178,Z178⟩,⟨(R Z1302 u90 90),(R (R Z7330 u16 16) u80 80),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u45 Z2336 45),Z3873⟩,⟨⟨Z359,Z5837,Z359,Z359⟩,⟨Z1770,(R Z7574 u88 88),Z1770,Z1770⟩,(R u113 Z2605 113),Z4742⟩,⟨⟨(R u45 Z634 45),(R (R Z6774 u16 16) u80 80),(R u45 Z634 45),(R u45 Z634 45)⟩,Z2017,(R (R Z2994 u90 90) u124 124),Z5036⟩,⟨⟨Z1009,Z7032,Z1009,Z1009⟩,(R u43 Z2211 43),Z3451,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5369 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R Z7190 u88 88),Z1101,Z1101⟩,(R u107 Z2240 107),Z3596⟩,⟨⟨(R u65 Z231 65),(R (R Z5705 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1382,(R (R (R Z7371 u16 16) u80 80) u95 95),Z1382,Z1382⟩,(R Z2457 u16 16),(R (R (R Z4180 u60 60) u78 78) u124 124)⟩,⟨⟨Z459,(R Z5864 u120 120),Z459,Z459⟩,⟨Z1859,(R (R Z7647 u88 88) u92 92),Z1859,Z1859⟩,(R u113 Z2720 113),Z4868⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z6913,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,Z2057,(R u109 Z3150 109),(R Z5072 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5446,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 Z1141 94),(R Z7240 u95 95),(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u45 Z2299 45),Z3688⟩,⟨⟨Z289,(R (R Z5751 u60 60) u124 124),Z289,Z289⟩,⟨(R u94 Z1497 94),(R Z7415 u95 95),(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u113 Z2514 113),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨(R u107 Z545 107),(R (R Z6252 u16 16) u80 80),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u109 Z1931 109),Z7728,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u23 Z2797 23),(R Z4899 u120 120)⟩,⟨⟨(R Z933 u90 90),(R Z6938 u95 95),(R Z933 u90 90),(R Z933 u90 90)⟩,Z2080,Z3211,(R (R Z5144 u78 78) u120 120)⟩⟩,⟨⟨⟨Z158,(R Z5490 u120 120),Z158,Z158⟩,⟨(R u23 Z1205 23),(R (R Z7305 u16 16) u80 80),(R u23 Z1205 23),(R u23 Z1205 23)⟩,(R u109 Z2324 109),Z3762⟩,⟨⟨Z335,(R (R Z5815 u60 60) u124 124),Z335,Z335⟩,⟨(R u23 Z1590 23),Z7479,(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2553 113),Z4688⟩,⟨⟨Z606,Z6442,Z606,Z606⟩,Z1984,(R Z2864 u64 64),Z4997⟩,⟨⟨Z996,(R Z6982 u92 92),Z996,Z996⟩,Z2155,Z3357,(R (R (R Z5190 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z182,(R (R Z5660 u60 60) u124 124),Z182,Z182⟩,⟨(R u26 Z1310 26),(R (R (R Z7336 u16 16) u80 80) u88 88),(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u109 Z2356 109),Z3877⟩,⟨⟨(R Z378 u16 16),(R (R (R Z5847 u60 60) u120 120) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1775,Z7586,Z1775,Z1775⟩,(R u113 Z2617 113),Z4749⟩,⟨⟨(R u109 Z663 109),(R Z6781 u88 88),(R u109 Z663 109),(R u109 Z663 109)⟩,Z2022,Z2999,Z5042⟩,⟨⟨Z1031,(R (R Z7061 u16 16) u80 80),Z1031,Z1031⟩,(R u43 Z2221 43),Z3456,(R (R Z5289 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5300 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z7173 u16 16) u80 80),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u107 Z2226 107),Z3465⟩,⟨⟨Z188,Z5687,Z188,Z188⟩,⟨(R u26 Z1321 26),(R (R (R Z7341 u16 16) u80 80) u88 88),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R Z2381 u78 78),Z3882⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5853 u120 120),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u43 Z1789 43),(R Z7610 u95 95),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2654 u60 60),(R (R Z4796 u60 60) u124 124)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z6801,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z2043,(R u107 Z3045 107),(R (R Z5048 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5401,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1111,(R Z7215 u88 88),Z1111,Z1111⟩,(R u43 Z2246 43),Z3653⟩,⟨⟨Z244,Z5730,Z244,Z244⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R Z7385 u16 16) u80 80),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,(R Z2483 u80 80),(R Z4298 u120 120)⟩,⟨⟨Z489,(R Z5871 u120 120),Z489,Z489⟩,⟨Z1876,(R (R Z7665 u88 88) u95 95),Z1876,Z1876⟩,Z2750,Z4876⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6921 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2062,(R (R Z3180 u30 30) u64 64),(R Z5086 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5456,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1154 23),(R Z7270 u95 95),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u45 Z2308 45),Z3713⟩,⟨⟨(R Z298 u78 78),Z5796,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u96 (R u94 Z1547 94) 96),(R (R Z7426 u88 88) u95 95),(R u96 (R u94 Z1547 94) 96),(R u96 (R u94 Z1547 94) 96)⟩,(R u113 Z2519 113),(R (R Z4544 u60 60) u124 124)⟩,⟨⟨(R u107 Z556 107),(R (R Z6280 u16 16) u80 80),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1964,(R Z7763 u92 92),Z1964,Z1964⟩,(R (R Z2837 u87 87) u120 120),Z4932⟩,⟨⟨(R Z983 u87 87),(R Z6961 u92 92),(R Z983 u87 87),(R Z983 u87 87)⟩,Z2090,Z3237,(R (R Z5168 u78 78) u120 120)⟩⟩,⟨⟨⟨Z165,Z5498,Z165,Z165⟩,⟨Z1220,(R (R (R Z7312 u16 16) u80 80) u95 95),Z1220,Z1220⟩,Z2329,Z3799⟩,⟨⟨(R Z349 u87 87),(R Z5828 u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7523 u92 92) u95 95),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2558 113),(R (R (R Z4712 u60 60) u120 120) u124 124)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z6732 u16 16) u80 80),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1990,(R u113 Z2937 113),Z5010⟩,⟨⟨Z1001,(R Z6997 u92 92),Z1001,Z1001⟩,Z2201,Z3399,Z5214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z7178 u16 16) u80 80) u92 92),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u107 Z2230 107),Z3566⟩,⟨⟨Z192,Z5693,Z192,Z192⟩,⟨(R (R u26 Z1328 26) u30 30),(R (R Z7349 u16 16) u80 80),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,(R u45 (R u43 Z2395 43) 45),Z3886⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z5857 u60 60) u120 120) u124 124),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u107 Z1819 107),(R (R Z7633 u88 88) u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2680 u120 120) u124 124),(R (R Z4810 u60 60) u124 124)⟩,⟨⟨Z724,(R (R Z6885 u16 16) u80 80),Z724,Z724⟩,Z2050,(R u45 Z3115 45),(R (R Z5055 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5410,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,Z7225,Z1128,Z1128⟩,(R u107 Z2269 107),Z3675⟩,⟨⟨Z262,(R Z5739 u120 120),Z262,Z262⟩,⟨(R u26 Z1416 26),(R (R Z7393 u16 16) u80 80),(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u113 Z2507 113),(R Z4356 u120 120)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z6050,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1887,(R Z7682 u88 88),Z1887,Z1887⟩,(R Z2784 u120 120),Z4882⟩,⟨⟨Z883,(R (R Z6928 u16 16) u80 80),Z883,Z883⟩,Z2066,(R u128 (R u94 Z3188 94) 128),(R (R (R Z5099 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5478 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1160 23),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u45 Z2312 45),Z3733⟩,⟨⟨Z309,(R Z5803 u120 120),Z309,Z309⟩,⟨(R u23 Z1583 23),(R Z7434 u92 92),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u49 Z2527 49),Z4616⟩,⟨⟨Z579,Z6342,Z579,Z579⟩,⟨Z1970,(R Z7812 u95 95),Z1970,Z1970⟩,Z2844,Z4955⟩,⟨⟨Z989,Z6969,Z989,Z989⟩,(R Z2101 u120 120),(R u128 (R u96 Z3294 96) 128),(R (R (R Z5175 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z173,(R Z5504 u120 120),Z173,Z173⟩,⟨Z1293,(R (R Z7325 u16 16) u80 80),Z1293,Z1293⟩,(R u45 Z2333 45),Z3831⟩,⟨⟨Z353,(R Z5834 u120 120),Z353,Z353⟩,⟨Z1754,(R (R Z7568 u88 88) u92 92),Z1754,Z1754⟩,(R u113 Z2602 113),(R (R Z4726 u60 60) u124 124)⟩,⟨⟨(R u45 Z625 45),(R (R (R Z6769 u16 16) u80 80) u92 92),(R u45 Z625 45),(R u45 Z625 45)⟩,Z1994,(R u26 Z2964 26),(R Z5032 u120 120)⟩,⟨⟨Z1006,Z7018,Z1006,Z1006⟩,Z2205,Z3434,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5324 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1096,(R (R Z7185 u16 16) u80 80),Z1096,Z1096⟩,(R u107 Z2236 107),Z3589⟩,⟨⟨(R u65 Z225 65),(R Z5698 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1362,(R (R (R Z7357 u16 16) u80 80) u92 92),Z1362,Z1362⟩,(R u109 (R u107 Z2421 107) 109),(R (R Z4112 u60 60) u124 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z5861 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1849,(R Z7641 u88 88),Z1849,Z1849⟩,(R u113 Z2714 113),(R (R Z4846 u60 60) u124 124)⟩,⟨⟨(R Z749 u16 16),(R Z6905 u88 88),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2054,(R u109 Z3143 109),(R (R Z5069 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5415 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 Z1138 94),(R Z7234 u88 88),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u107 Z2275 107),Z3683⟩,⟨⟨Z277,(R (R (R Z5747 u60 60) u120 120) u124 124),Z277,Z277⟩,⟨(R Z1489 u30 30),(R Z7411 u88 88),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2511 113),Z4364⟩,⟨⟨(R u43 Z522 43),(R (R Z6236 u16 16) u80 80),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u109 Z1918 109),(R Z7695 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2789,(R Z4894 u120 120)⟩,⟨⟨(R Z930 u90 90),(R Z6934 u88 88),(R Z930 u90 90),(R Z930 u90 90)⟩,Z2076,(R u128 (R u94 Z3200 94) 128),(R Z5131 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5485 u60 60) u124 124),Z141,Z141⟩,⟨(R u23 Z1164 23),(R (R Z7301 u16 16) u80 80),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u109 Z2316 109),Z3759⟩,⟨⟨Z330,(R (R Z5808 u60 60) u124 124),Z330,Z330⟩,⟨(R u23 Z1587 23),(R Z7449 u92 92),(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u113 Z2550 113),(R (R Z4664 u60 60) u124 124)⟩,⟨⟨Z589,Z6422,Z589,Z589⟩,⟨Z1981,Z7837,Z1981,Z1981⟩,Z2856,Z4965⟩,⟨⟨Z993,(R Z6975 u88 88),Z993,Z993⟩,(R u109 (R u107 Z2139 107) 109),Z3325,(R Z5186 u78 78)⟩⟩,⟨⟨⟨Z179,Z5508,Z179,Z179⟩,⟨(R Z1304 u90 90),(R (R (R Z7332 u16 16) u80 80) u88 88),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u45 Z2337 45),Z3874⟩,⟨⟨Z365,(R Z5839 u120 120),Z365,Z365⟩,⟨Z1771,(R Z7576 u88 88),Z1771,Z1771⟩,(R u113 Z2613 113),Z4743⟩,⟨⟨(R u109 Z657 109),(R (R Z6775 u16 16) u80 80),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2018,(R (R Z2995 u90 90) u124 124),(R Z5038 u120 120)⟩,⟨⟨Z1018,(R (R Z7055 u16 16) u80 80),Z1018,Z1018⟩,(R u43 Z2212 43),Z3452,(R (R Z5265 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5370 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,Z7191,Z1102,Z1102⟩,(R u107 Z2241 107),Z3613⟩,⟨⟨(R u65 Z232 65),(R (R Z5706 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,(R (R (R Z7372 u16 16) u80 80) u95 95),Z1383,Z1383⟩,(R (R Z2458 u16 16) u64 64),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨(R u26 Z471 26),(R (R Z5866 u60 60) u124 124),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1862,(R (R Z7648 u88 88) u92 92),Z1862,Z1862⟩,(R u113 Z2726 113),Z4869⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z6915,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,Z2058,(R u109 Z3151 109),(R Z5079 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5450 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1144 u88 88),Z7244,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u45 Z2300 45),Z3707⟩,⟨⟨(R Z294 u78 78),Z5789,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 Z1498 94),Z7419,(R u94 Z1498 94),(R u94 Z1498 94)⟩,(R u113 Z2515 113),(R (R Z4504 u60 60) u124 124)⟩,⟨⟨(R u107 Z547 107),(R (R (R Z6256 u16 16) u80 80) u92 92),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1939,(R (R Z7744 u92 92) u95 95),Z1939,Z1939⟩,(R u23 Z2807 23),(R (R Z4901 u60 60) u124 124)⟩,⟨⟨(R Z934 u90 90),Z6942,(R Z934 u90 90),(R Z934 u90 90)⟩,Z2082,(R Z3232 u64 64),(R (R (R Z5145 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z159,(R (R Z5491 u60 60) u124 124),Z159,Z159⟩,⟨(R u23 Z1207 23),(R (R Z7307 u16 16) u80 80),(R u23 Z1207 23),(R u23 Z1207 23)⟩,(R u109 Z2325 109),Z3763⟩,⟨⟨Z341,Z5816,Z341,Z341⟩,⟨Z1591,Z7484,Z1591,Z1591⟩,(R u113 Z2554 113),(R (R Z4697 u60 60) u124 124)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z6466 u88 88),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1985,(R u113 Z2921 113),(R (R Z4999 u60 60) u124 124)⟩,⟨⟨Z997,Z6986,Z997,Z997⟩,Z2175,Z3359,(R (R (R Z5191 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z184,(R (R Z5677 u60 60) u124 124),Z184,Z184⟩,⟨(R u26 Z1311 26),(R (R (R Z7337 u16 16) u80 80) u88 88),(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u109 Z2357 109),Z3878⟩,⟨⟨(R Z379 u16 16),(R Z5848 u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1779,(R (R Z7589 u92 92) u95 95),Z1779,Z1779⟩,Z2628,(R (R Z4764 u78 78) u120 120)⟩,⟨⟨(R u109 Z664 109),(R Z6783 u92 92),(R u109 Z664 109),(R u109 Z664 109)⟩,Z2032,(R u43 Z3018 43),(R Z5043 u120 120)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z7065 u16 16) u80 80),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u43 Z2222 43),Z3458,Z5290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5301,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1044 23),(R (R Z7175 u16 16) u80 80),(R u23 Z1044 23),(R u23 Z1044 23)⟩,(R u107 Z2227 107),Z3467⟩,⟨⟨Z189,Z5688,Z189,Z189⟩,⟨(R u26 Z1322 26),(R (R (R Z7343 u16 16) u80 80) u92 92),(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u45 (R u43 Z2383 43) 45),Z3883⟩,⟨⟨(R Z402 u88 88),(R (R Z5854 u60 60) u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u43 Z1793 43),Z7614,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R (R Z2675 u120 120) u124 124),Z4804⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z6819 u88 88) u92 92),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z2044,(R Z3047 u124 124),(R (R (R Z5051 u60 60) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5405 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z7216,Z1114,Z1114⟩,(R u43 Z2247 43),Z3654⟩,⟨⟨Z247,(R (R Z5735 u60 60) u124 124),Z247,Z247⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R Z7388 u16 16) u80 80),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,(R u49 Z2490 49),(R (R Z4302 u60 60) u124 124)⟩,⟨⟨Z500,(R (R Z5872 u60 60) u124 124),Z500,Z500⟩,⟨Z1882,(R Z7669 u88 88),Z1882,Z1882⟩,Z2754,Z4878⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z6922 u16 16) u80 80) u92 92),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2063,(R (R Z3181 u30 30) u64 64),(R Z5087 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5460 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1156 23),Z7288,(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R u45 Z2309 45),Z3719⟩,⟨⟨(R Z299 u78 78),(R Z5798 u120 120),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u96 (R u94 Z1549 94) 96),(R Z7429 u88 88),(R u96 (R u94 Z1549 94) 96),(R u96 (R u94 Z1549 94) 96)⟩,(R u113 Z2521 113),(R Z4606 u120 120)⟩,⟨⟨(R u107 Z557 107),Z6298,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1965,(R Z7764 u92 92),Z1965,Z1965⟩,(R (R Z2838 u87 87) u120 120),(R (R Z4934 u60 60) u124 124)⟩,⟨⟨(R Z984 u87 87),(R Z6963 u95 95),(R Z984 u87 87),(R Z984 u87 87)⟩,Z2093,(R u128 Z3239 128),(R (R (R Z5169 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z166,(R Z5499 u120 120),Z166,Z166⟩,⟨Z1254,(R (R (R Z7320 u16 16) u80 80) u88 88),Z1254,Z1254⟩,(R u45 Z2330 45),Z3826⟩,⟨⟨(R Z350 u87 87),(R (R Z5829 u60 60) u124 124),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7526 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2574,(R Z4716 u120 120)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z6748 u16 16) u80 80),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1991,Z2942,(R Z5025 u120 120)⟩,⟨⟨Z1002,(R Z6999 u92 92),Z1002,Z1002⟩,Z2202,Z3401,(R Z5218 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5308 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1093,(R (R (R Z7180 u16 16) u80 80) u95 95),Z1093,Z1093⟩,(R u107 Z2232 107),Z3569⟩,⟨⟨Z193,(R (R Z5695 u60 60) u124 124),Z193,Z193⟩,⟨(R (R u26 Z1330 26) u30 30),(R (R Z7351 u16 16) u80 80),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,(R u109 (R u107 Z2409 107) 109),(R (R Z4038 u60 60) u124 124)⟩,⟨⟨Z429,(R Z5858 u120 120),Z429,Z429⟩,⟨(R u107 Z1828 107),(R (R Z7635 u88 88) u95 95),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2708 113),Z4811⟩,⟨⟨(R Z746 u16 16),(R (R Z6901 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2051,(R u45 Z3121 45),(R Z5057 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5412 u60 60) u120 120) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 Z1129 94),(R Z7227 u88 88),(R u94 Z1129 94),(R u94 Z1129 94)⟩,(R u107 Z2270 107),Z3677⟩,⟨⟨Z263,(R (R Z5740 u60 60) u124 124),Z263,Z263⟩,⟨Z1421,(R Z7399 u88 88),Z1421,Z1421⟩,(R u113 Z2508 113),(R (R Z4357 u60 60) u124 124)⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z6174,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1888,(R Z7683 u88 88),Z1888,Z1888⟩,Z2785,(R Z4885 u120 120)⟩,⟨⟨Z906,(R (R Z6929 u16 16) u80 80),Z906,Z906⟩,Z2067,(R u128 Z3195 128),(R Z5100 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5481,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1161 23),(R (R Z7296 u16 16) u80 80),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u109 Z2313 109),Z3739⟩,⟨⟨(R u23 Z310 23),(R (R Z5804 u60 60) u124 124),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1584,Z7440,Z1584,Z1584⟩,(R u49 Z2528 49),(R Z4636 u120 120)⟩,⟨⟨(R Z586 u16 16),(R Z6402 u88 88),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1972,(R Z7813 u95 95),Z1972,Z1972⟩,Z2847,Z4957⟩,⟨⟨Z990,(R Z6971 u88 88),Z990,Z990⟩,(R u45 (R u43 Z2103 43) 45),(R u128 (R u96 Z3300 96) 128),(R (R (R Z5180 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z174,(R Z5505 u120 120),Z174,Z174⟩,⟨Z1296,(R (R Z7327 u16 16) u80 80),Z1296,Z1296⟩,(R u45 Z2334 45),Z3861⟩,⟨⟨Z354,(R (R Z5835 u60 60) u124 124),Z354,Z354⟩,⟨Z1755,(R (R Z7570 u88 88) u95 95),Z1755,Z1755⟩,(R u113 Z2603 113),(R (R Z4728 u60 60) u124 124)⟩,⟨⟨(R u45 Z627 45),(R (R (R Z6771 u16 16) u80 80) u95 95),(R u45 Z627 45),(R u45 Z627 45)⟩,Z1995,(R u26 Z2965 26),(R (R Z5033 u60 60) u124 124)⟩,⟨⟨Z1007,Z7023,Z1007,Z1007⟩,Z2206,Z3437,(R (R Z5255 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5360 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1098,(R (R Z7186 u16 16) u80 80),Z1098,Z1098⟩,(R u107 Z2238 107),Z3591⟩,⟨⟨(R u65 Z226 65),(R (R Z5699 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1365,(R (R (R Z7358 u16 16) u80 80) u92 92),Z1365,Z1365⟩,Z2435,(R Z4126 u78 78)⟩,⟨⟨(R u65 Z449 65),Z5862,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1853,(R (R (R Z7644 u88 88) u92 92) u95 95),Z1853,Z1853⟩,(R u113 Z2718 113),Z4852⟩,⟨⟨Z750,Z6906,Z750,Z750⟩,Z2055,(R u109 Z3145 109),(R (R (R Z5070 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5416 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1139 94),(R Z7236 u88 88),(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u107 Z2277 107),Z3684⟩,⟨⟨Z285,(R Z5748 u120 120),Z285,Z285⟩,⟨(R Z1490 u30 30),Z7412,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2512 113),Z4470⟩,⟨⟨(R u43 Z531 43),(R (R Z6244 u16 16) u80 80),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u109 Z1924 109),(R Z7708 u95 95),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2795,(R (R Z4895 u60 60) u124 124)⟩,⟨⟨(R Z931 u90 90),Z6935,(R Z931 u90 90),(R Z931 u90 90)⟩,Z2077,(R u94 Z3202 94),(R (R Z5134 u78 78) u120 120)⟩⟩,⟨⟨⟨Z146,Z5486,Z146,Z146⟩,⟨(R u23 Z1168 23),(R (R Z7302 u16 16) u80 80),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u109 Z2317 109),Z3760⟩,⟨⟨Z331,(R (R (R Z5811 u60 60) u120 120) u124 124),Z331,Z331⟩,⟨Z1588,(R Z7451 u92 92),Z1588,Z1588⟩,(R u113 Z2551 113),(R (R Z4682 u60 60) u124 124)⟩,⟨⟨(R Z590 u16 16),Z6430,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1982,Z2859,Z4991⟩,⟨⟨Z994,(R Z6978 u88 88),Z994,Z994⟩,(R u109 (R u107 Z2140 107) 109),Z3337,(R (R (R (R Z5187 u60 60) u78 78) u120 120) u124 124)⟩⟩,⟨⟨⟨Z180,Z5657,Z180,Z180⟩,⟨(R Z1305 u90 90),(R (R (R (R Z7333 u16 16) u80 80) u88 88) u92 92),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u45 Z2338 45),Z3875⟩,⟨⟨(R Z375 u16 16),(R (R Z5840 u60 60) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1772,(R Z7578 u92 92),Z1772,Z1772⟩,(R u113 Z2614 113),(R Z4747 u120 120)⟩,⟨⟨(R u109 Z659 109),(R (R Z6776 u16 16) u80 80),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2020,(R Z2997 u90 90),(R (R Z5039 u60 60) u124 124)⟩,⟨⟨Z1019,(R (R (R Z7056 u16 16) u80 80) u88 88),Z1019,Z1019⟩,(R u43 Z2213 43),Z3454,(R (R Z5282 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5394 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R Z7192 u92 92),Z1105,Z1105⟩,Z2242,Z3620⟩,⟨⟨(R u65 Z233 65),Z5719,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1400,(R (R (R Z7373 u16 16) u80 80) u95 95),Z1400,Z1400⟩,(R (R Z2459 u16 16) u64 64),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨Z472,(R (R Z5867 u60 60) u124 124),Z472,Z472⟩,⟨Z1863,(R (R Z7650 u88 88) u92 92),Z1863,Z1863⟩,Z2734,Z4871⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R Z6917 u16 16) u80 80),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,Z2059,Z3153,(R Z5080 u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5451 u60 60) u124 124),Z87,Z87⟩,⟨(R u23 Z1149 23),Z7246,(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u45 Z2301 45),Z3708⟩,⟨⟨(R Z295 u78 78),Z5791,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 Z1500 94),Z7421,(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u113 Z2516 113),(R (R Z4541 u60 60) u124 124)⟩,⟨⟨(R u107 Z548 107),(R (R (R Z6262 u16 16) u80 80) u95 95),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1943,(R Z7754 u92 92),Z1943,Z1943⟩,(R Z2834 u120 120),(R (R Z4902 u60 60) u124 124)⟩,⟨⟨(R u23 Z941 23),Z6944,(R u23 Z941 23),(R u23 Z941 23)⟩,Z2084,(R Z3234 u64 64),(R Z5158 u78 78)⟩⟩,⟨⟨⟨Z160,Z5492,Z160,Z160⟩,⟨(R u23 Z1208 23),(R (R (R Z7308 u16 16) u80 80) u88 88),(R u23 Z1208 23),(R u23 Z1208 23)⟩,(R u109 Z2326 109),Z3764⟩,⟨⟨Z344,(R Z5819 u120 120),Z344,Z344⟩,⟨(R u23 Z1592 23),(R (R Z7502 u88 88) u92 92),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2555 113),(R (R Z4699 u60 60) u124 124)⟩,⟨⟨(R Z613 u80 80),(R Z6486 u88 88),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1987,(R u113 Z2924 113),Z5000⟩,⟨⟨Z998,Z6988,Z998,Z998⟩,Z2177,Z3392,Z5201⟩⟩,⟨⟨⟨Z185,Z5682,Z185,Z185⟩,⟨(R u26 Z1315 26),(R (R (R Z7338 u16 16) u80 80) u88 88),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u109 Z2360 109),Z3879⟩,⟨⟨Z380,(R (R Z5850 u60 60) u124 124),Z380,Z380⟩,⟨Z1780,(R Z7593 u92 92),Z1780,Z1780⟩,Z2647,(R (R (R Z4765 u60 60) u78 78) u124 124)⟩,⟨⟨(R Z665 u78 78),Z6788,(R Z665 u78 78),(R Z665 u78 78)⟩,Z2034,(R u107 Z3041 107),(R (R Z5044 u60 60) u124 124)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z7066 u16 16) u80 80),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u43 Z2223 43),Z3460,(R (R Z5295 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19670 ok19670)
