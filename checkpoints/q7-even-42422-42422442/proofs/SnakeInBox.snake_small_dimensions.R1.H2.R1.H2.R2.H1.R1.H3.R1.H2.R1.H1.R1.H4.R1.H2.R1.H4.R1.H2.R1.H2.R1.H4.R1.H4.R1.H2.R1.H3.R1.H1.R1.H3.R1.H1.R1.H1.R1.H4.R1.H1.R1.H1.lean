import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s24295 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6641584550441164013584) (lf 57349) (lf 57349)) (node (lf 3288686629) (lf 14161576004) (lf 3288686629) (lf 3288686629)) (node (lf 114912858284177) (lf 1071953479075741744) (lf 114912858284177) (lf 114912858284177)) (lf 1085498367650955440)) (node (node (lf 2885804043) (lf 136353267253326) (lf 2885804043) (lf 2885804043)) (node (lf 1482805) (lf 130851011411976) (lf 1482805) (lf 1482805)) (node (lf 1007691) (lf 9002812838871671652388) (lf 1007691) (lf 1007691)) (lf 1121530463204868280)) (node (node (lf 7674566190327676371080) (lf 123158187999296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8523358271) (lf 104463000387596) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 8707746001783609655338) (lf 7047258149) (lf 7047258149)) (lf 3326229)) (node (node (lf 125906229469349) (lf 129757338665068) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107668971721) (lf 6789203541226405904404) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 129754720993336) (lf 7449960491) (lf 7449960491)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 8265006115321614434320) (lf 2483134469) (lf 2483134469)) (node (lf 11879637135) (lf 76974940848136) (lf 11879637135) (lf 11879637135)) (node (lf 1728659) (lf 104466222415934) (lf 1728659) (lf 1728659)) (lf 68727329300565)) (node (node (lf 79174300680324) (lf 9150341752166807830558) (lf 79174300680324) (lf 79174300680324)) (node (lf 134702859460787) (lf 828750301762093068) (lf 134702859460787) (lf 134702859460787)) (node (lf 9224371956932425629850) (lf 107763145932836) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 139105067245805)) (node (node (lf 10182981059645083369476) (lf 7600959383852160712768) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115691421857) (lf 846767998940528654) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369543845) (lf 9002839867066505691184) (lf 15369543845) (lf 15369543845)) (lf 3211559)) (node (node (lf 26940786663461) (lf 1099000915631702052) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027415693) (lf 12617678868) (lf 14027415693) (lf 14027415693)) (node (lf 16175177957) (lf 1071984267280367720) (lf 16175177957) (lf 16175177957)) (lf 3309929))) (node (node (node (lf 1105927) (lf 123156577386536) (lf 1105927) (lf 1105927)) (node (lf 1071953479747289230) (lf 6125057697579801018376) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 974919) (lf 1062977066146562152) (lf 974919) (lf 974919)) (lf 136905641074869)) (node (node (lf 1187857) (lf 9150395800859894513704) (lf 1187857) (lf 1187857)) (node (lf 9002839869819446395028) (lf 6494001588452941152268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778271) (lf 936852087726800934) (lf 778271) (lf 778271)) (lf 140204578889967)) (node (node (lf 86871821664394) (lf 122608164077576) (lf 86871821664394) (lf 86871821664394)) (node (lf 1459221259681832964) (lf 828750302298963988) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 62129453998121) (lf 8781587024572645507120) (lf 62129453998121) (lf 62129453998121)) (lf 3277113)) (node (node (lf 57728186064937) (lf 1044951123838697520) (lf 57728186064937) (lf 57728186064937)) (node (lf 1062970472298791052) (lf 1044925284241702948) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16175194319) (lf 130855843250256) (lf 16175194319) (lf 16175194319)) (lf 3408249))) (node (node (node (lf 79791760605864921497911300) (lf 1736788) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16174686377) (lf 8560081958509419560968) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002143725928598) (lf 6789167521225479897124) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114783975)) (node (node (lf 114908697059469) (lf 123157382692916) (lf 114908697059469) (lf 114908697059469)) (node (lf 1116998273120764072) (lf 8560081960708442816524) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1013431976446263456) (lf 6789203553321033809962) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211529)) (node (node (lf 8191210140627843072142) (lf 14161133582) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893165191) (lf 846767999343181844) (lf 13893165191) (lf 13893165191)) (node (lf 136904835899593) (lf 1098981675117740082) (lf 136904835899593) (lf 136904835899593)) (lf 3227973)) (node (node (lf 101716168319113) (lf 1062965522885083192) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412361) (lf 801734202898137130) (lf 53331750412361) (lf 53331750412361)) (lf 62129722499121) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 8855193839290336739344) (lf 1138821) (lf 1138821)) (node (lf 7315218469) (lf 1071986467847127148) (lf 7315218469) (lf 7315218469)) (node (lf 14027399313) (lf 103366039699506) (lf 14027399313) (lf 14027399313)) (lf 16846332147)) (node (node (lf 11476770955) (lf 138552693194836) (lf 11476770955) (lf 11476770955)) (node (lf 29140480991253) (lf 6493920523659648335884) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810635) (lf 8707691955289546227748) (lf 1810635) (lf 1810635)) (lf 1040507)) (node (node (lf 7674638256168252833928) (lf 139650862661696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114341567) (lf 9003074034455920082956) (lf 17114341567) (lf 17114341567)) (node (lf 7852564549) (lf 127554758180906) (lf 7852564549) (lf 7852564549)) (lf 3490077)) (node (node (lf 1026919682362613892) (lf 950357388916310052) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7969930299079227113608) (lf 9002812830075578630164) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 12752224318) (lf 15906726059) (lf 15906726059)) (lf 3408225))) (node (node (node (lf 4630814725) (lf 8855364976076177129488) (lf 4630814725) (lf 4630814725)) (node (lf 16040468623) (lf 846758102933078024) (lf 16040468623) (lf 16040468623)) (node (lf 102762974726248130400632852) (lf 129754989854828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 112434676543674628493180980)) (node (node (lf 9961593097067841052678) (lf 113260301500446) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 103916265447573) (lf 1062937482385784844) (lf 103916265447573) (lf 103916265447573)) (node (lf 8389369941) (lf 129753378816036) (lf 8389369941) (lf 8389369941)) (lf 139104664395965)) (node (node (lf 116558232961156) (lf 8265069192104676802624) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115557171377) (lf 882808890587643918) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040927463) (lf 1044938479454978096) (lf 16040927463) (lf 16040927463)) (lf 3326247)) (node (node (lf 31339370061863) (lf 116011094556710) (lf 31339370061863) (lf 31339370061863)) (node (lf 15906513093) (lf 9003074038853966594068) (lf 15906513093) (lf 15906513093)) (node (lf 1957999) (lf 1099008064067895404) (lf 1957999) (lf 1957999)) (lf 3244397))) (node (node (node (lf 9597689991) (lf 1474612) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 7231862342004387381256) (lf 1450033) (lf 1450033)) (node (lf 1827033) (lf 1071986464424575084) (lf 1827033) (lf 1827033)) (lf 134705544077493)) (node (node (lf 26939175854089) (lf 7600923341861002149928) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737953542185) (lf 6494019602851450667020) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826975) (lf 12617826342) (lf 1826975) (lf 1826975)) (lf 1148553160883421374)) (node (node (lf 19059671052) (lf 116009215295500) (lf 19059671052) (lf 19059671052)) (node (lf 15369576645) (lf 1062937482922655764) (lf 15369576645) (lf 15369576645)) (node (lf 108807456308923179341512744) (lf 127555160834096) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506491)) (node (node (lf 101716168335525) (lf 14966718512) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028331806735) (lf 11007164452) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040911055) (lf 134155988795496) (lf 16040911055) (lf 16040911055)) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 2064508) (lf 92918464454791) (lf 92918464454791)) (node (lf 106114751733905) (lf 8560117987306438590472) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120901717) (lf 93469494558756) (lf 8120901717) (lf 8120901717)) (lf 13872496543863466164312)) (node (node (lf 114910844559503) (lf 7822320306140008218676) (lf 114910844559503) (lf 114910844559503)) (node (lf 1116998273120764072) (lf 97865930522636) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1594336947366314084) (lf 846777896424374314) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3162383)) (node (node (lf 123708011454623) (lf 116011094409236) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120437257) (lf 846770198366470164) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803241) (lf 9003074055346641010738) (lf 136905372803241) (lf 136905372803241)) (lf 3424585)) (node (node (lf 128105521225897) (lf 14161477688) (lf 128105521225897) (lf 128105521225897)) (node (lf 53331750412305) (lf 936842191719497770) (lf 53331750412305) (lf 53331750412305)) (lf 13577312604388730732592) (lf 86871082516496)))) (node (node (node (node (lf 1204363) (lf 105562780467216) (lf 1204363) (lf 1204363)) (node (lf 7315267597) (lf 16376291444) (lf 7315267597) (lf 7315267597)) (node (lf 132506252353737) (lf 1098976176351641650) (lf 132506252353737) (lf 132506252353737)) (lf 9224480056519836713138)) (node (node (lf 11476885643) (lf 136355548954736) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864357) (lf 8707529812508821061644) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056415) (lf 936852087592583204) (lf 2056415) (lf 2056415)) (lf 17114816755)) (node (node (lf 10403094675) (lf 131955220676686) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 738678309348737038) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 6789203556619568693296) (lf 16443580645) (lf 16443580645)) (lf 3473695)) (node (node (lf 161635054714919) (lf 116011094540324) (lf 161635054714919) (lf 161635054714919)) (node (lf 8560262142083443753096) (lf 8707691946493453205524) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846250155) (lf 1071964476071067716) (lf 16846250155) (lf 16846250155)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 113260301500446) (lf 13221568645) (lf 13221568645)) (node (lf 12819193999) (lf 792721504474628104) (lf 12819193999) (lf 12819193999)) (node (lf 8117540287063797563540) (lf 1062953976402378814) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905641320629)) (node (node (lf 9731956871) (lf 139648580960286) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025301) (lf 6567779557548658819084) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843421) (lf 8707628905994274553894) (lf 1843421) (lf 1843421)) (lf 1139548161054572732)) (node (node (lf 116560313360516) (lf 9298239982621621616704) (lf 116560313360516) (lf 116560313360516)) (node (lf 869299194305118384) (lf 1071960074937548814) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577847527) (lf 12617908272) (lf 16577847527) (lf 16577847527)) (lf 3244337)) (node (node (lf 57728185999399) (lf 14966669354) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906513037) (lf 747687708834709540) (lf 15906513037) (lf 15906513037)) (node (lf 13503584177088541573222) (lf 9003074061943710777406) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3342703))) (node (node (node (lf 11208351879) (lf 123157382692916) (lf 11208351879) (lf 11208351879)) (node (lf 4362477585) (lf 6789149491433807593480) (lf 4362477585) (lf 4362477585)) (node (lf 1728711) (lf 15973220462) (lf 1728711) (lf 1728711)) (lf 9150688575524852891828)) (node (node (lf 44531361882121) (lf 9298023796645367906344) (lf 44531361882121) (lf 44531361882121)) (node (lf 1405158271937314856) (lf 7231889365801174908940) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1585320401457348696) (lf 6567833617236861780010) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195139)) (node (node (lf 1288081174635470870) (lf 1098994316951322636) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 15369674949) (lf 6493992585651732906004) (lf 15369674949) (lf 15369674949)) (node (lf 136905372803303) (lf 130853695766576) (lf 136905372803303) (lf 136905372803303)) (lf 3408193)) (node (node (lf 97318121824393) (lf 1062965522482430002) (lf 97318121824393) (lf 97318121824393)) (node (lf 100949364644900102929432590) (lf 828753601639153702) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856946281) (lf 3416479))) (node (node (node (lf 110512261177481) (lf 123158724870216) (lf 110512261177481) (lf 110512261177481)) (node (lf 1080969475564830864) (lf 936852085713534984) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101272277) (lf 7010555471708161441828) (lf 15101272277) (lf 15101272277)) (lf 136905641238745)) (node (node (lf 97317584773261) (lf 8265069185507607035956) (lf 97317584773261) (lf 97317584773261)) (node (lf 172631513251882) (lf 882808890453426188) (lf 172631513251882) (lf 172631513251882)) (node (lf 1925351) (lf 882808892466692138) (lf 1925351) (lf 1925351)) (lf 3326223)) (node (node (lf 123158188531870) (lf 122606553661476) (lf 123158188531870) (lf 123158188531870)) (node (lf 99135754527527676485877768) (lf 6567833605142233874452) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063144) (lf 936852088934760504) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457359)) (node (node (lf 8560118009301034123428) (lf 122609506680912) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843385361) (lf 11409817642) (lf 62127843385361) (lf 62127843385361)) (lf 132507191877809) (lf 109960827043856)))) (node (node (node (node (lf 1409359877) (lf 138548129792016) (lf 1409359877) (lf 1409359877)) (node (lf 12819243179) (lf 6493884492663606050824) (lf 12819243179) (lf 12819243179)) (node (lf 8855446076609906933904) (lf 936849888300892216) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 64329148440629)) (node (node (lf 1140957195) (lf 139654620758136) (lf 1140957195) (lf 1140957195)) (node (lf 103916265447603) (lf 747685508469276684) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728667) (lf 1098981674178215972) (lf 1728667) (lf 1728667)) (lf 1711436586065756268)) (node (node (lf 1220629) (lf 138553498501216) (lf 1220629) (lf 1220629)) (node (lf 1441187619047669808) (lf 103364831592462) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676933) (lf 9002812845468741419056) (lf 15906676933) (lf 15906676933)) (lf 3195173)) (node (node (lf 11342766215) (lf 1044951123033391140) (lf 11342766215) (lf 11342766215)) (node (lf 1925323) (lf 936852086518841364) (lf 1925323) (lf 1925323)) (node (lf 13429788193594314408036) (lf 1062963873886077008) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3228003))) (node (node (node (lf 11074183301) (lf 98967321215016) (lf 11074183301) (lf 11074183301)) (node (lf 16040583335) (lf 936836692550746120) (lf 16040583335) (lf 16040583335)) (node (lf 729159) (lf 1044949473497514064) (lf 729159) (lf 729159)) (lf 139104933028053)) (node (node (lf 10671480971) (lf 98967321215016) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 7231862344203410636812) (lf 134702322458773) (lf 134702322458773)) (node (lf 2072797) (lf 846777896155938854) (lf 2072797) (lf 2072797)) (lf 14093884496544902529118)) (node (node (lf 10671546503) (lf 950340894362599432) (lf 10671546503) (lf 10671546503)) (node (lf 869298094524989600) (lf 747685509006147604) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9076870068535266164902) (lf 8707746005082144538672) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309875)) (node (node (lf 31338833158153) (lf 116011094638640) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906611341) (lf 828752502127525924) (lf 15906611341) (lf 15906611341)) (node (lf 140203907735783) (lf 8781695128555888640080) (lf 140203907735783) (lf 140203907735783)) (lf 3482023))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (node (lf 62126769446929) (lf 6494019600652427411464) (lf 62126769446929) (lf 62126769446929)) (node (lf 2023647) (lf 846768000416923684) (lf 2023647) (lf 2023647)) (lf 16712130803)) (node (node (lf 10035389090457605734408) (lf 8855392010868080934952) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 136902151184565) (lf 6567833600744187363340) (lf 136902151184565) (lf 136902151184565)) (node (lf 1013431976714764496) (lf 8560081977201117233194) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3318163)) (node (node (lf 105014031999119) (lf 950360685974847502) (lf 105014031999119) (lf 105014031999119)) (node (lf 13893181639) (lf 7010501419716539875348) (lf 13893181639) (lf 13893181639)) (node (lf 128108608430249) (lf 9002839868166017318962) (lf 128108608430249) (lf 128108608430249)) (lf 3522881)) (node (node (lf 128104447402121) (lf 14161428530) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297806) (lf 1071947981517602854) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856913457) (lf 3539325))) (node (node (node (lf 900812294115631238) (lf 139651399532616) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16241819827) (lf 1098981672299167752) (lf 16241819827) (lf 16241819827)) (node (lf 16711950553) (lf 6789203550022498926628) (lf 16711950553) (lf 16711950553)) (lf 1121531563521933496)) (node (node (lf 114909770817673) (lf 9298167918430513791028) (lf 114909770817673) (lf 114909770817673)) (node (lf 16913006781) (lf 1071960074803331084) (lf 16913006781) (lf 16913006781)) (node (lf 1876069) (lf 1071960076816597034) (lf 1876069) (lf 1876069)) (lf 3178773)) (node (node (lf 3557105701) (lf 122607493185586) (lf 3557105701) (lf 3557105701)) (node (lf 128107132035269) (lf 7231916391796985692180) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052578913616040) (lf 12617973816) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391829)) (node (node (lf 8560118009301034107016) (lf 1728700) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15101206735) (lf 882802294725836848) (lf 15101206735) (lf 15101206735)) (lf 132506789224625) (lf 131951059927056))))) (node (node (node (node (node (lf 155655) (lf 7084306408210998558736) (lf 155655) (lf 155655)) (node (lf 3288686605) (lf 1062977069569114216) (lf 3288686605) (lf 3288686605)) (node (lf 123709085573265) (lf 1098975076840013872) (lf 123709085573265) (lf 123709085573265)) (lf 1085497268139327664)) (node (node (lf 5033517067) (lf 138552290541646) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579237) (lf 846754804666581004) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696389844770111562) (lf 97867541135396) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 2056315)) (node (node (lf 7674638247921714299016) (lf 131954281152576) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 69823350956063) (lf 107761535320076) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852630117) (lf 107763548586026) (lf 7852630117) (lf 7852630117)) (lf 3375389)) (node (node (lf 98967322140804) (lf 134155385176180) (lf 98967322140804) (lf 98967322140804)) (node (lf 128107132035209) (lf 846774596413046804) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 134152767569976) (lf 16040960235) (lf 16040960235)) (lf 3391835))) (node (node (node (lf 4630618117) (lf 8855301925681393827856) (lf 4630618117) (lf 4630618117)) (node (lf 16040468647) (lf 720654014831771656) (lf 16040468647) (lf 16040468647)) (node (lf 1744981) (lf 107764757299268) (lf 1744981) (lf 1744981)) (lf 68727329169461)) (node (node (lf 1171471) (lf 98966650126366) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 103364831576076) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321749) (lf 114360215797796) (lf 6510321749) (lf 6510321749)) (lf 139105067245757)) (node (node (lf 117110136283283) (lf 8265042170506912530496) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115691389105) (lf 846770197963816974) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449944167) (lf 101166881374256) (lf 7449944167) (lf 7449944167)) (lf 3227943)) (node (node (lf 31338833174565) (lf 14161313828) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906463941) (lf 8707718968091217477652) (lf 15906463941) (lf 15906463941)) (node (lf 16980517101) (lf 1099005865044639848) (lf 16980517101) (lf 16980517101)) (lf 3342697))) (node (node (node (lf 1006706695) (lf 131952670539816) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176731369614) (lf 6493992579054663139336) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 581655) (lf 1071984265401319528) (lf 581655) (lf 581655)) (lf 139104664461525)) (node (node (lf 9346855575561) (lf 105564391079976) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 846767998806310924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843423) (lf 1044938478783889446) (lf 1843423) (lf 1843423)) (lf 1148555360443678942)) (node (node (lf 19059081228) (lf 1044951121154342920) (lf 19059081228) (lf 19059081228)) (node (lf 11953940565910847266820) (lf 103364831641620) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 66527500509225) (lf 114361021104176) (lf 66527500509225) (lf 66527500509225)) (lf 3359035)) (node (node (lf 57727649128457) (lf 1044957720908464176) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062970471896088716) (lf 1062939682751217700) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 17114718443) (lf 8781713156148537688168) (lf 17114718443) (lf 17114718443)) (lf 3424633))) (node (node (node (lf 9740205152082650513412) (lf 1835104) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953460881) (lf 96766150443016) (lf 12953460881) (lf 12953460881)) (node (lf 1777753) (lf 846770199440212004) (lf 1777753) (lf 1777753)) (lf 1144050661371822310)) (node (node (lf 97316511015049) (lf 139650057355316) (lf 97316511015049) (lf 97316511015049)) (node (lf 136352328261812) (lf 9002803818478277361676) (lf 136352328261812) (lf 136352328261812)) (node (lf 843877) (lf 8707664936990316838954) (lf 843877) (lf 843877)) (lf 3227913)) (node (node (lf 8191210140077751713934) (lf 950349691261059092) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035941177416278150) (lf 6494019607249497178132) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835899561) (lf 12617924658) (lf 136904835899561) (lf 136904835899561)) (lf 3260741)) (node (node (lf 128105521160357) (lf 1062972119954849848) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843434569) (lf 828755800662409258) (lf 62127843434569) (lf 62127843434569)) (lf 62129454063665) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 9150341744470226436112) (lf 1204357) (lf 1204357)) (node (lf 7315218445) (lf 1099008065611399276) (lf 7315218445) (lf 7315218445)) (node (lf 16175079633) (lf 936846589766008882) (lf 16175079633) (lf 16175079633)) (lf 16443662515)) (node (node (lf 13624254603) (lf 139652204838996) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 6567707499954620760076) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056413) (lf 9002839860469435924516) (lf 2056413) (lf 2056413)) (lf 17114833147)) (node (node (lf 1204243) (lf 136352864600136) (lf 1204243) (lf 1204243)) (node (lf 140200686117023) (lf 129751768203276) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852564517) (lf 9003074050948594499626) (lf 7852564517) (lf 7852564517)) (lf 3522845)) (node (node (lf 125356406513796) (lf 1004400584444756004) (lf 125356406513796) (lf 125356406513796)) (node (lf 8560226109437932765320) (lf 97866467393556) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846282987) (lf 936856487249707076) (lf 16846282987) (lf 16846282987)) (lf 3440993))) (node (node (node (lf 9463472261) (lf 98966650126366) (lf 9463472261) (lf 9463472261)) (node (lf 12819194023) (lf 738678308946083848) (lf 12819194023) (lf 12819194023)) (node (lf 134704738771141) (lf 130854501482606) (lf 134704738771141) (lf 134704738771141)) (lf 112434676557187076642734132)) (node (node (lf 87420906365067) (lf 116558836432926) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859493557) (lf 1098966279404814348) (lf 134702859493557) (lf 134702859493557)) (node (lf 761941) (lf 134151425392676) (lf 761941) (lf 761941)) (lf 139104127525053)) (node (node (lf 116560313360530) (lf 8855365002464456196160) (lf 116560313360530) (lf 116560313360530)) (node (lf 106115557171361) (lf 936852086116188174) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577798375) (lf 1062952877964492848) (lf 16577798375) (lf 16577798375)) (lf 3391789)) (node (node (lf 26940786663433) (lf 1062965521677123622) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027366541) (lf 129752305074196) (lf 14027366541) (lf 14027366541)) (node (lf 69826572574827) (lf 15839232108) (lf 69826572574827) (lf 69826572574827)) (lf 3162479))) (node (node (node (lf 10134560903) (lf 109963242962996) (lf 10134560903) (lf 10134560903)) (node (lf 4362477609) (lf 8560027915313891016712) (lf 4362477609) (lf 4362477609)) (node (lf 1777863) (lf 1099008062188847212) (lf 1777863) (lf 1777863)) (lf 9298276040563618513108)) (node (node (lf 44531361898505) (lf 8265006128515753967656) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524816023605) (lf 6567806579146423091212) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843297) (lf 107763280150566) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)) (node (node (lf 156136825323532) (lf 122606285062156) (lf 156136825323532) (lf 156136825323532)) (node (lf 13490495621) (lf 1098966279941685268) (lf 13490495621) (lf 13490495621)) (node (lf 108807751456828358694338600) (lf 8781713125362212110384) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522875)) (node (node (lf 92919941079177) (lf 950360688390766642) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556295) (lf 765703206855852070) (lf 61028197556295) (lf 61028197556295)) (node (lf 17114718415) (lf 130857722298476) (lf 17114718415) (lf 17114718415)) (lf 3219847))) (node (node (node (lf 110510650499207) (lf 2080894) (lf 110510650499207) (lf 110510650499207)) (node (lf 132504104607913) (lf 101164197019656) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510288969) (lf 6567833613938326896676) (lf 6510288969) (lf 6510288969)) (lf 13872496543863466033208)) (node (node (lf 88520417976457) (lf 8265042163909842763828) (lf 88520417976457) (lf 88520417976457)) (node (lf 4228276267) (lf 8707691942095406694412) (lf 4228276267) (lf 4228276267)) (node (lf 1892581) (lf 8707691958588081111082) (lf 1892581) (lf 1892581)) (lf 3211535)) (node (node (lf 123708011454609) (lf 1062965520469164052) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259970569) (lf 8707628896098669903892) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 129754318340146) (lf 132506789159081) (lf 132506789159081)) (lf 3244363)) (node (node (lf 128104984289417) (lf 116011228954686) (lf 128104984289417) (lf 128104984289417)) (node (lf 62127843434513) (lf 1044928582776586282) (lf 62127843434513) (lf 62127843434513)) (lf 132507192107241) (lf 92368640737296)))) (node (node (node (node (lf 80273610948740) (lf 116557896908816) (lf 80273610948740) (lf 80273610948740)) (node (lf 7315169293) (lf 720652915320127496) (lf 7315169293) (lf 7315169293)) (node (lf 123709085524113) (lf 11946688562) (lf 123709085524113) (lf 123709085524113)) (lf 2007157)) (node (node (lf 13624500363) (lf 138554572243056) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 9002677717688710758412) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826971) (lf 1044938478649671716) (lf 1826971) (lf 1826971)) (lf 17114816747)) (node (node (lf 12013707411) (lf 139651802185806) (lf 12013707411) (lf 12013707411)) (node (lf 35738356228145) (lf 765699907113009166) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638241477) (lf 7010564485504485965872) (lf 15638241477) (lf 15638241477)) (lf 3490079)) (node (node (lf 1324114368224616454) (lf 1004407181514620964) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1663051) (lf 9002839851673342902292) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1098986073835339844) (lf 15772246187) (lf 15772246187)) (lf 3539297))) (node (node (node (lf 10000375941) (lf 131951999451166) (lf 10000375941) (lf 10000375941)) (node (lf 16040583339) (lf 801728703729385480) (lf 16040583339) (lf 16040583339)) (node (lf 9003002018649834406036) (lf 12751994942) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664576213)) (node (node (lf 113809185431687) (lf 8855337962174994251806) (lf 113809185431687) (lf 113809185431687)) (node (lf 103915996881045) (lf 6789140486433576091660) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980386013) (lf 8560081975002093977638) (lf 16980386013) (lf 16980386013)) (lf 1139548160517701820)) (node (node (lf 2080563219) (lf 9150593983432754987092) (lf 2080563219) (lf 2080563219)) (node (lf 869299194305118368) (lf 1098981672701820942) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911015) (lf 8707718983484380266544) (lf 16040911015) (lf 16040911015)) (lf 3309873)) (node (node (lf 57727112241161) (lf 1004400585250062384) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611397) (lf 765702107344224292) (lf 15906611397) (lf 15906611397)) (node (lf 13503521126143666995278) (lf 129755123646526) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3375473))) (node (node (node (lf 11208417415) (lf 131953475846196) (lf 11208417415) (lf 11208417415)) (node (lf 7583834161) (lf 846767998537875464) (lf 7583834161) (lf 7583834161)) (node (lf 2023635) (lf 16375873652) (lf 2023635) (lf 2023635)) (lf 9298262528114529304756)) (node (node (lf 44533509398541) (lf 9150485872852442087464) (lf 44533509398541) (lf 44533509398541)) (node (lf 11511308769138242388008) (lf 8560054939110678544396) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1585320401457348688) (lf 6789194546121779052586) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227907)) (node (node (lf 1288081174635470862) (lf 14161117196) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 14295801989) (lf 6567779561946705330196) (lf 14295801989) (lf 14295801989)) (node (lf 132506789404841) (lf 134152230699056) (lf 132506789404841) (lf 132506789404841)) (lf 3440961)) (node (node (lf 128104984289447) (lf 1062972119552196658) (lf 128104984289447) (lf 128104984289447)) (node (lf 131405666967695) (lf 103365234393126) (lf 131405666967695) (lf 131405666967695)) (lf 62129856946257) (lf 3441021))) (node (node (node (lf 756683911430455428) (lf 131954818023496) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1466419) (lf 1044938476770623496) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 8560081973902582349860) (lf 14564368585) (lf 14564368585)) (lf 136905641238713)) (node (node (lf 114909770817677) (lf 8265096207105371308084) (lf 114909770817677) (lf 114909770817677)) (node (lf 139101174472885) (lf 936852085981970444) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990887) (lf 936852087995236394) (lf 1990887) (lf 1990887)) (lf 3375377)) (node (node (lf 1008911880453079184) (lf 122606956314666) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595147973) (lf 6789194534027151147028) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855486620552901755048) (lf 1044938479991849016) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244369)) (node (node (lf 8560081976655523119240) (lf 127557510332520) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62128917192721) (lf 801737501433020464) (lf 62128917192721) (lf 62128917192721)) (lf 132507057856721) (lf 113259361976336)))) (node (node (node (node (lf 2483101701) (lf 139647641436176) (lf 2483101701) (lf 2483101701)) (node (lf 11879669903) (lf 846753704886501384) (lf 11879669903) (lf 11879669903)) (node (lf 696403) (lf 1044936279357980728) (lf 696403) (lf 696403)) (lf 68727597867093)) (node (node (lf 139277) (lf 139654889193596) (lf 139277) (lf 139277)) (node (lf 101716973740197) (lf 765699906978791436) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056395) (lf 12617809956) (lf 2056395) (lf 2056395)) (lf 1711436586065756252)) (node (node (lf 5704425491) (lf 139653010145376) (lf 5704425491) (lf 5704425491)) (node (lf 175926222979120) (lf 1062937482520002574) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906676901) (lf 97868346441776) (lf 15906676901) (lf 15906676901)) (lf 3309861)) (node (node (lf 15503532199) (lf 1062965521542905892) (lf 15503532199) (lf 15503532199)) (node (lf 1663115) (lf 1044938477575929876) (lf 1663115) (lf 1663115)) (node (lf 139104396091627) (lf 1071971073140834384) (lf 139104396091627) (lf 139104396091627)) (lf 3178857))) (node (node (node (lf 13221666949) (lf 1376296) (lf 13221666949) (lf 13221666949)) (node (lf 16040386703) (lf 1044923083607834632) (lf 16040386703) (lf 16040386703)) (node (lf 974937) (lf 1062963872007028816) (lf 974937) (lf 974937)) (lf 139104933028021)) (node (node (lf 10671480967) (lf 7379508369780556333096) (lf 10671480967) (lf 10671480967)) (node (lf 6936804533563976614036) (lf 9002749775282748817420) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 794719) (lf 8560118003799113007142) (lf 794719) (lf 794719)) (lf 14093884496544902398014)) (node (node (lf 86871553228934) (lf 950349690455752712) (lf 86871553228934) (lf 86871553228934)) (node (lf 1613893) (lf 765699907515662356) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 107763951239216) (lf 1908841) (lf 1908841)) (lf 3326259)) (node (node (lf 57728185999397) (lf 950363986791481392) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062970472298791108) (lf 103365100175396) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16175194343) (lf 127557308317776) (lf 16175194343) (lf 16175194343)) (lf 3277173))) (node (node (node (lf 40134926016521) (lf 1572928) (lf 40134926016521) (lf 40134926016521)) (node (lf 11216124835161333628944) (lf 846770197561163784) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 2023623) (lf 8560036937906308562980) (lf 2023623) (lf 2023623)) (lf 17114800375)) (node (node (lf 79724190736521) (lf 9150666016837537234984) (lf 79724190736521) (lf 79724190736521)) (node (lf 136901614280873) (lf 6789194529629104635916) (lf 136901614280873) (lf 136901614280873)) (node (lf 8302034753247350751392) (lf 8707655929791062081578) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326211)) (node (node (lf 8191075032088930599054) (lf 116011094360078) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503794375) (lf 8707601874500905631764) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803301) (lf 101167015591986) (lf 136905372803301) (lf 136905372803301)) (lf 3547567)) (node (node (lf 101716705222821) (lf 14966734898) (lf 101716705222821) (lf 101716705222821)) (node (lf 8781650092566125265038) (lf 1098969579281874982) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856716849) (lf 3359103))) (node (node (node (lf 900812294115631236) (lf 116562057658446) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 133052988022930) (lf 12617580552) (lf 133052988022930) (lf 133052988022930)) (node (lf 16711885001) (lf 846774597486788644) (lf 16711885001) (lf 16711885001)) (lf 1121531563521802424)) (node (node (lf 114910844559497) (lf 9150666023434607001652) (lf 114910844559497) (lf 114910844559497)) (node (lf 16912982196) (lf 1098981672567603212) (lf 16912982196) (lf 16912982196)) (node (lf 7315726437) (lf 1098981674580869162) (lf 7315726437) (lf 7315726437)) (lf 3195157)) (node (node (lf 6778331173) (lf 14161510560) (lf 6778331173) (lf 6778331173)) (node (lf 114912455598217) (lf 8707655917696434176020) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 8707718987882426777656) (lf 1925227) (lf 1925227)) (lf 3424597)) (node (node (lf 1400875) (lf 1827004) (lf 1400875) (lf 1400875)) (node (lf 16174948559) (lf 936845490254381104) (lf 16174948559) (lf 16174948559)) (lf 1085498367919587536) (lf 136349106503696))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7822176171160722800656) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7315267627) (lf 15570985064) (lf 7315267627) (lf 7315267627)) (node (lf 15101206729) (lf 11812470832) (lf 15101206729) (lf 15101206729)) (lf 1990771)) (node (node (lf 9597722763) (lf 123159530176596) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579221) (lf 720657313635139596) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827037) (lf 846777896021721124) (lf 1827037) (lf 1827037)) (lf 8523849851)) (node (node (lf 7674638256168252850316) (lf 136352327729216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341855) (lf 114358605185036) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 114360618450986) (lf 7315693637) (lf 7315693637)) (lf 3391773)) (node (node (lf 125356406538405) (lf 1728672) (lf 125356406538405) (lf 125356406538405)) (node (lf 128107668906121) (lf 7010564470111323176980) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846266603) (lf 882809993186279486) (lf 16846266603) (lf 16846266603)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 9150449830861283524624) (lf 2483200005) (lf 2483200005)) (node (lf 12819243151) (lf 846754804398145544) (lf 12819243151) (lf 12819243151)) (node (lf 64327135043605) (lf 114361827065936) (lf 64327135043605) (lf 64327135043605)) (lf 112434676557187077582389300)) (node (node (lf 43432789811215) (lf 105563719991326) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322573477) (lf 882793497290637324) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389402717) (lf 127554355527716) (lf 8389402717) (lf 8389402717)) (lf 139105067180221)) (node (node (lf 117110136283269) (lf 8855337980866691924032) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691389089) (lf 846773496498749454) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047274535) (lf 882808892869345328) (lf 7047274535) (lf 7047274535)) (lf 3260711)) (node (node (lf 22542605918217) (lf 14966620196) (lf 22542605918217) (lf 22542605918217)) (node (lf 13624713357) (lf 104463537258516) (lf 13624713357) (lf 13624713357)) (node (lf 16980484325) (lf 15570796648) (lf 16980484325) (lf 16980484325)) (lf 3178861))) (node (node (node (lf 2617319431) (lf 136350717116456) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176731336846) (lf 6789140484234552836104) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 974871) (lf 1099005863165591656) (lf 974871) (lf 974871)) (lf 139104664461493)) (node (node (lf 26939175854093) (lf 136350717116456) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424645268) (lf 8560036924712169029644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827023) (lf 1071960076548161574) (lf 1827023) (lf 1827023)) (lf 1148555360443547838)) (node (node (lf 156136825323532) (lf 1062965519663857672) (lf 156136825323532) (lf 156136825323532)) (node (lf 1459221260487139332) (lf 936836693356052500) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 108807751488355205487820872) (lf 8707908134668730171440) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3391803)) (node (node (lf 57728185999369) (lf 1098994319367241776) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472298741900) (lf 1071946882005975076) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16040943823) (lf 129757942218856) (lf 16040943823) (lf 16040943823)) (lf 3449251))) (node (node (node (lf 9740205152083120300038) (lf 1966192) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16174817457) (lf 846774595607740424) (lf 16174817457) (lf 16174817457)) (node (lf 6510288981) (lf 7010528450110397169700) (lf 6510288981) (lf 6510288981)) (lf 2039929)) (node (node (lf 97317584773263) (lf 8265006135112823734324) (lf 97317584773263) (lf 97317584773263)) (node (lf 136351858458792) (lf 96766418878476) (lf 136351858458792) (lf 136351858458792)) (node (lf 876645) (lf 9002812842170206535722) (lf 876645) (lf 876645)) (lf 3293449)) (node (node (lf 106113677910161) (lf 950356288330924052) (lf 106113677910161) (lf 106113677910161)) (node (lf 1646665) (lf 6567806583544469602324) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 8707718984583891894322) (lf 128108474212521) (lf 128108474212521)) (lf 3293509)) (node (node (lf 128104447385737) (lf 1098994319904112696) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523123217) (lf 103365502828586) (lf 44535523123217) (lf 44535523123217)) (lf 13577312605488510795824) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 9297915697060171284496) (lf 1138823) (lf 1138823)) (node (lf 3288637453) (lf 15839518828) (lf 3288637453) (lf 3288637453)) (node (lf 15101206673) (lf 1044932980823097394) (lf 15101206673) (lf 15101206673)) (lf 16577880243)) (node (node (lf 10403045515) (lf 136354475212896) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412501) (lf 6789068428839538032652) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810587) (lf 101166076067876) (lf 1810587) (lf 1810587)) (lf 16980599027)) (node (node (lf 3422724115) (lf 139651399532616) (lf 3422724115) (lf 3422724115)) (node (lf 17114325151) (lf 134149814779916) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 129753781469226) (lf 6778560549) (lf 6778560549)) (lf 3359007)) (node (node (lf 1368103) (lf 950360687451242532) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 846777894947979284) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 1044942878306795588) (lf 16040943819) (lf 16040943819)) (lf 3473761))) (node (node (node (lf 10000343173) (lf 1294366) (lf 10000343173) (lf 10000343173)) (node (lf 11476983951) (lf 747685508200841224) (lf 11476983951) (lf 11476983951)) (node (lf 134704470204565) (lf 134153036365940) (lf 134704470204565) (lf 134704470204565)) (lf 139104933028083)) (node (node (lf 9731956875) (lf 123155906297886) (lf 9731956875) (lf 9731956875)) (node (lf 101716973625493) (lf 10738565132) (lf 101716973625493) (lf 101716973625493)) (node (lf 1024093) (lf 6494019617145101828134) (lf 1024093) (lf 1024093)) (lf 1139548161054703836)) (node (node (lf 954862087049461892) (lf 9298086860234290741312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115557105825) (lf 1044938477173276686) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638257863) (lf 1071960077219250224) (lf 15638257863) (lf 15638257863)) (lf 3457325)) (node (node (lf 57727649128487) (lf 14161330214) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906611409) (lf 130851816718356) (lf 15906611409) (lf 15906611409)) (node (lf 69826572574823) (lf 15973449838) (lf 69826572574823) (lf 69826572574823)) (lf 3244399))) (node (node (node (lf 11208302727) (lf 113261777895476) (lf 11208302727) (lf 11208302727)) (node (lf 3288670225) (lf 90169080578056) (lf 3288670225) (lf 3288670225)) (node (lf 2023641) (lf 15839002732) (lf 2023641) (lf 2023641)) (lf 9298276040563618513076)) (node (node (lf 44533509398543) (lf 8855301938875533361192) (lf 44533509398543) (lf 44533509398543)) (node (lf 66524279119913) (lf 6789167508031340363788) (lf 66524279119913) (lf 66524279119913)) (node (lf 12986944728738600517712) (lf 127554489745446) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162371)) (node (node (lf 1302559) (lf 950360685840629772) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 10738630676) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751488355205487591464) (lf 9003074054247129382960) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3350935)) (node (node (lf 128104447402149) (lf 1004403883919212594) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465414) (lf 792724804620124198) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9372026984762366017742) (lf 134156257230956) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3375485))) (node (node (node (lf 110512261111943) (lf 113263120072776) (lf 110512261111943) (lf 110512261111943)) (node (lf 132503030800529) (lf 855787292420718600) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120967257) (lf 6789194542823244169252) (lf 8120967257) (lf 8120967257)) (lf 13872496543862660726840)) (node (node (lf 97316510998665) (lf 8855337974269622157364) (lf 97316510998665) (lf 97316510998665)) (node (lf 172631513350194) (lf 9002839847275296391180) (lf 172631513350194) (lf 172631513350194)) (node (lf 1925349) (lf 9002839863767970807850) (lf 1925349) (lf 1925349)) (lf 3244303)) (node (node (lf 105563922088080) (lf 14161182740) (lf 105563922088080) (lf 105563922088080)) (node (lf 57729796874249) (lf 9002776801278559600660) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 134152364916786) (lf 136904835670185) (lf 136904835670185)) (lf 3359055)) (node (node (lf 128105521160329) (lf 116011631607876) (lf 128105521160329) (lf 128105521160329)) (node (lf 62128917192777) (lf 1062942981286101034) (lf 62128917192777) (lf 62128917192777)) (lf 132507192107217) (lf 98965710602256)))) (node (node (node (node (lf 1089541) (lf 123154966773776) (lf 1089541) (lf 1089541)) (node (lf 1351139265060618276) (lf 6124949611188743929864) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 132505178546321) (lf 103366442352696) (lf 132505178546321) (lf 132505178546321)) (lf 68727597867123)) (node (node (lf 7453250302387237781643) (lf 139654083887216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 81373255860236) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728715) (lf 1062952877159186468) (lf 1728715) (lf 1728715)) (lf 1144052860663513322)) (node (node (lf 12013723795) (lf 123159530176596) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028280) (lf 792721504877281294) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241445) (lf 7231925414389403238448) (lf 15638241445) (lf 15638241445)) (lf 3522847)) (node (node (lf 1324114368224616454) (lf 950367284521107492) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1486246156383641610) (lf 101165002326036) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1941613) (lf 13154877508) (lf 1941613) (lf 1941613)) (lf 3162467))) (node (node (node (lf 11074117765) (lf 136350046027806) (lf 11074117765) (lf 11074117765)) (node (lf 16040419471) (lf 828750301493657608) (lf 16040419471) (lf 16040419471)) (node (lf 9002984002601856041108) (lf 1062957274937262148) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664576181)) (node (node (lf 10671497359) (lf 9150485867354883948574) (lf 10671497359) (lf 10671497359)) (node (lf 134702859460773) (lf 846766899294666764) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810645) (lf 96768163708966) (lf 1810645) (lf 1810645)) (lf 9335178535360133824700)) (node (node (lf 2080563207) (lf 9298167936022699835476) (lf 2080563207) (lf 2080563207)) (node (lf 869299194305052832) (lf 12617629710) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16577781927) (lf 9002866888664269963312) (lf 16577781927) (lf 16577781927)) (lf 3162419)) (node (node (lf 26940786647049) (lf 950360688256548912) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832672909) (lf 792723705108496420) (lf 14832672909) (lf 14832672909)) (node (lf 140203907735787) (lf 129755526299716) (lf 140203907735787) (lf 140203907735787)) (lf 3408241))) (node (node (node (lf 13356032135) (lf 136351522422836) (lf 13356032135) (lf 13356032135)) (node (lf 7583703057) (lf 8560036922513145774088) (lf 7583703057) (lf 7583703057)) (node (lf 1728663) (lf 6494001601647080685604) (lf 1728663) (lf 1728663)) (lf 9298276040562678857908)) (node (node (lf 44533509398537) (lf 8855364989270316662824) (lf 44533509398537) (lf 44533509398537)) (node (lf 1405189058262892584) (lf 9002776796880513089548) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1585320401457315920) (lf 846773498377797674) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3252619)) (node (node (lf 88521357582479) (lf 14966423564) (lf 88521357582479) (lf 88521357582479)) (node (lf 1026937276696404100) (lf 6789140490831622602772) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 136904835915977) (lf 846777896961245234) (lf 136904835915977) (lf 136904835915977)) (lf 3473729)) (node (node (lf 101716168335497) (lf 1098994319501459506) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092566125297862) (lf 1044926383753330726) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856946225) (lf 3473789))) (node (node (node (lf 900799099506311300) (lf 136352864600136) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1378164161628233746) (lf 1062952875280138248) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 16711885013) (lf 9002803831672416895012) (lf 16711885013) (lf 16711885013)) (lf 136904835801273)) (node (node (lf 114910844559501) (lf 9150539922645040398388) (lf 114910844559501) (lf 114910844559501)) (node (lf 12886450356) (lf 1044938477039058956) (lf 12886450356) (lf 12886450356)) (node (lf 1990891) (lf 1044938479052324906) (lf 1990891) (lf 1990891)) (lf 3408145)) (node (node (lf 123158188531856) (lf 122607358967856) (lf 123158188531856) (lf 123158188531856)) (node (lf 128107132035271) (lf 846773496901402644) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150634525732254580904) (lf 1071960077756121144) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293521)) (node (node (lf 8560118005452542083208) (lf 129756533588076) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12396716465226540187664) (lf 828759099197292592) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 132507057856689) (lf 116557896908816)))) (node (node (node (node (lf 4630585349) (lf 7379562399781945344016) (lf 4630585349) (lf 4630585349)) (node (lf 16040468651) (lf 7231754255613330292744) (lf 16040468651) (lf 16040468651)) (node (lf 1745107) (lf 1098979474886524984) (lf 1745107) (lf 1745107)) (lf 68727597867061)) (node (node (lf 9731940491) (lf 7379454321087469649950) (lf 9731940491) (lf 9731940491)) (node (lf 134702591025331) (lf 792721504743063564) (lf 134702591025331) (lf 134702591025331)) (node (lf 1663131) (lf 8707718976887310499876) (lf 1663131) (lf 1663131)) (lf 1711436586065690716)) (node (node (lf 5704425477) (lf 139654620758136) (lf 5704425477) (lf 5704425477)) (node (lf 106115691421881) (lf 1098966279539032078) (lf 106115691421881) (lf 106115691421881)) (node (lf 16443547845) (lf 7010591507102250238000) (lf 16443547845) (lf 16443547845)) (lf 3326245)) (node (node (lf 126455112851590) (lf 1071972720797663268) (lf 126455112851590) (lf 126455112851590)) (node (lf 13893197963) (lf 1062952876085444628) (lf 13893197963) (lf 13893197963)) (node (lf 16980484331) (lf 13960183888) (lf 16980484331) (lf 16980484331)) (lf 3211625))) (node (node (node (lf 13221798021) (lf 109962437656616) (lf 13221798021) (lf 13221798021)) (node (lf 855780697633505422) (lf 1062937482117349384) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 729111) (lf 1098992669026058320) (lf 729111) (lf 729111)) (lf 136905641205973)) (node (node (lf 13892837519) (lf 7822230227550390878248) (lf 13892837519) (lf 13892837519)) (node (lf 9002857885867424759972) (lf 90169349013516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778319) (lf 855787294433984550) (lf 778319) (lf 778319)) (lf 14093884496544365527102)) (node (node (lf 10671579283) (lf 950360685572194312) (lf 10671579283) (lf 10671579283)) (node (lf 1459221260487163973) (lf 792721505279934484) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 66528037642313) (lf 8560226095687728234544) (lf 66528037642313) (lf 66528037642313)) (lf 3522869)) (node (node (lf 57727112224777) (lf 950367285326413872) (lf 57727112224777) (lf 57727112224777)) (node (lf 990906280788394124) (lf 882795697656070180) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 140203907735759) (lf 8781713142954398154832) (lf 140203907735759) (lf 140203907735759)) (lf 3342709))) (node (node (node (lf 9740061023700435124228) (lf 1638472) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12953460905) (lf 8707628889501600137224) (lf 12953460905) (lf 12953460905)) (node (lf 1630359) (lf 91270471270436) (lf 1630359) (lf 1630359)) (lf 16712130791)) (node (node (lf 88520417992845) (lf 9372062974519473537064) (lf 88520417992845) (lf 88520417992845)) (node (lf 136902151184553) (lf 846773496364531724) (lf 136902151184553) (lf 136902151184553)) (node (lf 1013431976714764448) (lf 9002803834970951778346) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 122608164126734) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512007) (lf 9002749779680795328532) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388489) (lf 882808893003563058) (lf 132506789388489) (lf 132506789388489)) (lf 3178821)) (node (node (lf 97318121808009) (lf 116011094704184) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092016033906830) (lf 11141382182) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129722695761) (lf 3383707))) (node (node (node (lf 1006739467) (lf 123159127523406) (lf 1006739467) (lf 1006739467)) (node (lf 133052988022930) (lf 114358336749576) (lf 133052988022930) (lf 133052988022930)) (node (lf 761931) (lf 7010564478907416199204) (lf 761931) (lf 761931)) (lf 9187586568371679461560)) (node (node (lf 114910844690577) (lf 109964048269376) (lf 114910844690577) (lf 114910844690577)) (node (lf 1564735) (lf 12617613324) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 12617859114) (lf 7852597349) (lf 7852597349)) (lf 3277077)) (node (node (lf 10773348927599102173188) (lf 14966816928) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 128107668906181) (lf 9002803822876323872788) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 104465953177656) (lf 7449976939) (lf 7449976939)) (lf 3490133)) (node (node (lf 15771984011) (lf 14161526846) (lf 15771984011) (lf 15771984011)) (node (lf 14027448465) (lf 1044931881311469616) (lf 14027448465) (lf 14027448465)) (lf 1085498367919587504) (lf 138548129792016))))) (node (node (node (node (node (lf 1106053) (lf 8264898028930557345808) (lf 1106053) (lf 1106053)) (node (lf 2885984269) (lf 15571083368) (lf 2885984269) (lf 2885984269)) (node (lf 16174948553) (lf 828760198708920370) (lf 16174948553) (lf 16174948553)) (lf 7852679219)) (node (node (lf 10403029131) (lf 131955623329876) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864371) (lf 6272559594774731063308) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810643) (lf 8560118002699601379364) (lf 1810643) (lf 1810643)) (lf 1024123)) (node (node (lf 7674638256168252850312) (lf 138551351017536) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12953575583) (lf 127552744914956) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 8707908131370195288106) (lf 7315693605) (lf 7315693605)) (lf 3440925)) (node (node (lf 125355601207428) (lf 950350791846445092) (lf 125355601207428) (lf 125355601207428)) (node (lf 8560262142083443769540) (lf 8707664924895688933396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 1044939579771912254) (lf 15906726091) (lf 15906726091)) (lf 3375457))) (node (node (node (lf 4630683653) (lf 9371810759746200797200) (lf 4630683653) (lf 4630683653)) (node (lf 16040583345) (lf 720657313366704136) (lf 16040583345) (lf 16040583345)) (node (lf 102762974726248130400632900) (lf 127555966599272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 112434528969722038816768052)) (node (node (lf 9961593089371192508422) (lf 109961766567966) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103916265447589) (lf 1044923083876270092) (lf 103916265447589) (lf 103916265447589)) (node (lf 794717) (lf 9003074047650059616292) (lf 794717) (lf 794717)) (lf 139104664527037)) (node (node (lf 98966046916740) (lf 9298059838636526469184) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115691323553) (lf 846777894545326094) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449927719) (lf 936852088397889584) (lf 7449927719) (lf 7449927719)) (lf 3309863)) (node (node (lf 57727112241189) (lf 950360687585460262) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906463885) (lf 127553281785876) (lf 15906463885) (lf 15906463885)) (node (lf 1135039063399416036) (lf 1071986466303623276) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195245))) (node (node (node (lf 2617368583) (lf 138549740404776) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176328683662) (lf 846766899026231304) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1777875) (lf 15570567272) (lf 1777875) (lf 1777875)) (lf 139104664330421)) (node (node (lf 44531361898509) (lf 139649252048936) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515577) (lf 91268860657676) (lf 1515577) (lf 1515577)) (node (lf 2089183) (lf 1098981674312433702) (lf 2089183) (lf 2089183)) (lf 1148555359906676926)) (node (node (lf 19059671060) (lf 950340894631034892) (lf 19059671060) (lf 19059671060)) (node (lf 14295834821) (lf 1044923084413141012) (lf 14295834821) (lf 14295834821)) (node (lf 108807751488355205487820840) (lf 8781695110963702595632) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3473723)) (node (node (lf 97318121824421) (lf 14161412144) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 1098968479770247204) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 130857453863016) (lf 17114718439) (lf 17114718439)) (lf 3506553))) (node (node (node (lf 9740205152083120300036) (lf 2031736) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16174686353) (lf 846777894142672904) (lf 16174686353) (lf 16174686353)) (node (lf 5973385289) (lf 9002776810074652622884) (lf 5973385289) (lf 5973385289)) (lf 66528306077753)) (node (node (lf 114909770817679) (lf 7600959377255090946100) (lf 114909770817679) (lf 114909770817679)) (node (lf 136352328261800) (lf 8707664920497642422284) (lf 136352328261800) (lf 136352328261800)) (node (lf 942183) (lf 97867943788586) (lf 942183) (lf 942183)) (lf 3326217)) (node (node (lf 123705863954577) (lf 950360686377500692) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729796874309) (lf 6789167512429386874900) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803273) (lf 127555295051826) (lf 136905372803273) (lf 136905372803273)) (lf 3342661)) (node (node (lf 101716705222793) (lf 1099000916973879352) (lf 101716705222793) (lf 101716705222793)) (node (lf 62128917192783) (lf 882798996190953514) (lf 62128917192783) (lf 62128917192783)) (lf 13577312605488242360368) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 98965710602256) (lf 1204359) (lf 1204359)) (node (lf 7315267621) (lf 15973736558) (lf 7315267621) (lf 7315267621)) (node (lf 16174948497) (lf 1062947379332612146) (lf 16174948497) (lf 16174948497)) (lf 16846315699)) (node (node (lf 11476787339) (lf 138553498501216) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 846758103201513484) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827019) (lf 882808892064038948) (lf 1827019) (lf 1827019)) (lf 16980599019)) (node (node (lf 10134659219) (lf 116562057658446) (lf 10134659219) (lf 10134659219)) (node (lf 139650863194270) (lf 720657313769357326) (lf 139650863194270) (lf 139650863194270)) (node (lf 15906709733) (lf 134151828045866) (lf 15906709733) (lf 15906709733)) (lf 3408159)) (node (node (lf 161630893957126) (lf 1004403882979688484) (lf 161630893957126) (lf 161630893957126)) (node (lf 8560262142083443769480) (lf 7010591491709087449108) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 1062957276816310340) (lf 16040943787) (lf 16040943787)) (lf 3490145))) (node (node (node (lf 11074084997) (lf 109961766567966) (lf 11074084997) (lf 11074084997)) (node (lf 16040419495) (lf 765699906710355976) (lf 16040419495) (lf 16040419495)) (node (lf 9003002018649834406084) (lf 1540256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905641320661)) (node (node (lf 87420906365063) (lf 136350046027806) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702591025317) (lf 6272631652368769122316) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101305045) (lf 846770199574429734) (lf 15101305045) (lf 15101305045)) (lf 1139548161054703804)) (node (node (lf 954862087049461892) (lf 8855446067257749012544) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288670369) (lf 1062952875682791438) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638257831) (lf 1098981674983522352) (lf 15638257831) (lf 15638257831)) (lf 3178801)) (node (node (lf 31338833174537) (lf 14161362986) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832771213) (lf 134150351650836) (lf 14832771213) (lf 14832771213)) (node (lf 69826572574799) (lf 16376103028) (lf 69826572574799) (lf 69826572574799)) (lf 3285391))) (node (node (node (lf 13355786375) (lf 116560312827956) (lf 13355786375) (lf 13355786375)) (node (lf 7583703081) (lf 6494001586253917896712) (lf 7583703081) (lf 7583703081)) (node (lf 1777815) (lf 1099009161700474990) (lf 1777815) (lf 1777815)) (lf 9298276040563618382004)) (node (node (lf 26939175837705) (lf 9150449844055423057960) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524816023593) (lf 846770197829599244) (lf 66524816023593) (lf 66524816023593)) (node (lf 12986944728738600517712) (lf 129753513033766) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3187075)) (node (node (lf 1288081172555022350) (lf 116011094343692) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 117111478853765) (lf 6272631656766815633428) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807751488355205353373736) (lf 129754184122416) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375425)) (node (node (lf 101716705222823) (lf 116011094655026) (lf 101716705222823) (lf 101716705222823)) (node (lf 100948774286038799349235726) (lf 801732003874881574) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974385) (lf 134156391448686) (lf 1974385) (lf 1974385)) (lf 3391869))) (node (node (node (lf 92918464454789) (lf 116561655005256) (lf 92918464454789) (lf 92918464454789)) (node (lf 132504104607889) (lf 882808890184990728) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901705) (lf 846773497975144484) (lf 8120901705) (lf 8120901705)) (lf 136905775456441)) (node (node (lf 114908697043081) (lf 9150485879449511854132) (lf 114908697043081) (lf 114908697043081)) (node (lf 172631513350186) (lf 101164465455116) (lf 172631513350186) (lf 172631513350186)) (node (lf 1990885) (lf 101166478721066) (lf 1990885) (lf 1990885)) (lf 3293455)) (node (node (lf 123156108132496) (lf 116009483894820) (lf 123156108132496) (lf 123156108132496)) (node (lf 99135754527527676485877828) (lf 93468420816916) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052579048063176) (lf 882808893406216248) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440975)) (node (node (lf 6789194545579406164104) (lf 116012436914256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 53331750363153) (lf 1098971778305130538) (lf 53331750363153) (lf 53331750363153)) (lf 132507192074417) (lf 1179664)))) (node (node (node (node (lf 872488965) (lf 136349106503696) (lf 872488965) (lf 872488965)) (node (lf 11879669927) (lf 6272523563778688778248) (lf 11879669927) (lf 11879669927)) (node (lf 132506252353681) (lf 855785095008075832) (lf 132506252353681) (lf 132506252353681)) (lf 68727329415253)) (node (node (lf 1155085) (lf 138555109113976) (lf 1155085) (lf 1155085)) (node (lf 11363716797751741415444) (lf 738678309214519308) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2056403) (lf 1071960076413943844) (lf 2056403) (lf 2056403)) (lf 2072701)) (node (node (lf 12013756563) (lf 139652204838996) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028272) (lf 828750301896310798) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443613413) (lf 8707664940288851722288) (lf 16443613413) (lf 16443613413)) (lf 3178789)) (node (node (lf 161635054706694) (lf 950373881590972452) (lf 161635054706694) (lf 161635054706694)) (node (lf 1695947) (lf 882808890990297108) (lf 1695947) (lf 1695947)) (node (lf 8389533805) (lf 1044949475376562256) (lf 8389533805) (lf 8389533805)) (lf 3195235))) (node (node (node (lf 13221601413) (lf 138549069316126) (lf 13221601413) (lf 13221601413)) (node (lf 12819161231) (lf 103364831543304) (lf 12819161231) (lf 12819161231)) (node (lf 9003002017000365523092) (lf 13154648132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104933028069)) (node (node (lf 13892722831) (lf 9150666011339979096094) (lf 13892722831) (lf 13892722831)) (node (lf 134702859460757) (lf 7010501415318493364236) (lf 134702859460757) (lf 134702859460757)) (node (lf 16980353237) (lf 846774597621006374) (lf 16980353237) (lf 16980353237)) (lf 1139544861982818492)) (node (node (lf 10671546515) (lf 9298276029010826690656) (lf 10671546515) (lf 10671546515)) (node (lf 869299194036617376) (lf 738678309751390228) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15503777959) (lf 104465416306736) (lf 15503777959) (lf 15503777959)) (lf 3195187)) (node (node (lf 57727649128485) (lf 1004403883784994864) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906414733) (lf 801730904363253796) (lf 15906414733) (lf 15906414733)) (node (lf 16175194347) (lf 8707908152260916215888) (lf 16175194347) (lf 16175194347)) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 138550545711156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446953) (lf 91268592222216) (lf 62126769446953) (lf 62126769446953)) (node (lf 1827015) (lf 6789149506826970382372) (lf 1827015) (lf 1827015)) (lf 8523817079)) (node (node (lf 10035389090457605750796) (lf 9150512894450206359592) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106115288703145) (lf 93467883945996) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709622460577) (lf 7231916403891613597738) (lf 123709622460577) (lf 123709622460577)) (lf 3293443)) (node (node (lf 87421577519247) (lf 950349690858405902) (lf 87421577519247) (lf 87421577519247)) (node (lf 5302198343) (lf 846766899831537684) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915945) (lf 8707691962986127622194) (lf 136904835915945) (lf 136904835915945)) (lf 3506497)) (node (node (lf 128105521160359) (lf 1099000916571226162) (lf 128105521160359) (lf 128105521160359)) (node (lf 8191291231262545068174) (lf 1062940782262845478) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856913489) (lf 3506557))) (node (node (node (lf 7379454313395251101828) (lf 138551887888456) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12081062034) (lf 1071960074534895624) (lf 12081062034) (lf 12081062034)) (node (lf 15101272265) (lf 96768029491236) (lf 15101272265) (lf 15101272265)) (lf 1121531563521933528)) (node (node (lf 97317584773257) (lf 9150593965840568942644) (lf 97317584773257) (lf 97317584773257)) (node (lf 138551351550132) (lf 1062952875548573708) (lf 138551351550132) (lf 138551351550132)) (node (lf 133056612319460) (lf 1062952877561839658) (lf 133056612319460) (lf 133056612319460)) (lf 3490065)) (node (node (lf 1351717) (lf 116010423418930) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 7010555462912068419604) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579047833768) (lf 1098981675520393272) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342673)) (node (node (lf 8560118009301034123400) (lf 134154580099188) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027448521) (lf 103365905481776) (lf 14027448521) (lf 14027448521)) (lf 132507057660081) (lf 123154966773776)))) (node (node (node (node (lf 1409392645) (lf 7600923328666862616592) (lf 1409392645) (lf 1409392645)) (node (lf 12819243175) (lf 8559919828922833928200) (lf 12819243175) (lf 12819243175)) (node (lf 1990867) (lf 12349341752) (lf 1990867) (lf 1990867)) (lf 66528305913909)) (node (node (lf 9731940485) (lf 8855193846986918133790) (lf 9731940485) (lf 9731940485)) (node (lf 103915996995749) (lf 801728703997820940) (lf 103915996995749) (lf 103915996995749)) (node (lf 2056347) (lf 104464611000356) (lf 2056347) (lf 2056347)) (lf 1711436585663037532)) (node (node (lf 5704687637) (lf 139654889193596) (lf 5704687637) (lf 5704687637)) (node (lf 106115691421873) (lf 846766899428884494) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443547813) (lf 8707691961886615994416) (lf 16443547813) (lf 16443547813)) (lf 3162407)) (node (node (lf 1384489) (lf 1098994318561935396) (lf 1384489) (lf 1384489)) (node (lf 15906513099) (lf 1098981673104474132) (lf 15906513099) (lf 15906513099)) (node (lf 139104396091621) (lf 1062977068025610344) (lf 139104396091621) (lf 139104396091621)) (lf 3228009))) (node (node (node (lf 7231862348606289805445) (lf 116559507521576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071961176731369638) (lf 1098966279136378888) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 778263) (lf 13959954512) (lf 778263) (lf 778263)) (lf 136905641205941)) (node (node (lf 7600770206283894702214) (lf 8855247895680004816936) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9002857885867424759956) (lf 6272640659568023879692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1040479) (lf 882808892198256678) (lf 1040479) (lf 1040479)) (lf 115457101795695841518534718)) (node (node (lf 10671579275) (lf 116011094310920) (lf 10671579275) (lf 10671579275)) (node (lf 1459212463588810756) (lf 801728704534691860) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 66528037642281) (lf 8707800048277673082928) (lf 66528037642281) (lf 66528037642281)) (lf 3178809)) (node (node (lf 31339370061833) (lf 950373882396278832) (lf 31339370061833) (lf 31339370061833)) (node (lf 1062963874826322060) (lf 936838893184614436) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 17114734831) (lf 129756331606096) (lf 17114734831) (lf 17114734831)) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 1687630) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879653521) (lf 846773496096096264) (lf 11879653521) (lf 11879653521)) (node (lf 2023575) (lf 6567806592340562624548) (lf 2023575) (lf 2023575)) (lf 17114783987)) (node (node (lf 97316511015053) (lf 105565196386356) (lf 97316511015053) (lf 97316511015053)) (node (lf 105565532881064) (lf 7231916387398939181068) (lf 105565532881064) (lf 105565532881064)) (node (lf 1013431976714698912) (lf 96768432144426) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178761)) (node (node (lf 8191210140627843104910) (lf 1062965520066510862) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503843527) (lf 90169885884436) (lf 15503843527) (lf 15503843527)) (node (lf 132506789388457) (lf 1044938479589195826) (lf 132506789388457) (lf 132506789388457)) (lf 3195205)) (node (node (lf 128104984289445) (lf 1044951124375568440) (lf 128104984289445) (lf 128104984289445)) (node (lf 1712209) (lf 792727003643379754) (lf 1712209) (lf 1712209)) (lf 62129722695729) (lf 3408255))) (node (node (node (lf 2885787659) (lf 131955220676686) (lf 2885787659) (lf 2885787659)) (node (lf 16241811602) (lf 129751499767816) (lf 16241811602) (lf 16241811602)) (node (lf 1007709) (lf 8707664933691781955620) (lf 1007709) (lf 1007709)) (lf 1121531562716496056)) (node (node (lf 6493974569610265067656) (lf 113262583201856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4362592287) (lf 8707718963693170966540) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 104465013653546) (lf 7047258181) (lf 7047258181)) (lf 3293461)) (node (node (lf 99517145063557) (lf 129756533358700) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595131529) (lf 96766955749396) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 9003074058645175894072) (lf 7315742763) (lf 7315742763)) (lf 3539285)) (node (node (lf 15704875146) (lf 1062965523690389572) (lf 15704875146) (lf 15704875146)) (node (lf 132505178595529) (lf 1062946279820984368) (lf 132505178595529) (lf 132505178595529)) (lf 1085498367919390896) (lf 139647641436176))))))
set_option maxRecDepth 524288 in
private def p24295 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf478282be9ccf047c73346d78e7200143c286d69e13143c27b47058f121f4438281489e0f0bf477b4f058072061a756c3591d593c0e72f86f48efb1e443be476d8fba1db2780c02b01411ece2f38e7b0f653bde2638ef69dff11fc0a34efd851a051a219c41d08653bee20d8469023e187c2558428885f1074217471f883a1c7a77cc54308de016c1ab83e506e13bde2df86c68f6f1ee43db4ef58972168c3564ef38cba154433b4ef189721ab2777c4c70cb61b12219c63908653bb62d785e68f1f12e435947578f1e1e443ab831a9cb3130472c4eeb9ce61d426efc4bf1bbd3ba6769866a9ceb12fc73a4123824a048c0094ee78c3a398a772c4b70d693b8e13283309dc30e5c2504edf8c6613da76ec11f0956187c7334edb8e121e443eb4ddf9bbe0542762c4c71d893b6605881068fb71f6c18b4ed7818a0c5a76ac4c31d7d3b4e2a787c09da3195c7374e63897611b42528e628e8b1f443a24ecf8b863b3632f866109ed3b2e261841108ee13623acc75b0eb13b263f187718f721dc2763c5a3081e0f02762c68b0d893b0e32384b70d613b0623684a709a13afe20b84de899b11ac1f684cc9d7b14bc2b94ebb8d1a1ac275cc4b10816136275bc55b09ee166e2cd868f0d593ad628a81849d6711ac1f784ce886712dc2194eb1816a05d2746c74f0eae1f743c8870d0f1e3a340a84e3d883a38f238ac75b0e293abe258840d09b5396e32e865909ed396672d81508fb739643ed4ead8b7a0f52755c4c70616057424f86c49d073a0c3864ea98d261a4427b4ea7883e1a443084ea58a1e15ca21ac41d08693a8e20e84b508653a8620e8432885f0d1c2174e9f87fa0e5c1de4e9d8a1e169a74dc149012e03fa74cc41d085d3a5e3c8878e9d2b044c13b407b898e0c342df86c880f301e4003807a9d27131c18686c49d2312cc3584e618ab63982747c70d0fba1d3c18b46dd8a52143c36e4e8d887a1342745c5c30b8e13da744c6310c7e13da743c5bf0d85399e20d8e669d0b144432945b98d0e1a6a2dac5b50b7213da735c4bf1cd53a0e3ee87869cd713443c387dd0e1a1f6c7354e6d895a39b273bc4c31ced3a066e88e7f862a1e3c3c887569cfb1e1c73dc7dd0fb539e625c85a30d6539b61818e6c9cef11d425784dc9ceb1aec3ed87dd0e9e0c52734c4c31cd139ce3e887ce9ce3130417f81508fa71f4c214877b8f8a1dea3bcc41b08ca10a43bc8dd09cdf12fc3428e570d761f3c3e887de9cdb12fc3428e570f9e1f4438787df1cd7054422286ba9cd311e472e4e6788521dec3e28707028d399629486c29cc71a6c2688de99bd21f3a730c65b098e154427b86930b6a1b0a2c5c41d0c7a162c27b46378c5a18dc27b47138f221c4a72fc7d10e09397625984dc8f8f1e3c3c887c69cb70c543868e598fba1d3a72bc6850d35395638687dd0e0537de2618df69ca7196c728c6411c9f11d433d4e4d827e057238fc4b5068e10c229bc0610e3e1f2436f40558a6e0152725c50f0ae10dce28983730ae9392606f80a09c8f1624722c08903fd064629381909c8702442504e298c1a38a40ce4e418bea143c29781d30ae138fe28e864c9c7b12bc2194e3b88f615b433e41918346064271cc52d071138de14e827c8ecb1e143b24e359c0e1c5a719c3a707721282718c1131c5f00cc0934e2d86ba004a715c425068538a6007827e9c4f10940904e258a2215ca3dec03b085a04ba36ec5eb0ae5015602a819c8d031b743de46798cf21134340479f8f7e1e7a711c5830b4d388625c86b08d9b1b3400246d18da2001270fc51b0b4d38762ec85468f531efc3d44e1b8d561a9455c4e199c0a096a70bc509084a0d1270ac0390566062a709c3b307461282708c6f90e6b1f2439a46b789360f02357c6af09161ada707c5290ae5383629485708c530d143148e0b8ec61eee3d787ba8d9f0434303875d0d9e1cd413a4e09806a060a703c7c90e3d1c8e01e852103111b5636a87228b0f16142c384a09c0b1c7c3e4872e8e7f1cd43e4873e9c0700f4700c52106a910d623a84348dff14940c846d982421b6437f47378e420f163e58736800706c41c8800304e90efe1e28489077d37fe3df87609bfb00f429081868b27164c04981fe84fb182c13e4dfb8a3e182c13e800b03151e6636a879909d137e613b8279001613bc0c54df7895e11c426d4193808e064a6e7c7dd0e193726289856e916f0b3c41d48b39166372245ac045072122ce6e685d11b9d22760fb81ef0a2a15ba2bcc579113a22d429f88b29143130c23b841309b5227e41788330a7a20d22bcc579114214f444f45798a82150c45b45778af213ac2bb4df5835a06845254df3898611e426e4df189860fe41cb83d69bc713146f1437d811202821b9c37d06e611826f7c58b0b9937b66ec81630b1b04fc00943918a4a06521c5c39108960e2a2c5c58d0b1612823bcc7890a9f1f443bc454d8a9e138c2a64deb8e0a37a63e88788873b0e741ee4bf9977a076c5fc4de7952e076c54e443f888a10fc35d4de5898a0d641cb83f707ad378e1ac83da9bc3130c20284b109b1377e35d87130f221f926eec09103fd376e29185810b65376609b813d02c5375e288856e9bab16742d284f69ba7175c2e98d9e9ba312ec23284a309a12ae6043808b09412926089827a943b2924010801b1439292655c80171491) (q (ReplayFast.packedGroup 6 0x10442704fff86121b227fec2d702553fee30e8e629ff315ac20a838a9fef113c26e48f38c3a186c4794ff58402083c67b4ff3841234aa7f8c0391fdf147c0c5488580120044096438188da11a4442437587020dd42304fed8a5a14ac2304feb894610a27f4c5c907b13f2e2888fca9fcf36bc6b1828b19353f9628d818a9fc73a5c2674fe18cae21aa7efc40b09bd3f7623b84dc9113187c30e88889fb70dac61b4fd9895a05227ebc3f309a53f562368f929fa7129c0a34f658c8a1aba792cf250966102c2d18f651cf104c63848748825704c4005812a9cc3398433c4fd1881e040a7e7ce730e1d3f3600480748f3300d405043958f320e527e5c50f0d5d3f2613483309f8f1a140574f4d9e9a152a274c4e90eb93f162c48e1e9f871abc2fa86789f83147c3254fbf85ae07da7dec26b06613eee2df86c8800b1e0c0024427884e0cec1de4fb98946133a1eac5bd07a93ede31185b89f6b0c242e586c89f6714a47544fb18d8a1b24787867f0d261a44294851109ed3ebe75486c29f5b0c247624fab8a363ea601a818a8cd7195c33545658ab2159427b4fa78a2e19427d2c58309ed3e8e18486c4829f02940a74fa184ba0cc27cfc1870a5e001c0ce471d8ece1c727cecd3b084a2dfa7cdc36308c13e6608f8ba09da73b4c3344f978d0e120a1e7c3cf029d1d2e176874b0fb13e561cd83c29f2737ac2684f91810a02821acc35907a93e3e6ea8f2b0d593e362d1840f0c053e2e01b851d06a93e2605281529f0f0d5428c83c09f0b058c05cc0b90176004a75bc3fb072e3ada7c1c79b0a8d3e063458f7f8cb61b0a7bec56309ed0f3e22183ce9ef716bc1e88443029d3de62e385c30c6d3dde02681f09eeb116c1ee4ee99dd210a27b9c45f02b93dc624d83c29d271a2c7494f678cae3d9a7b7c0751edb003c0934f6b8c820b6c33d4f699e5612827b3c5af0d713d9624d83c11ec70eec01b83549ec300cc0504f5f9df6187c7744f5d9baa0e641dd47b188e21ec27adc6570d713d6600881269eaf14446eb84f30c953d5600680749ea71a247a8c6570d753cb63098f2c9e9f0d641eb4f4d8ed61e727a5c5170b4d3d261cc84a09e8311e426c4ec1816e0f6275bc5c107b13ab60388eac9d6739f42684ead88f615b47a04e8d826e004a6fac6571bdb1a1435d48b5861a3d0a3e2c7c5071919561cb83d48c9f1954277864e8fbb12b42dc47d18b1e07fa3e5c03d0a42062a3e4c68b0d851f1622d867c8f870e7c25047bf805a00c4218404f809e11823dcc3511d311ec625784d88f5f154475b458b8c5e162a3d5c4bb1d1918a628486288d9f0a1c36747a7899237b23bcc4a30ef10ffe1ff8eac8f4712ec759479789763b023c8c50506891d6e0d58df489ab06cc45a41538982054a25ec4bb09a90f3e25e83ce8853106c21444278836109a269c4bb09a51aee25f86ba829f13040a746bd897e1af235cc4bf0d711afe25f86be87a312f41e843cd897a0f323a5c75b0e951cf63ad873c8def1e4437b47098f221c22369c7bf0da51b8e3df86e28ed71f2c3b546d18f961b423afc7cb0ebd1bee3e586fa8e331f2c38c47958f961e9a396c7b90e591e163e287c28db71f4436d472b8fa21caa241c7dd09051d0e3ee87428e9b1d343d847838e9a1e8a3bbc74d0eed1d9e3a687668eeb1e143ba46ef8f0a1bba372c7850dc91d063d787408dfb1ebc37e44e98f9213a2366c7c90d991e063e487aa8dd31f2437444e98f2a13a23b5c79709d1120e3c084828db71e0c24143958ed60e52002c6db00091b4e3698004899b12ec266415189820542267c4bb099d3d1e008827a9e8b0a74305811504f510be23984b5085d39962638e649d5f130c7574e4d89923932714c16b1da914d629a8e289c2f009c70b4dfb854a37ea1cec4c50739184620f861089bf130c26f44dd8986137226dc4c309b5136626184d8886f107421b4431883a10c21ebc4c507ad138626184e087b313141ec43d5898a0f521edc4c507b50f7626283dc8d97131c36546c3898e1b0a363c4c70d8d0586264816082b713240ad415d899205720afc4c902bd1b1626386c48d93131c36447a988ee1ea27a1c68b1ddd3a9e32f8ea69bc311dc6f04dd9899237620b1c4c902c53d061ac8401071d3cfe1cb83c09e7b00ac03947c1894a1a1432b87c09ccb19847324f3b898a0d642304f3985260a546424f37884a2712057c623015d1ea626184b1080a136a3b0c7a90ec13cd625681469e67188c73340af883612b40574eb989863ae23e9c685095a1a6a057c69b023e1f4a055c0ab015e004a733c4ad1ccd134625d84d08f8311b43e04e638d0e398a798c2e7183d1f3e1cb84b107f20eea3e0c66b0f821f443e7869a9e5f1f043344f2d82323a8218cc2ff1cb210f418c4f2b8d1e1a3427b4f2987fa0eea3b4c7c50ed13c9e3c981470e171d6c3854ebf89663afa792c4b31d953c1e3458f069e471a2c7434f218d163c5278fc2a905e939762618e5c9e2b131c2df8f149d0f131c74347c78cae1f1c3364f1d8d163c6e263865b1d0d3c6625386891cd70c146efce6b087a10ec6ef4ebf8986059c75f4f1788da1a241828e6a9e2b0c343634f13813e004a386c4c309ba136420b816c8633130418c874f0ea61f743e2870d0f860544222866c9e23397c3a8443388ea10ca787c65b0cf53c3608f81469e17) (ReplayFast.packedGroup 6 0xae47f850b589663d02859c68906023d42858c4691e65377e34283031bbd42be17687490e8a1c4c3ef8f88a15b3a3c0a945b58cc2197c75485b50d8d42ae16282bb0c16192a82dc3090a9d3f8e31d86ae9b73103c1de4db79fc61f5a62dc471095e3a625c9c479096213725aec309066d29566db8d3d0baa36e2521cb5317260a0c5ae475b83ba061a382ca430e0a1d6c62d81b514a93ee682d8cf29f130c1435d844502a132ce6398ceb041e334a639c2010412347a566c3051f11298656d8aeb040a2b32382ca4314c231cc0d28cb28947128c3828fb8a153077c78550a783be425a852c4750861428e25784309f6310b41aa4f7d8aae3df234fc4790d33196c7d845e584aa179223fc69908fe1a7a2f2c5970bc93a0e2698e8302a542861aa83ba8b7716ec2db84f6a13f077c0c3509d847207da84dc0ef0141426601a904c92e725c44ba820112e5425e28a89b1806a061a4aac9b1040e255284ac9c912aa080c4d850938a2a0794844c02f030d07660ec90888e371c6c372805ca12317d4138508f8a660672846c52f0339422e0268049048122964528305121142262979087809a06726edc3c91bb54216061804300b9420e71a9076a1030bfc4584e6b895a1a1c735507f808a41ba83ec045032941ee2ec90798a46152283bc04720dd41d6023818ea0e7381c0c750718a52131426385830bd61732837c527032941b604280be8723011c1c84145894e05127dcc4651f7141ae38284d2a0d31e0c3945067851e3262832c0611f5b1d9c3734159860e05947d6415582b2055419b5063851e0a146355061969a2f241478c1e9ed311d425b86391d313b161a883ba9cff12e47b4437f86fe144c01883548f8b11ec3e24cbb8a1e145c33b44398872110c2678e8302a1310e2538e7f09a1300656e8c6f042634aa534cc491802177c62142cd859a20ea525ca69190e316c0d78a4a94d329a40d181b914a929a653481a51975293e3458e788a9f153c345905d1d8922ee45f853d1175290e52181b7035a070c5204a43948606f40d38a4e98ab41846984a4398aa290a830cc9b041a2bf282fccf519260804694505d897216943595045a08a326a82dcc91040e2bca82cc2c51d9f044c13f4ec59d8a1a2c7674d1ba0b2346c56782091569346e1058d1aa0b32bdc64a820719ed415e1058d98a0ab146c3575053801200440944fa185ae3e82828c5eb1c953f2616b8fc8a09f00bc826c51b030d412e1758cfca093361c1758cf4a08f0fe426c504595fa410e1038cfca083147c0c242978c3e0a5a81fcfcb0ae140f66488af3041a349a68dc21318c5329e1c082e49903400c17246438b1e3912306cab91ec1153e179860d0c860cac196873d0a9e15ae68d8d23050e0a141418d5316fe3fc463b454f8c86153c2b5825510c605ac3f7456b8d161b1c2df88648a9f3d0c433846d0e7a129c26887891cbe153c77d8147023215ac430473d85e6212214bcefb023e1dfc39e829698cf319c653820518e92aee55d8ca7042231d2321c64305e63d0c64082e5066d36ce63b8abd042232a2640d03d0d161b1c10e8c3305d62fc2321cc8104ba190a580ccef050631a2321d03d1d8a0bcc229868b0d8e131c19b8381096e190c5808d598b26163c67fcddd09412c0658082eb19be31a4145820f1a1e1a9c6864643896e1134813818b09da190a580ccff1a6e08041028203193e36cc7d58b009903400c12e83368c8712dc3458ecd0c8640fc3564c558366315262fc1dd03052e2668d8c83041e35aa5c0cb811712345c1008c7e971308141048c6a9703338c668820f18bd2d4e5c08b8919020a4c5a94b8985220a3c5c44b819ab22e0414a8c78a07f113474c85191d9940f6179860d182540ee28d8184a07300cc09750378a56198a81ac46d09a140ce25b859f0c861ab2818c1190e3d40be226807aa05b1b1c36486611d5140ae309842ea05300e421b5027807200f421850258aa616ec30050238702120623884af09b90f3624083cca0373a6480d8ea0a0430cac26e460d84f2183c30686c4a03f12d421b501d9d423a64089901b8076049a2b5c4b71d8a1a2c22686c71d42170c3218ecc871f15ac1c75019833614e280bc4190e3f11cc38f501589e215ba809c033006e10c2055ce670155163628781f2815702ac058ce6702c2057c09c858c815b02b40588012a02301bc0348012a01f1b14767cecf0d8d0e061c090029ee705947b94005800a1522806c49b0775402e1a086eb8ebe1baa059c36101660f5a632c20f18c9401e73382769ff301c47fc4fa798122d0c1448bba9ccf04f409b815c8e3b1c741a043818702399c4314381894e399c7d3838109a21e242a78efb10c13e9e16e88669ebf15240308ee98dca1e82733c2dd05ae0b1c774832b064a400c4338f5f1f4e2184444886908d2399a7afc8671fc221842348f5e9dbb11a476e4ffd89361b1a7d3c4b31d8a1a2c32f86b11f4e1aca746c1391d193ba616e8ee910cd3eb605a815e89c312c42704ee9858e400c4308ee91ffa39742268fac9ffb400c16b82dd10c2187c08f8ffd200d3ba608f84ab0c3e11a47f08ee8a01311a4237886ea00f193c5d74f73860e02d40b04eab9ee61374226844f1d553dce246848b06163dcc18586c4a00b16fc2fe4fdf89623f7a801c2d7109140063c2866c89c3103426f441188ee))) (q (ReplayFast.packedGroup 6 0x22843fa892491430fb4450512588ea3a8a28ec51d07753f0616c8330903b3f0415d43ef87de20741f98924a2470f0c1df8397083144866348ca904162af21f7c3ef07da208a88fc41f0ca1447605b83fd221b0e5c1ec50bb9bd21a7237ec6fd0ec53ef6210841f04fd3dee3438f5d8b2e1a72798c5971b5524461f983e912213b862628ee09e0f0d4c2184ed9a0063ef2769c0a51ef5110e2a483fb86820fde3af879c829f02940a7844307a10d661cb83f706b10f3e05283ce87ab0e5c1fd83d487ff0e5c1ff4ec789723b1a3fac3ed0fe9389e12f8ed8815b097c05648f99da610a2450c3e71241028e051885a90f72f1c1078c4a8c6712e42048071085e0d1c319838b0ab23d742b240b3872e02ca3fac3e112551d4e00586fb89de09ea0a2c20917c9028e0a2910d014623e417f82531c5905160a2886a81473cc4051825f0cd3094c60244399c0e0652051c14510d60c0c43187970f0e42ec05187930eb21e2472f84a71e3221ec44a414591420d9488686650d161fd42e7853d028a12cc62381539cca43c46eb86ac828b22843fa853d1e62067c23780c10ea60b2c43184a70f2e0fb43c387890f16373c72f87850ed20bfc21c815102a60dc41b78445026a04cc00e866900ba1b7c37086cd0df601f471381448ea722843fa853d08de0bfc3a947f5a21a1fd447cc8f910c91fd643188650f2e1e1c6e787891cbe129c798910d1e0e1fd40a44f078f2e1e4c3ac8f0706293ec601d8fb09c0b094c18b44bd87da12f20c7ce05031d40063a6872890f7103c0a48317012e21ea3a9c3151cb240043a9511b8072060a798c8b71e613b563d5831491f312cc76a48a191f2443425988a110b938f63098e3ca23306ac83f4e9b85ce305247cc86310ba1e5c3c48e5f0f0e373c47c82ff02a6028c45b807104be129c74d48f98f261d6447c4ee58c8e3b92798c6651e61445e24586c480a301440ce51158a32145c74c5113806604a2888c5190b4d443e2458e86a21b109c42d50098a7a150c4664fcf89e2169a6eec5891bb93e1e3eb8e97098102b605680fe9eaf1654530820b0422334a788c61b1cc53bb6204834707793bae03780fe809301240094ed7862e3c440a44e6f803605f2716c7db2165109e21388689beb3e1c1de4887881a37da437c4a90c3616e2389c40f077d1b6608686d8884f109c38988628feb025c04d87ef081e09b4084810500e2028c42e815306262fec05b83e110bd1f9632487e386a210da389c46d220a1e4c3ac87891ce61e1c3a184a505fe1a1c1778317040a1a7236cc6d90e71109e2138df50fce1d643f287130fc61edc3ef8e5f060638b4240886f0816221c3fa84ad02923b5c0a94887895a05240a98317012e028c43dc249020921be24087a910de12c444384e109be14f43fa83df07f20964776887a9c5b12a430d8e6e884f3f7c43587a91f9e40247ab842710c21fbc30d825905fe3bac3ee4427895a12c43fc8887084e186c1fc8e2c884f12b444386870c36109c34d80970fae1c247ec50c19cbe42b604d81489eaf3f3c3d48665081a42b4430886510ba217c30d853d07c630f47ab8c38a15b12c48604fcf9bee0fe420688650fde217c12c80a521593a3e17f910a9c5b21fc05282ff0b723f3c0a9434f8b2e11fa01fc34f0f7e404c813803e9c233a3c0a8477d8242384413a44c188da4412213c4a9083616e43e687d709821df41c9842680d70d1c2398e2d00d60e22885c6871dd61a6a26dc3f909b544260f08e08a20f0d4462d5105894a1342436d10507d60fc443651058fe20f8c3f9487390e621fc1f287f8a003111480051038622440271fc4311c7e3a82880c2f7185d43fe76d81488fab1edc3ea50fd84ae0c6a49ac2cb109123e617f831491e724d447988f88633095c29f82cf063124d614088f30c3e24d287dc6450c6a13da6fac3031be943e62228e709c7b11c471e4805900a186c40650f785c6307a87ac53d0bd143ce1008c9aa1e3143c2b750ef8606246a876c4d5008a14da855c2c50a2e42aa3a5c74b0b7143ae7f6856ea1d3077486d503f9cca40fa873c0391fc9416682c82bca1cb13b42778694a1c7164c25050e18b1207fa86fc273057943762e7853f11751826304869486bb0d74036838c8c9713b427a864aa1b7147c4d844498892128286cc4c70b260224250869303fd3e5e1328338898313047cb50d78d161aca86ac08f04893dde7bb81f8a1a737a42dc50d184022f22867c35b0a7116d62da8fba9eef3ddc03a50cd86123eea7a9c3051ea5432e1848330a193013403b50c78a3e1ad23aac5e70f6e1d52775ceeb062d431612b82590fd542ee6e78152a15b0bfc8564d0183fe13b40c54c6798ce340410782011a1534066a6820919b92b8e57184251511335e66b82110406340266bcd390416335a697c4ed09e215d25bacd251a5e10945ba406785fe42ea032c0650002019a7fbc2c50576182c13f4e939cba11347494f4f82be05842468ff69cdf195c1818e6e880310047a750c382c2057c227848d09b5430620190c10896136a860c0b70b960f6a85fc53f217b14f441e50bb860222c285cc02d00e5419e14990669fe708047f94f6b88ea3daa7f1c2f31fc53ec628e8fb0a0a314a482850478962411a62fc02f18bd42de23c8f0e87ff131c1ff479180461e42851c47121453aae0b48eaa9fe3) (q (ReplayFast.packedGroup 6 0x39ec3c486bb0876134206bc09b01ad3de61288ed68eaf43043c442cf8f2e0b3c3ab4eed89621362088cf791f0101ae7b2849d091a102438f8eed0222453c04e806b02453d9624e848d08120d2c04f83bc9ebb196c88b8df29e8b13fc8a14f3983d215ca792c19520d2151a50ec01d14393c3625a834707753b4618680bd0d96126c24f83dd08ba058a39fc2870e7d3ace254861b1da133fe2c9858919fd3ac617986470f62316c1d486ae9ceb0a0c6b44e6f834e420a705ce0b176939662758fce9c172f7c1038a9c9ba7192c7a54d778a1639ba6aac3030d0a39d42228e58992b32546e98d970ba2366264acd9b1b4217746d34c6f98de3fd47f98cd498df31bc64a820518c532066bc8c9b0346332263dc00b04fd312e6d786671b4931260dc81af18b12e36345903e96372c6c5c64bbf977e0a1c1488c7a977f32141458d5496373ce46bb498583be3ad22cfc59f1ec9260e2558f0c829f0fac0a7473f85aa1cfc13a44db8962136a4c0c4ad1eb911ce23c82d909660bcc7f1863b08e625da4bfce731ef525f634382ec85930b2487e474b8d0e1d2a4bcc46d1d6642ca4bbc6b10cf219ec2958f2a905336ac2b0cc9b0a6b082467e451d8816168c25986b30d5e3c9424d851c88e718fc1edc50f0cf10dd60ae8eb102c50dce32d86c885c30edc21b429d968630b41498c1483b314244bb41018ac21b2a02ac51306a901061b48340804b456429a8c05130a04045a6802517ba01041b980550a5e19cc33a81d9052a260a0ecc97100a50156111837305020104110852f053a25c45888bc523220dd45df805503b20b841e485d307b628ac1328263019620a214ec28100820a54170832904ca3e9c4be829d18590dce1b9821719022f241048be505322f8214ec5770a223d1414e860b0ae23fb42398650804b2d344c2802517b925de2128e2b1c1618aa375c4251c56382c3134025804a0dce020918d12f242340078277053227ea020c421083e09fc4bb4025844214bc7208bc3181e25fc4c08b1b004a46440ec908d06ea0dcc51e82170446003c0208c3b186a2fb46248e3706d2032c28680810792312c05386eb1c55464e2e9918e8203456429a8c05130a04045ee518f87920fd2080d18f02010dd62fc83750aed46462278052a31f085c64c4c3185120a345e34101986204046174c21a31e30824c1c98300a5463e1758be49863143c10f821718620bac5f64101820231328c6c52f0cea014a8c5cbc917e2081c55641018652424429785f50ae6102472086750442462c0ec8100a31710241db80ed00aa0e228c4c4f10ae5261628a918b17a626148c4518b854e06128c4ce41042e14540c29097054e461e5518c2904162f924c2c675230e0a9c4fd8bdd0a5e261402951878a2a0624003908d17b9014e02a819d00a6118229acbdd22b219bc17382e5180a14ac3378265065215c428a85110a6a0b0a0f6c225044e07b28acc1e903ae2f32841d08302f935861048bf099332fc41048bc887073014556820d22b101de006800900ed07b633781ed05ce07641c1866f03da14ac72585f5048217cc1928e47230d2e0e5c18b5719320a3463d4b839ac22e0c1458b9e9ac30a541448d60a30f04142c481ff206f00340048072870719bc0f682e7064619bc29581ed0612461c81b838309de15d28c3c66f0a560c242ff903709de15c28c2c0270df9460e015837c870b0e1403c5181821a048213ac60704e945fe0048186a2fb14040be517b834605f28bccc2f18660c7c6025177893e058a8bac41322e711dc26c413d827a056a8b8c5f50aed1bf609086fd068918a621286070c512e2e5c5828f0512356a5c5cb9505062e2a609cb4d0512304a8b7cc9b17420a246b1516d94f60dac6ca4dcb8bb2177c6e5516b8222050283ece070e6a41f42738274a2d313fc1b5806522cf3eb41a050dd9bd63cd260bcc1717c60bac60348ed8842107409748bba1ba22ec2a188eca2cb35243338d52a2c7458c6a485d71a85458e2ed85d91b75458630582789dbf12dc8198edf0d59457e0218017018601828aec4fb0a4a0db42ee8548a26713fc8a484d4a1ab3bec08f877f0e16050a600cc012265429686a81fe807f11cc01f4e578e161f6472b45918b2207fa71ecd6119320a0c6bb4de9895a397c7398f350b72046471e46539ba237a43ee464d8ca64294326515b853e451c13d80111a0145665da915917852d565aa828d191530068ad8c01041a2bda8adc213041e2b72899cc95226630028acc211152d455e3458e90a2ab24d443343cf8eda373c1e75153896e1a2c3565151975e360c1478caaa29f0444093514d883a107c3294c8199020b8a8a5c20302914526390875f0681451e005800903fe13d413d5145802e13ec8a1c36b0681450612c87571fad02be23380ae903b207415f513f894e13422b0c5610aaa3aa20a7c76d1b9e053a89ec4a509a544ee2528f7a8f7318f423a87b8994f329c1714ef786123bda7f5c4651fd5377e2528dde8ad70a042b55111a2220ef289cc65b21993dd67ba86c88d7f18041d485fc8883110435f50d3894a434c8824f899cf6373c3448f88a26f0c0c48b435b8aaa0d6c1c351358b42180a899c211156944c62c485a6a25f44ac69847e39fde1f8c0c5512d8d0a1a72895c20f193544a6210841f04f5449e2e5911c9143379411483588feb) (ReplayFast.packedGroup 6 0x2c561fd88bd033e30bc282806504162c54516919c962b35841fd88bd162208845d843fb833e23a4617850500ca082c1028d6103260fec0cf85050a9615242e88b15176a2a745e68035039241ac5fa866718052c565168a2f9762088c5e24a2d83b6071c5e88a990cce00d48358bda9447288c51681c71455288e0e881dd176123a62829148917b1514032820b040a358431286eb03ba2a5c5888701805603b47c846eb976a2a7458a802f235918965158a311426288c01a8e488a8b0dac00e913283b3009c2828a9b03b21bac3b2859709ce1e842a2454d8cce141400e81c506821d8c3b287bb0f4218942cb854c80cb2f944748be300ca2f9c28287011ac22ecc2ca82a7147a22f40f081db03c628bc5ef8beb1e8a46aa45ecbef054e060c0c28007001600e401784eb09de145459d8a2f17d610948cc88bd036606745e548bd885e22f2474c06517ce141438083651ac22ecc2ca8be117d22fbc5f288e90306061401c802f0a2a2cec5178beb0526071441c4be9947a147c4748187006a461a5f0cbe5033e01945f385050e020d946b08bb30b2a23a45f08a3d130a317c0e38bef17d628bc5e586670a4a45125f0cd61176601945f385050e020d94474819f0b2a40a45ef8eff006a41ac5f78fa90a2a2fac2ef86670a9a1e743af8a9b167610bc0954a9b804e38aa474ca9b0566009c59d40658e020d946b08bb30a4200f46fe818b033e0a044748be300ca28bc849875b03962fac5ef8bcb09f6177c292854917ca1e6c835829f1c0e1cd45f78be10c0e000a032c8e917c635845d9803d00ca2fbc8358be491d335845d9803d0a42062c1538be480cb35845d9803d0a4237f40cf870106ca16544748bcb038e07348148bdf17d63bfc2ef866717ca153470a87a116761b9400c806491d335845d9803d0a42062c1408dfd033e1c041b2804511d22cec00c80630dbe2c4c5f0829f17c92c4e086907c91d335845d985211f611c066b08bb30b2a2c4c517870111d2067c0ef81c703b62fac5e58be3232e2f9c2908be91f6338545f24be9807a14840c58fb117de199c1aa8b3b224a21d41b68be90756461c14f8be12363043439f4fb1850200f4290835508463ec41528b3b17c20064086918120fa1be28cbc7011ac22ecc47481df17d6071c5e58525162613ec0ed819f0b2a2f94517836b003a2f8c54d8a3d17de463633391458a963d163ce875f1c012a6e15982b516762fbc7a28e2a91d31c046b08bb30b2a37f45f388e917d614544c29097030e461c01c82b516762fbc7a28e1691d335845d988e90072060c1598be491d32c4c5178d61176637f45f3836b003a165459d918d230e2a6c8a2919700163d14820818517de13bc21288e923330a3413d8be091d323a4708c4b51c213d1615a8f44a32f060c8358f459e8a2fba8c6cdfd17ce141401a90db03062fbc7158be51e8b0a7c1538be10d9e2f8a380cb13145e35845d9859520522f7c77f8701212e37f45f58be706d6070c41e47019ac22ecc2ca90291dfe00d45ef8be520d62fbc2818b13145e067c3808e150a2a14845f58be706d6177c70087650f4246ac8cb854c9c0300747a24701833e35845d9859520523bfc01a8be520d62fbc2818b13145e2cec00c919917ce38041da84230fc60a0414f82a717c22f8c086860702421be4380907d0d022f2c31381cd2319466600c819f1ac22ecc2ca90291dfe00d45ef8be520d62fbc28191990eca1d9c3d086e723562f8c367806517c20dac14f8beb235f14547d451ab833e07240f18bcb17d614941b585df0a9146666b08bb30b2a40a477f803517ca41ac70b8bee962735845d98595005e424c5f584fb233240a45ef8eff0bbe2f948358bef2356067c0e581e117962f8c29286670a8e1e6c7038193162646b606d8f90a35700bc8358bef1bfa060c5f3829f05660a9c5f08b3b17c61b3c70b51999ac22ecc017859518be1d6c0ee851f0a422fbc5f38377230e2a6c14f82b3054e46aa1bbc0ed03db01dc050418d809601ca012c5ef06ee0094230818d03da091a75ec1d31d791d863b085989c930214724406580c6019402180c11f222c4a5ebcbb904122f8a51ed0411fe2147c7f78fa9033e005401e802f235a40a451e8985038e46bc5f68b4923322f5c03f804500c61b7c366810d1bf6303a8d7c20b17ce2fac5e5836b228a01143b386e700c546b60cf8eff15522a945098985038e14145538a9906d601148b380628f93089c3e44145828a30a2792c5251e490ba60f382e8a3572cec5f08be3084a1b3c3c84a3d947a082c517475b805e1d6a8d4cbf1040e2f228d3cbe5040e2eea8d2c2af03b640ea8d1d0690a95468636f919f9c0e13528cec3fb0a95466e0ed8678a33331041b58c34a32f199c5f1519598a6311c3338c1ea31b199c5f55159a2b22a6c1008a96a2b308341018bb2a2872ab4602820317e141ae15a8feea05340a4108820b17bd40a65f6820317fd3bfe54e8aa9040a2a6a387c4a7013641aa21fc7df0e1e1a2421f8e7098870c046214e11807a40a235dc35707ca0f42222ce11062e11143a787511cf6397c77f86baa22f05ac27050fd82ce1382860c16b1be51efe05a80ab20261efc07f503f881a1ec27fec4750c820b647874f758b963ff47ba4ff582ea30ba7f9c4b322e53f8e0b48e5c8247048c7504fcf9db61f4a7d3c7031cbe)))) (q (q (ReplayFast.packedGroup 6 0x134421e8e708e9b0c0471646bd8fb61af237fd0271fdd1bf63d88c5b0a260de420585728cbb3f4c72a8150885312a42144459856a4102032c4b7083a3da431c84330cf2393c289803b08b2197432c914f09ee3cac03246eb9d9e09fc162800b213d0af685482bc8d9f1a3471045038c76140a315c165066d15360168f6e8a073f0c19c44e784ca2d72233c64722a510e62ae91348853119c21443fb9892294a1c2c40907810dde32d83731f661b1219ec3250a9d087e81d90410d5d048620587b080cb161c35640198a1e17ac2d340059ac22f240028c37067a087c03282051ac2301401e852103160a7c6fe819f20d6385410581df00320ddc1d58aa1154e2aac5428121153d0dde61c8c19181630f45a281218cce46c200ccdfd038e077c290875b007a062c14f8281033e41ac70a857f06ee2d1c6228c0d1476306c5ea8019021a140c58980450f4a1b7c37c805d0e7e018c09083f10c3616621bbcdfd038e14843ad803d03160a7c0cf906b1c2a082c1bb8a2d16722f6c5e791b117a10dde2ee84fb033e14940f68a35147e199c1bb8f8283db07b48ae433d800a01941028595230e308c5fb85211bfa1d6c0cf81df038e28dc6138bd30a4a01141d58c2522ba10e43cd42e98032018a10fc00500ca082c1028d61043e2eec6118bf703b637f210fcbc9043e2a946f38dfc843f0a9c7d48e090a422fe20c6c525031907b68cf879a831b15248348192804b174c29383c9014e16cc3a686f0800b019410582051ac230bc002802517920a9c0c68a9d235e2ff20c6c2a703b626147048aa6804b35840128bc8825f020402186cc804b009400e8005185e1414032820b040a06345fe8aa7183600d48358c45025e385415984ef1c12067c0e38bd514923034143812b024e108c085834520fa1d72097c03520d6311460d801d06762d1c1498425025e303414f919507f504be2128505025d0636012801d185e1414032820b040a165428a8e1503da3bfc542898505020ad414f8aab031a2a7a0f6c5151c2a00742828035212e3ea483581df05020a7c59e8c0317e60636212812f821a1bf2012c005185e019410582051ac2009464c812f1462284c8538a3a825f424c0178bfd183641ac62f8c4505660a7c5a3833d1819009610f896f12e22ed454b8a2b17820ca40f3802b01da06341c282710e0201e41948567004a0aa41744005985e019410582051ac200141b2836b06ce139c09781ed043f0a9c10f8e09030600bc509421f83b6078451841ed976a2a5c515821f03ce00ac0f644e789ce2ed454b8a2b043e00cc2a344e78072139c54e8a3117f603bc2a3cf550141139e159803918be284c10f81d99eb20282097c00506d60d94032820b040a35840978b37144e2a140ec8b3c886b03b403c43779c0e067c37f8a22825f35845e4800506d6141419d8065041608142ca812f147a0ddc2128435153a28c45fa8e090cce0a4c0cf81cb179a149470b87630eca1eec3d0862b0b2e151a21ac3770a76317c51a86670526407c33c88f487f7215421a884e86ef300c62f8a3e825f00141b58365185e01941058205056a04bc6018a3f03b22aaa097c00506d60d94032820b040a04bc51a8bf5154207660ee802f06ed04be2128c2f053e009c002836706d60d942828065041607641fd812f153d0fee10f833d1466077403c433d884a009c282812e843f03b407a8a3883b31094013850500ca08145f9812f8d9e0d12002cc2f00ca082c1028d61025e00145da8a9d006a3824835828105660a9c6018b3d067a2fd2002c12f185e01942bf8c990dd600d470490db030e0a04159829f054e13ac002870107f6020484384e70a4a011c0ec8b4b004e23a40cb41d98a0a087c0138a9b03b21d7433386cd021a301a10fcb3f1682181c333852503623d32002cc99185e04bc3758e09054e0a7c159828121b6001451a854d147d001664c8c2f025e1bac70482a705660a0486d80050a8a139a002c12f19321bac86d8c2f1c120a04159829f054e00145a5854d168100160978c990dd6436c6178e0905020acc153822107f6010c03280810446087c00e829f0a0a20f46088c1d189e04340e285d10a46001241ecc99185e04bc3758e09054e0a7c15982810a9a305a375c065185e04bc64c8505041616543758a3d0306317c0c28aab000e00e450984eb150a2a6c3ae8e0709aa067454c46eb85020acc15a82a7150a2aac19e8aa08c4b071441e454d8cce07645138b3f0c0e1532273cbd116720cf45ed43fb963a2c3c58b833d8cce0762097cc2f0a0a01941058d61033e0fec00a801d004e139c51185250c4a2a5c5158b3703ce03b45eb80a11f22004458881930e421ca43af8783067a152c2118667025e0adc5e3462589ce288c292819f0a0a082c10281db03ba41ac51a8625147e064c33391a289cf067c282820b040a2ed4518906b03961bac0f08c03179a2fd433385252346064a1fdcc2f00ca082c1028d6107f6139c29288bd176a2a745e680350392072c8358bf51462300c2a6828105260a1c7d48b3d145e2fca45ec3fb0a4a139c61780650416358451188bd03b6071c5e88a99006a41ac5ed854d05020a4c1438fa916722f3c517c4ef149122f66b083fb0a4a148c51743fb833e30bc2828065041608146b083fb117a2c545da8a9d0dd62f3401a8625039241ac5fa918d1805) (q (ReplayFast.packedGroup 6 0x8bc4e789f712d227cc4ad82d313510c4e10189af0b1e0f141608281083e259c4ef89dd22b60ad411a822f139627944ac89a705a704340d683910e6e09d2160c203135e08cc16082d3056a27e2169c203135e0b0411a821105022f440d4831305a50f1620f85290a2a13da189c41f062627d44af896b1416456c83a89d10e4204341e2827486270c4c3338a1086272de450242d3850206a44b089fd062641d41698bd58e821c925e8c22f13590b061638203135e163c5e78fbd0582266c20f86a70a2e16ec7a54bcf841a264214fc29f053226325e6c021003e258a5e5c50109fa267a5dfc5230382199c70e4bbd835a266249ec93d054e24fa5d9c3f70a912e7e204810296f314a420f850f1f492d5e02180c900c123b601988ec95171a9c545402d883a10840168128809300ac210808500911c6e20e8421222511262238448818f069400d828f0e3645ea012c0c700492d262939077163740042d94ae3840a2b3c70a8a86955f34ac56e820b19a929867ab8a61040633aa54dcf571a3d2a4e102820f155d266e106821113352a361488e749517145c8a64a6b9636419c5ab8291173d29a600b80d100c10096023807d0049295e5718ade949b456470540d784aa035a1a1c36b068528e622f9190946b00748b44629851a18a2519c01721092876256912c8083141402043458a1a0d1247cc1b9147123664398a32917f196c51a40198b060062459c059143921ee2848a9a90e70a7c8a344278d2e109a3dcc4b50f7121b61f58ed2900b11a447c47e3896a1f8a3f5c86d10e51aee2548fb6897b11ac25e406980d2389a1a2c02906891ae635c8ec90d7515ee0158f90885700ac044909a854300e4156818282ab0a8408b827c827f321c0d98c5681773e746a9403f807e067c0aa8329063a104405d859103fe13b427885890b1e20143f5802b0e0a10ac16c813f0ae110ae01f81550652067c402831d01761fac0158705082207fc27684f109ea198c17d842b1f1e19cc2bd4805854e04e23f5c155063a10440ff8589007e2f741948bc903422ffc3b0c21315c908f664482111565055611e848d060e057c0ae821b02a908f611e83070177399c2088013017602c211ec23d007e067c2c9800903fe16241e18dfd00621d8211ec03f01120c1c11e80a1005600d43b0c76117a229ac0d28c8c8ec31d840d181b914ad1d8662e81af1499198e25c82fa8af719447c782fa885712d4783847505c91046004808f016104e60c2818309da00240ff403f8b260c1c7338139046a023c05e80bb016a086c2c881ff002613c427a857b0b12104401f842b05020bea215c3070272086c2089003066d00fe3f58e6705e609ec01f4157951a2a4c1438a8a807f153c34b801509920cdc801838105ba198c211841d096e1284356803f02ae0d8c230842b100a173c2fe81e310f61d845de820f1a2a0a245bc47618a0a1d841a2487b9692303c1448bc2900b405c1dd47eba0460cda208c139011e07fc2c48307043608d43f584f109da399c19b887b05b210442b8880510c921ee276818510f639a417d487b890213d427884ed0ca221ec208c4111a5e17f243dc571100a236c46c88bf0c3e21ec5df47eb8272023c0ff858909e213b41838591043608d43f588b305f60cdc09f8843100a19cc77848b385b20cda402ca69100a17542ec8c40900b2ffc2e88bfc8fd704e404781ff0b1213c42768307017a164410d80b5046a0cdc09f85710fd60bec1558843176622cc60282551016405c40247eb85e60b9209fc3370bfe17f409f84070ae904fe16c86731dea0bea09cc3071cce164c264815f02c2123424c849f027e377409c8d5900260914131825d04ca3d3c5e5803707760f7c3f5870f10812f2e2c9845d07ba0d2e1e0841906960f0a5e2cb051b7e084c6514aa185122a825e0c31d1ccd2efe59e8bb505120a541478bf3180638dc5fa4bb398a230fc2e98c4c910f221c25887a921411f862538e828b97172c76842cf82ce1034861424b84960b3a3b7c76f0fc20f3215cce99057210c25d8c42515292d761868f5c96ab12c40b38df296a71e247398980968f05ac240453f8a7e36925a2c6891ecd2cee22690cc967312a423486870c361a6a58ed02b20622c5e2568f350e161f642dc4b1599522c2c1038d0c962333f469882051b552c3e18680b504852aae8518ff118b51a6e34d8e731e5d0f46052868907d60f42521ca4316a60a1c1458b54954f2efc71e4aa5833a091a550c28f180d1f9e1318b5c8ee3089c3624715893e1ab2388c16b1d5d110630985b887a31c543f387110ee216bc182844107a12a7e0b38eae953b11e475c4a999fb6311a54bc65b00f5290e5a98a43050a0a246454145828a2eea542d0131f2128fe25b8e98947b12cc26c40258afa009251dc5871d390ace01c82b3030528e61488d76946b11e433b4a33853e3402518c231066128be0628b34945b0fcc3874a2b9d2e44f2513c4a70d123d4473e90348a070b64281443ba20a10ec6f64a23855e41540c34a13860e23d626480b502b23dcc131823d093204fc227845f00a613c429981ff048508f605a815904c608f4122813f0fa123a625c8ee0917b059c74947db89661f6c386483d861e019c61947db889a3c8a0a9c68b02a50f361ab83e30b5e0f347ad47bb817a3ada35ec6890d791e9624e83ba8ec7) (ReplayFast.packedGroup 6 0x2f3e306816522d52f366c0820f19192e161028c6496b3147c7d4473596b21cd45c24b5985060a145ac4bcb9a6a0a1c6894bbf805e060a248c27904ee13d400881fe890b121424886ac977b2e941478b6304122dea5d2cc7319a505560aa84a0969f2dac5b1820f169d2c4e21182f302561a24196832b0642047c2558ba5172a2dfc0a383050e061c1c5de87430ef62c4c7f58862977b05a44164b1385220a1c5af82f10406081454a8fab17552c0604d90d495ff400c0fc4ab795fe083c55b4aa9849236cc107820d161529966208c3506ce30ea504cc4d065a353a502c2af2081280e3eb87090285062601c8a4909de06224ffc3f31b6d0ad632d82b50d8927f610182ee93d3196c0a78fa293bf12d47ca49d1872e3ca24d6c1671cd126ae23c9046934f2ba4641820719cd268e2538f271ba1267614182871955266e190854e933340a477f48b7916e219a4cbc997133234641418c7493330a441438c6a932f3484636828b1a21265617f8ed4930f0b744b3cf7d0cf1258e1958c0492c31414011834092bf081c4c8495783662512308c62d0c210f0625c83c0928b005c8764943800a2aa45f68207178521ee28a81df0ae1214625c83bc8d07146c70a414f856a053c34147d98936122c7624775994e0cda1a6ca6d14b60bac53242b585560c2432d8fb506e60d340a78849056a21843ba88628883047c430414f85560c240a784410cb60dcc7da834d10c111061558309056a12b427e8851023204ac0a3870b0fb21104883485190921a44345848b0d0221420a7c2ab109221ec21188510612122c32d837321823ed42d489830e06217c4a18865029e1fba27ec6910d263b3427e49439d5620b249ec2eb160124ee25690ff0fb924e66108c08918b36248258d6290f70aac89c887b02421a0e15a86831092219c773886290f72124428c8671dba2182427c0071ed920fe42888551e22213a3d1cc8d050a320a3c8c5771b490a7e14f8a5285570aac42d477588ca3cca31ec0091eb1162e23a85110c7a19da1a6c4750b8e196c348849f0916131c745858b069a3a8239dcd7d0656362239cd1150bfa144628985111d311cde6f586d88e6b0a3c63e434d89d6125c245901b1d32003c087834d1f351be622d86c88db3129c3d142ab85562122366c21d19f9189e086801f0db209d21bdc171185d0aae345831105ee189c6c4831105560dec2c6c30d02d90dee18882ab0b1a0c34245817108f20dea35dc285174116362c6886682633cd4098897c8b1b1a2c18882f70596163214fc29f19851a062388e3e8c5341246af46278c4e1a2c18882f705c645546bc4627856a189c314870b0fb21aec430462993062182313c2fd05fe122c23a86290c4e122c7508311093e406c416810f06e918a631e82fd0d223a2c1b946279d3222fc28983768b1b0b8c6bc44fd9d161b221e2d17502d90dee20684d88627146c2c642c18ea20c5a15ac68b10d10aae3459102853f06f462c429987f20e5c7b18f3e834304ac7cc4003800608344d1404d842227d2001c9f9009a0b0410189af08a2114c15a82a70422000c0d08959203207020d0c1a11405070628d81b7830e00c600490e08007111c02682b508a60a9c33e8031000623120d4c96b141610944ff400384220a9c15a841f040626bc8ad804d00620b0414081a9140628244e88a0b13c2181c27e8bbf0f361e8470387350dca000c4d5822d0396257c5198944835301342298203135e0b04228901912b10686505866713c101360188203135e0a0420f804d13f2456c15a90930422025c4b0841d12d625144ff89d11416007c2129181107e1be40e68b131355013610189af012e12542438959009a154c2f98dfd0779013610189af1f8a1a5c2c48515083e10744fc915b056a438400481870aca380c4b6801f1402284431489d8806300c40d48211009a266c4fa82a713c101361268031035606840d4819f040626bc20e804d179a258c1e2898d12762f3c14c82ab1312267c1bf850f0b12025c24a841d090e265431484250d2e204c6dc85a6809b413c49e4031935a080c4d786cd006214bc4cd841f062500c602686cd0e6e0b0410189af05021e44106899b049a093c116899d1332255c0e0898d053e0aac4c4899f1796043430382750e721cec3b287750d0206dc4ca8519006106de43d84250a86189a018c41d00620d541b2837b231e265a026c6cd009a14bc4c881b713e51e463c881b7036a250a3c8c93b03862662026c6cd033e06740268991036a24fa366c19f1272421c10189af12722564366821112891b364b38203135e24e44ac8737037e070c36682a704222782366c01f012e27d44fb89dd13e60a6c1168961139e256c4f6810d00fa010c21286cd0eba1e424b3c2b5055e24fc0df89dc92c3125420e84871c060de41e04959883e162428d84f6927314bc49c81bf0386277c15389f2927314bc49c8943038224f249cc4eb033e422239bc737033e256449c81bf12ce0a9c4b44959884200bc026801322fe146c108896a8627162478442c186260b0439bc20d12c50b0610189af046a0b021e2c1a117790b4e0d6839085830c4c10189af058208bc106898685830c4c16089e905a608344cc8b7913350b4e1408bcf05320aac169820d12ad0b4e106898905a6267a189c313054e0abc14d8203135e163c1e28281046a))) (q (ReplayFast.packedGroup 6 0x130205cce67017205825cac4a71fad1f8604d8f788f57122c24d83bc818b129c17f87ab062e1d8c0a480d3018a1f823b1c7031cbe373c3c48762971f1d5c3cb4b818f0e1e243a18e5f0c4f39cc3134b7382ee0cda5b6c14f1efd2d96165831a969f08246a74b09a26e2b8625387ab1c0a219256fc173185d28ae51587d68f5f1ebc33c4439880e10e256ac789227d2b4e2cb8a1c959302d47e88ac1813a3c4a55dcafd156340dc78047dd84ca4012313c97d095a1f7479a8fd91dfa189a3bec10d0ef92a3625984de94bb367c649821315e929460d38a5094b312c47704a1fa14628661d587b0942f08ac5c54a1595fa36ac4dbc20b19f926ce1369011020d26765b98d21051a34423eccb9519211aee1198c6e8c07180c2a9820f1519180e14182871575166e74a82e585ca356c64182911ad9154e5588c6b042231fa2a8c6bb1ac50b964ce8c8d0516360a011c5a30aa60bcc2a88a1705ca1cf40118b4f04de319c5c08287136e0e042078ef5143e1f6450c45518aa6008c0bb8b4f04de2db2172c5530e7a008c1798b4f04de0b9435391611702180c50a89b7050a26ca172c55305e609bc172812b096e166c20785a31dea287c3ec8ad485cb09bc7c685530e7a008c1798a1714860b942ad855114333cac77a4a1784f21a3477a4a1585ca19cc7c646038aa61aa435182f304de04ac2169033081e0eec50f839915a9008e2a9817705e62d3c13783110b9e03043e58df90c06285c22c8eb5030640ec5b282b3005e17f411d873d1432008c39a8a1514ba33441468b62942b28545644a198e5a296455f820514322b0456f854515c12afe584828d15cd2966101820b1a2e0a346a64a1784de2e3c0f18f8c8047285c66b802314ba336c66c8a59195a14141b58bce94bb08446838cb117a2297250bcad3142e2afc2a28ad0971f154c3018177169e09bc19b8ba5005e042407f8b8f0be608dc0fb4ba58aa60bcc3018b4f04de3f945c7c1771331180e2a982f304de3ea428a8f8c8aa709bc2a98ba5171e00d45ee859f030e0b5c19c80f301d6180a5eecfe51fde1aba301c26f0c0618047d582d7213a3f225e8c1c31c3213525e7c0450a4a3d7a5e5ce1907212f1e8b28d2297870dac4ab4553971e3f2c5d290970aa63cac73c4ba584de2d3c5d1cd3115ef2bdc67e45b38a5e0142272c4e50b652e5667982011a4d2e3e1378b4f171733f48798d30970b022472385910d652dde2d186ae96a303e40fb4b4f84de103c2d185930bfe190c7634ac585ba19e250fc5ff0a52180a50aca15035a06ac50f4a15942a070c5624af784062bf2557caaf169e2d441018af696a333dc5a7c211040a2b3a4d9cb4f172a26cc5a84b6d8d4e2a1a56acad502552d9e1498bc696cb38240c1802f01fd2c4e66f820f1a192a2663489db18ed26de4db8a8895ab3cac76f4ab78112004a54dcd1118f2083c6ab4a91817202c2544cba518d923d647a80b51dd52a1e0028a89150e2ffa544c00517d92a1e1008bc294c3085c01f49e382ee29324cdc593078505de4cd817710d524f625b84369117047c4454749842233423a3c74716ce33b41468ce08e8f1d1c5b6828519c91d1e149828716c91cee5b18211150d1cd666e8ad50422342a396c72d0406082c5bd472d9512081454846fb9f522f7c37d46ff94c22a6a0bbc1770dfe1cb4182882c8dff05dc04d873d05e624f43e58305105a05a443184a70292397c3c4903510ce3da4589886082ef0cb439e817701361a24179893d06421bfc4f188628dff1f2c555812b10c2047c5808b7710ce0954220ca9d10c90bb637f8e9882ef05dc396873d05e624f43e5832b06421a243f7882d02d6218c2538f170292219c38187071ed21d0c3bd812b10c211041768b8f050e3faa396c1650fdd05de190832b065a1cf4179893d1bf22e143e5868905de1d1c3a4872d0e12260c0bb82110e6a1cec35590e7086e218239dcd651af60a1c6d84735927a0c84353873b1fe22e8c1428d6482ef24f40bb832d06560c8468e8215156e165435486a30e692e16101820b156e1a9c6994b5b8136129c5e849e3894e3e9c0a449db8402081465449d98402083456b49d397ba31da49ec93d0e7926de65989b6927b24f41798e9505e624f41959161132526de6308205191126ce5a7820516b524f64d9832d06560c843d1893d170227644ed89a70d562f2a49ec93d193e24f4141873a93670cac1798491136618f43d149b385e60cac24889b30f472e2c3d18b5e93670bcc195849117d21a9c35186a90b260cb4095841d136612845e782f3065612445f486a7170a1a9c1968db2936712444d289b3041e274c14189e2936726dc14189b297d3290c095863d096e43845f3c5910d592f8e3468f470b212e265ef827c970b0cb41798b8522c20a0c5c44be197c22f8c5b982891a212f8e147828316e12f86636906316a12f7e008800b01412f7666f820715c92f6e3b08d4e97af02242c84bd19faa05224c4c28713112f3655e8c77040631a25e5c6a51c362f3c7194bbd8d561a9467f49b5842226d20aad12902a92e560fd820117792e16196832b179a348a4ddc2111911264e8a8899305220a4c5af4993972a0a54646473593761cd47f88992956f2f2c68e499396ee0a1468947358e6a2f446388993193a08445c28ab70b2602245e784a097a30a0c689820f1ac9) (q (ReplayFast.packedGroup 6 0x24347568912872b0d6c21e4317862e0d6e2198639096e11d432d8f810d16454c2c586770b06399474a861109ed096612c835b072a10f417f8ae0887b172c458439584b20d6c58488aa86b7196c3458861086639441548ec284b3096448a8317915a43bc219811910ca246c129844484b31a2c48a84331d860aa4729406b84b2043c035831102e6440212cc10f013210f412c882d072a218a12cc25910c20d6c18b847f123d0d6e18b891a84b322ac18b88b080d7043c30b806b04b20c5c2df8b6c862f196c23a86410cee3bcc2ad8ea91d0d01ae087806b04b316b4431406b90d210f40878863105a129c035885305fe26543b1814705260d6a035c10f0c2e10f404c8863105a0c5c317814f098e01ac12c43178c2e02640878863062e20b22d6c82d10d211fe6ef886a887b043c4318617013220b4320886910ca0c5e217825990ba0bfc5c084bc824b3f4c32e8e5f087a2b52087c0990b5a049418b8259062212cc264847f0c721ee4087447f862212cc85a8f69086618e43dc83a90d5e1ab478f868f1cb6394212cca9d116a245c40990b510ca0c0412c86bd0b5e0fe4487431790d2049430b8627153a171c43583011bd21d4423f83168c8b165c43246278b5a1fba2e3c65b061a0ad41b986411ed6171c37e88be88771a1438641258132049421d886310c2172e21981190e7d10ee0928099087616b40928301102a246425687e086b70a143a5412388ea190409141258b5a0264188812510c20d6c2e5863908ea189c40d45cb862221841ad891a821f043c32241258b5a185c09285cb08ea206c48f86270c262c5c869811908d61c7c4864627894e3a8c2178119121a1cdc0a345cb8c2e246c092c5ad024a0c440ba84a70cb62a5c2e588650fde24447eb87891cbe051c08c901705f23092092c5ad0c4e2a5c1888175024a0bdc23f865b061a053c3658e6717ee09dc10e8938824b11d432083cb024a3a8a313c8150b5b2d542d6809910c2189c219811910c61cfe18084a70d123e9c0a3462790c610ee4348685094e0c045c08fa70876189c3ef410f8d1e10cc31c8475083a406c0878f2b1cb63fb433b45ad8b5a2a5c435435b88ea10cc31c84b90d163c3c78f86b080d712d43dc8475083a0d1c1ad84f700d63d22310c1190c2644921adc40906b516b643580990b59185e04c88608b5b218405a87b908ea0c3432d82ab056a171c3208f6b0cee10bc2b945ab8b0e169a25fc5c10ca9026604c8866872b377c434430f84262a8a05cc49902c502be3f687f10d0a02ba04cc099153a026405c830f10d6218c23283950c2618ec6038778872b12e477a868d0f5e0b1c621430f817221ac43188691ba21e247398a1d0d0a397c3c3874306020bbc1058fd88133219404c80b909560e544354099813202e425f90b51cd20c442d5816d01fa0c44187806704a634da2d5c9ad0fdd12fe05c88631ba21e4c3ac886b06023812241c4b91d3d04065fe816c813321940808099017212ac40c891f072b0c043f040998e7e1d5412c8685097e12ac20d83010d7a442c76b83170b5616b42d786170c4202643a7839509051d5608087ee8e7f2fac08080b910350a6625882988cab0fe432a470d8136280c4c04131843633f2080c70d0eaa11e4080889306022a7c41b8f890e9e3812080c865060212ac080825702622d54416413186021a142558e6d1aaa04c4857811b0e7d1d56386886910ca1a144318b531ba11c3605c886a8cd319ec712867e8ca7143c75e464589720bd435845c38c4624da2dcc6450b4a3bc2268d14b05dd11fe12c8864817302e4433445f89620fe479f43cb861a0e4e7338a9086eb2d0c611842518590916186824485571b24363845f22ed090e1868242817302e415584790cb60c4454b910f0e190aae1ba80b906220aac78d437581720dd4309863b10c6194c43443758cb63a1c3488e61058e196c7dd82fd1d02218a1a5cea91efd0c5607d83be82673b6c23f4101862e25fc3a840b9826602e44328101062205b46f9848b1efe3d741138c0504b21fba080c30d056a196c18a84790d8a122c26c83df0d92170c2e385a90d3e3a240804315a18a0b6c34f4101858e22fc18d853b0ea902e609980b910c603163f780c5105902e6099886510c6119425584d10f1a1edc3c587690f1239cc72f8787028e052404b865b0b9622d4186846509760c4420d885f0fde21a41f3825922821a1c2dc82c709061a7430984250726165405c844f0cfa14ec2f385a9079604041b7885c817305d41ba80b9091a0d2a099c3150266059c5ae4133862a218c43288b5026509ce139820b05e10c5618a8bff062205c47a18f810cd22192603c11f109119a61138668862b2ffc43288630267119489f87891ce644ec434413185fe051c58b81310e06397c6e787511ce20c5418b813304ae1cfa5ffc47917fb10347764bfb80f6113475c43c5878a3f725fcc4ad21590b3e18682ce8c4f1d143134427829a05b42134bf589122b3624d86b087a30f445664bef860e3b8a135c26b077e2ac41c54bed895a187434d4b45895a42b430e8e568bcb16bc2f24b3b9f1212b438190ac8fab2cec75c47b38a7a16bc3d98b44859f02d416745e593021f542f2414382863c0c06c46b98b5e1ae25f5c68717d312b44c08edb21592f4616c82b48aa335e45d08551052609f46d74ba58eae) (ReplayFast.packedGroup 6 0x1fc432b86850341055644987f9168a2242057c0af02aa11e47348fe302ee0b3c4154155815e0554415873d0485055605782e30966130c88b8de105fe218409581670956047c0bb8e5d151a113c1ef83f90496026c12a8a9516fe0ec41d08329063e0c0c0ae8e4d093e1e6477881550f45092e3fd824b0fe10bfe6f0911708e21ec47f1904707be1fa412a830285c70b8c0b381771fbe2192171c4711fc63ae4419424b8cae092a057c2e310c20bfc23c8de117262a745fe8169015e20ac41b8833023e10ea17fc861063212ac17f87a90636215c42a885310961a1432b861b08d214f434d431b90c2193c095811f06362eba057c0af0ff90c6e3118889112d0c660b4882b106e42c441a42ff9d723f7c231816910563f1c41b42e3895e2d1c1718e771e8205a41ef83f9153a20dc3f4883310621a142f242e3968e11c475c82e310ae215441587ed10a61a140b487a909b6212c129884c85c72d1c23885c705fe1fec3f487fd0c3a05a43e987a909b61f343f882e30fe50c0e41a882f0f6620c217fc471095e0bfc0b484dc85ff026c41b88350c3a24ea173c3eb01ad0b2e7e78bf882a7325c57c820719f104ce099891a81af029406b86f30dea0f3c72f847d215904ce0a98859059604cc44d814b859e05dc734413382a60b2c23c82e710b212b409988611116188c0a587070ef610a46f0887885cf026c38887fe8267054c165847910b212bc1738132859721640a982cb05fe12cc2388b4709021ffc0bb809b03b22bf2165c89910b2054c44d861d0266193c44582ca82672d1c09087ff0266225217fc861023e12ac44c8efb0efe1c2c0a5911701361ffa173c61318b640743e58fe720420b92167c16700ca10cc7b4863905ba3a543918fe683ab07543118fcf13050a5e31c812a84b30cbc617425780d6237a129c53d08de0fc432b86b90ede0d5c3d9876901920dc2125c61f0a7a2012122c06b1205090e0b48c2e83ab3b7444b41a188de14f45f6419980d6216a0b3c1a110c1054e0358908821f37f438941018a4e065480085b0818b08041018bbb1f562a8a051c0db010a1e640f7406b80d6043c1888153018a05c405140c5821e0314035810f0202094c43580b5052e11b425384fd04ae1e243c5878d04be397c73987690f6e44ec0a48869012e12e4893885f07ce059c42e8071173d059e29e83cd06ae179c1b785950b520cec4cd8242820301ac0878311052e13f4125878710d61d0c05a830d1bb2219441d82671e4216fc080886905f2096412281fb0d0e398c0cc8ac905e2184c0ea81cb21bd01ae14b806b145a1fba035c06b021e0316167829680d701ac062829680d7054c1888175021e01ac14b84a709fa1e2472f886b05fe3c84173847f05f2059c5fb83cb02fe2eec106814885ff42b43fc42e782a60c440ba806b1e42098417342cf894e25e2051c0a31059095e27e87930eb201ac45b831b04ae20ea14bc15310c50966087806b062209620b3c311116e3a6a0a9c167052e21842558303021e0d6c2e7806b052e0b3c25982ff04a645d4435815310ba0c6429e883b04be35221adc167052e21841ad84ab06050d6e4328297059e0c440a687db10d50c0e1818689087e0d6c2ad42ff8fde0a5c0b3886109560bfc3f0430187622bf214bc301052d0f161f187b28603059c43084ab021e1a2485983010ab61f7c1adce5f0e8a134214bc53b082e0b3c259829722ea01ac1ad8153078a109c417889f04a6352407280fd147a36ec22583e31be220c229dc35b10c9105e45883c5859e0a5c45e886a86b70a5c1678417147a11347918297059e3afc458429790d60d6c167806b052e12cc188816d078a054c2134297859e1a2c14b88490b720e52213c89f188d0d6e167868b06223c543ed42cf90d2043c167816710c20c0475942cf90d20b3c1ad8427021e186c255886504a63a3a213c311021e109c20b82670b9616fc300886f0a761f3459c8dcf21f1172e087861b029a12ac840868710de3a3c49d87cd0e8627f21e6c3e321e90b3e43583cd0fde0b3c41643cd90d20f3408783110182109a099c59702662fe21e6c86910d620b45fd8beb10c90d6e0b38860859704ac5d74297821e059c4308efb0efe1d64165829721aa08345b242e38eda39ec1e6416782ce171c129855a82cf059c171835b10d5171e090886485c701ac18882e3021e24d418882f51af10a9e15381828b5f0ca44b145ad84222a4a2c5c0dd1f210d0e27f83428af7175c6ed455b8e9a043a288c45514710626151818881b7036c2bd4041803a010227ec797021d01ae332806a89a71bac13c44bd881a221a153c2a7144510fe182843e82cf059c240447f86220bdc332831105c624d460a42b78e3e0adc217446787922d220b3c12102cd096617b82e3126a35e20b3c86510d22fac432825902ce1fba12cc869105a094c12c4445963a217221ec7cb15550e56186809886b71ec432384670752316a18bc649220d0b9e17388b705f23052164c5110add076680981d9143d0b062d78a8084b30bfc6f482c0821f01ac43341018b7e2c3a04cc4fd201d01ae30b806b021e11e41888101090101ae087806b01320c440b883111e3a20f204cc10f00d6026412c8861062e0e54219811905920c0c09242c9894e0d6c219811910ca238c7e98e5f0ea21e241648b9509a612f4463881b07ce))))) (q (q (q (ReplayFast.packedGroup 6 0x36ac0d380e30ab629ec3a2836f0e4636ac57e855b0d6e29ea3a2cdab199201dc57e80e30ab629ec640836f0e21156e0d78d79185e1c8c07e80e51b3a2cd4012855b1b591c8e617865d865e09c2071c1a700ee2bf46648dab0cba29ec1b780e31992424c6d281b11af23fd4386c2d9177d197657e8dab036606bc6d28d790bf217bc6ce8dad004a2cd4617832f01ca05d20d3c07715fa33246d581a70cba3324071870d14f60dbc071872319911c360d98da50bf217bc28a8d9d1b5a40b401282251669069e03b8afd199236ac0d3865d8e1a19741b78a7a8cbb06940d98c9b1b4a19746d68c2f01fa03946ce802516691c36664871314f609c438687371b4a06c439fc2591af11cde28a875a8e1b1c341384713835e1c4a0d3c07715fa36ac13380e31992069c53d8723a12636940d887138e2235e20d3c06b036606bc6d28d790bf236740688c2f065e2094413882108da1f1c3cb40e39992326c64081a5034e29ec6d285f90bde36746d68025166a038c388cc2f065e05d235bc75b2126147c33c44e389161ada1a2c65b0ee23dfa0ecc48b1ee10686357863b043d01de03b84e30342098c6d5821d1b5a3324044837d0f3200dc015821b03b2326c6ca8a7b166a15140d283451b4906860d0827089d301ac49744e380ee20a46648dab214e00d486d8dfd1b4a061c6ca84fb0a8a064c2758a7b09c613a40d88d7883b31abc25c90db03b2326a2fdcf81044e3d0a1e5c17502bd01de03b8cc904ce08746d68dab01121e640508c9b006e00ac2838d9514f606941e58da50bf214ec6ce4077905233241338dfd1b2a429c6d28dab0f32064c2a285fb14f6101c03b470d84b23202385c20919351c0e28a8e0e8d37087410c869a87f703b401590c88347068c1fd8cb88347068c0d28c491909068e52381a314cd1c063808d8d06da29ba380c36706d229ca375c6eb1b3d1bf65238a750412296a347c68f1b311bd637a8c93148e071464246f58dea06e40dd8a728deb35cc0de8a668d731b8c3d6429f8d720a7a379cb2f1506084c58f46eb9926082467a46b98d72069c0d98a468d7b2c7c1048b228d73324c53981a519851a6e2c886c68d1f33cc1048c908d1708cc04c467f8396072432b464981962c921bbc23306ed034e32480d28cef425c0c1818705b218fc33c465d8a2a38320b1ce8d02c5195e84e83308c9303540678af28bcb179453880cd144905260a481f88c5f195422590468c4f00d401e83c28c47005c030461f8896113429c8fae8c3b331c65f842516c1034e50d80d314f9186635782af17b9185e4fb89ed084a25a218dc52f0cea0c6a308c20f1b3d179e291852719850f3e1b583ce8bcb03540648b2a8b97037419c45c78a4e2c6c83f45b98d423f9a2d8c21d208506566fe83be832713ec10e8cfd0afe14d464d80350326067c86d81831bfa36bc6ca8223199214940ca41938a6a326c2d88a7b0446332429281dd1bfa36548748daf0446332410e8701044e2cd40c987210ebe385c4628189174116c61118cc90b6207b46ce45b1875616662a28d948ab708744db4535843a14d22a4c52314f60ec41db8d9d1b2a45b42eb84ff176638022a3c75f0da2385c0868daf1bf6358a29dc50d005206940228369229241ba27ec0430196029a274c0ed04e21c04191824689c736ac6d68da51b5e421c6648417008e1c0459a4195836235e4150829b032a2e8220bc5d10a4615f48378f250e421e543b586150b310d1602385070afa41bc39083451b2a105c1d585d31b390d163af852700520d143b590830846186430282811d0a36ba26dc3cb082f0eac10d84171b39134604481e91af20a3c5d0825f1ec10f2e53d83cb1b2906566b18e170c0e13a2000c5250bc613fc1b385490f361e74703875f032a00041a044ab8bb621920eac1d518a911fe1d88c5488fb10ac588446f84262bf2234c20f1a61119e06a83b7213236540cf836908ce28d46d24467803a067c0e68cc9008a118e03086df0dc2381c3af834109c606521fbc21115f90f2e8b68e0107ee0f2a220c0e5185d10fe57e833b1b5510ee57e8dab042234c2073c0e7185d10a6698912b1b55109e2f18bca882f119c59a441194f636548b683cf803a13fc5ab8ee920f50f362ee8d9c8797174483c43c5844636b21abc51b0eb501fe03f807d06ad0dc606e8c2e86df03dc617435b81fa30ba1abc13116690cee1098c9a863719bc029431985b619fa187c7cb1b290c368438a7a85570c342df82aa8607081c64d42ffa2da3692171c20715f90b3e1118cc8849713bc27a85a68487104487041d99b562e1429a41d59c8e2e2a0d0c0f1185d059e5fb8aa3041a2eea0aecc29061e2eea0aac02b0a8d052e2c48f4a829300ac7bb4133841a26ea06bc06b118502be39e82fa814b218c0998199015e035c052873d0966445c6f087ed1096026c57e815510c21474255885302920fc43818d9d1b9e1db41fc886d109902960a580a510c204ac0b3811f02ee2d32052cde1222e12cc2388481087a3ae48238177193602940aa8afd013608343fd87f1078a1fca0aac47103b102963fc887f0136029457e8a851669035e057815508f22a746f089ab17fa1fac220815d0ffa035c441415d8d0a2fa43f74155909205540ea886082ab11c45a38eb902aa37843d8904707be057406b8883168a22020aec7fb0ffa) (q (ReplayFast.packedGroup 6 0x34c453d80c9035601ac00082d3084e15863938d9d0dca0ec453d8afd18aa457c6fe916c8ab70004237c5830dba14a46f2846e831b09740c6431386da011400084d50a8a1c9c6ca86e5076e29a457e418d8626067c53d8cc900d634c40c68d9d0a67119c0f98dac88cf035429a41f39a62000411a8b8b08ce2bda0c6c0011a620c4c0cf8cc914f601ac0c68da503e60dc457e80cf0a6636b488c85d91c3114ce11a8ba2831b34c400083b118aa063457b43d38b060f4c294846f88de1732189c25d062511a61d48598862701ac664819f166a34c453d80c90a6636742138da50a6a36b4000831308d2158229ac5db0ab514ce59a853314f60004189819f08d214d42b0c58308de14a42b78de50b9914d659a8cc91a6200046d682412232391c3938afd0dca28ca299ccc91a6229ec064819f000236940f9837115fa14464a284fb875245b2234c00105ba07bc0fb855709f611a412044fb8b1213ec7e243f78e020fda200c44d0e71014e2978e4b0a1e15cc23d858316f241c4029418f8b06143c00c84c50a66414436e818f0a2214d20c7c40108f612240c745359c961b745bc866f0cea3cea283cb23040e2c7a09ec13d14350d0e00e8342882f146c7d5841709ed13ee1878637130d13a68328e0089b72f7c0a0446f8612143c04c4115822a09da234c2dd0b06195c00c830f1ef9105e87d86ce87ef365c538836b1b1504f652d8207148d04de09b813c87c300347e643db8a1e15a40db43c5932226e4106894e86ef12e4566885086e33eac7df909886df2a3c578842515f5034e0698a5f15ba0344693433b935e257c4a7430f8c5a1b3a186c51707b509866498af5040e33d2122d1a71545063e31b89768263002c09d40e38bf62e32000c001026208bc0c7800101c607346d28dab0262085c2fe8d310bbe2192071c001026208bc6d580010262085c6988dad0baa21946d582171a62038c2fe40539cb6014a0c7cc9b1b5611a40988217000104c65888829026233f46d58001031e0f120f6c1c50e7d063e2e88da5214e082c57e41318002063c098419383ae08e419841319622000409888291b5633f4132820b15fa429c01a90db136219dc275873f1b4a312c46d81c5061904c60008131031f20a40e38b1082632c444148245000233f46d5826704162bf44d8803d09d60672080c01d002e2bc2023c5e506de297a01ec007001a0282000c0011b5600f40808d310262011c1fb418d83c628c2023ccc91b56011c0cf8cc91a6236942ef818d166a083c06d8c9b14f607dc2a282d7061d06360358bcb0192033453d842b1b39011e0448d311b56011c2ea87d11b59011e6988047166a44ac1e681e30b9504c65888101807a0974000403d9b5600f469883f7026236946d5803d1a62177c0358cc90002067c080818d16220f3406d80c117962cd20c6cdab007a44ba080c1311b4a36ac01e8d310bbe13ec0358cc90002067c53d81f703e60114163803516220f3430c80c117962cd411a85fd1b5a13a4498857d0202105c3e08f24807b36ac000818d15fa00f40ee833a807b063457e8cc9026236946d58001007a26dc6d28dab0ba208746d6403d94f6067c04d81ed1b3a09841ad803c831b04c46d58001031a03b40ee802b06fa15820c6cda509f633240cf818f006a392459a8371031a17440c98dac86e329ec8b6836d075636720c7cda51992326c0c785d10a6a36b20c7c4fb033e08240c98cfd1b5a15f426d41319b5604c469883f71b5604c469883710bc236742ea8dad0002063c2b185570ad210a458883cd0b1e0ff41bb85cc86e304c46988001031e15a46d584e907ee15b40358569124a34c46648dab033e011c2148b3503ca29ec58883cd046a03846d68d9d0afa0f842e3418f9b5604c469883f7026234c46648dab0002067c0c785cf0baa17846d68d9d0a520eac6ca8505085207940f18a7b113a011400e83650341063e6988cc91b56011c59a842916220dc41e6404780d6067c023820f1936079453d80c9031e096a098cdab0002077c64d813108dd13461f688208263332400084d1026200046d581df0e1513460ef8c9b03d629ec00d8dab0a0e067c59a820919fa08746d684d12105188e59782051645156e70c911888fb00d45ef81270fc50f36044879886df1924693434199e6415c579410f8dd21b7a01ec06b1045000601e8cc9021e36941a08d31035a36ac21482111bfa2bf46ca847d000236721a0ca7b0852069e6fe8598821f00f408741a1868241cc3ae404f8096013a087cd311b56038e108820f15fa425c64d4077891a1e9201ec07715fa038c0d3803d021e098c6d58213193601ac46681a10b2e2342087c03d01c601dc57e8dab0e220dba01ec07715fa36ac01e8213021e326a01ec1a701c601ac03b8afd1b56084c64d803d0136200c38686b6834f038c035807715fa33246d581a706de1c8c13188cd0ab629ec39b80fb079a36922adc0c100d6233c2ad86230dc21d7c4b08dfd1b291c8e57e8dab0e2337f404d88090b2e07643c7880c8c470114311455b80d60d94804879086df01dc21f41a780ee2bf46d582131936043c6d5807715fa038c1098c9b06de00f484987111af2312c28f875a807b173c57e8cc91b5629ec00b803d1b4a13ec6fe809b22da2f3a01ec5f9034e00f41df436f8136202a0d3c515030d038e03b8afd1992) (ReplayFast.packedGroup 6 0x14c53d806b00fe0354664823b1b5a039c6d281c30bb22332073c07f014603542d98cc881ab014c03580a314f634c40d588031196233403f80d51b3a0f9c05b88c881ab01ac073880280ff028c698805314f601ac000807f01aa36940e188cd0bb236b4117846681ab01fc0518d3114f627ec4fc80010a5e392c08080d51b3a01fc0518d3100a601ac00088cd1196200c2ed83e71b5a063c46440d581460004287807f0a5e15cc72589f913f634c453d80d5020306fc0c940d58146014c0358409100501fe53d8b35014634c4029806b000233240d588cd00fe369416985e30ac101fe53d8d31199206ac05180010a1e06d42c185290dba040403f40a39a6229ec00080a301a7033c06a80d28147043c0f9822d046e028c6ce8d311b4a178c029806b14f60db4492838b00020edc57b4237821e07cc0e6822d171507ce0518d9d021e067c6988a7b00d614cc66440a3821e34c4029806b014608ec6d681f31b4a1764073882283e7043c051822d014607345c540a394f6000466480a308d23692051c001021e34c405181ed8b12023c0ff40a397162bdc0f180e10145043e698805314f601ac0008b350192043c6d281ed1b3a178c1b68823124a040c1db838a83db043c6d28d31166a067c00081ed06e236b20f6c1ed045e0b420f6c10f1b4a34c453d8b350192067c03580011992109c2348d9c821f067c698810f1b5a06d40e681ed095636720f6c47f000106d66988b351b5a000453d80c900d6332483b85350e4e367437283b114662bf2087c5290002160c287807f09ee0064367830f1bae04066f2868b0b9901fe29480010b0634c457b8b8b082e0062029c05304ca014c03f822114f6000459a818d00fe014c10b8cfd0202014c53d810f03da3692087c1b500a601fc53d89fb13f200042878e411f3e326c0dc8192820329ec03f8053036a2cd40f98dad02023694021810f1b3a0db42bd86b90ad1043e0da805314f601fc59a81f31b5a04046d2800107622bf400b80a68203010c000850f1d7a0d9410b8cfd010204046ce83c90ad2043c27e410181020d94000850f00860ec41bc8afd1b2a04048af86e1040e326c2a3818700722e820f9c053044601fa0dac25d00a5063606580c301a70c046ce40a794f62cd40218001075236548b684e880a701fc53d80011a62014c0c681f3036a070c64d8da5213214bc2f585f315fa36b46ce80d3014e2cd41168af6814f426428d85cf008601f41e480a70de21ddc57b83db07ea0d942ba41f3831a014c03f81f3166a08ec2d98601045a0b420f9c18d00a6173c6988a7b00d603240f98dad04b61cc439786e30dd208dc6d286bf082108de02180010be636741e48569014e0da403e859883e7032402185cf00d600042f685eb1b3a36941b685690dca1ccc12d418d80fe08dc0cf80531a6201fc0008b35031a36940f98dad0c020dc61d4841083e706340f940539a6201fc53d80531b4a070c1b883d3047636b42ec884287a70dc46988a7b00a636940e1807f00022cd406483d31b5a176420888090a920ea4081446799fa2e2c101909915f90f4e1178b8b0002146c84c83d286e301fc1b88237845a08dc19881c917150dc66988a7b00a636940e1806b166a03241b88dad0a461764208825b0e621cbc3cf878108ce36741b683c909ca41ea233c3a900010dc602981f300fd0b46698800107622bda0f9c22f0cfe2e2a029cd3100fe29ec4fd89f9000214bc2878053033e06fc2b88193863635e2029c07f0a5e014c0c982d100a207cc03f42d19a6236b46ce85db0002143c2978b350792063446a8de30ae507ce0eb82370661064e000850f0ab606360e681d7142e0cc2029c0010326014a03fc07f04ca01fc2e78cc914f601ac0008d31035606346d281f31b5a4464703872f04b6033c28841f3999229ec03f8d31031a36940d585cf00d600042f68d9d01aa2f2c1b88b34831b06ac03580010bd617cc6d684671b3901fe6648a7b000206340f9807f1b4a06cc1688dad08de2cd410d8cfd034e14462a48afc834f081c0d38c9a88df06cc0229077078e1c9c6ce86e501960db42b442d1845229ec0d98045166a06bc6ce80cb06da46842b441af80020ec457e8a7b018606cc288800080ff07cc0c68a7b19920114000850f08de086c67e82291b5a0b446ce856f15fa01fc00b82071936061c6fe80391b2a2e842a38c2f0e420cbc83f81af1af115be00090991c92326c01b853b1b290b46000821b19fa01ac1d88afd040e326c4c28281185e0cbc6bc81af20fe2f54168446f800207cc0c68cc914f62cd42378dad0afa36742e581a5035e15bc64d8d791c96429c8d284f11d3a37f41bb45cb8792032c022800120fe1c9c37286ef0ad2029c1b4807f0b3336541db8afc8afb0f1c2b78713081215da1e3c00107622bf4061807f008a41fc39386e50dde457c0538365078e30bc07e841888df00040c6846e8adf06940d78c9b1af20b644c241f3831a332453d806b000234c40d581f31b5a446423387291b3a1e0c2be8da50ade13e428c916d20f515f6000850f0adf00042adc3b107a715bc00041f3999206342ad8a7b1a6200040f98371846a2e2c1b88af683e700041e981f31b3915a60008a6900c22bf400d90991935156e53d8d31035601ac0008b350ad23694287855b1b5a119c6ce83b10adf2e8c0db8c548ad3))) (q (ReplayFast.packedGroup 6 0xb8e1248602857b08ec15e42d395c616b2037c06f10390b461848698859f08ec85542cd85e6140a164c4af0d01031e02280c6856f0184698427590ca28b413a42a984760c1c7d04275824a1fba129c26302ca0cd411dc06b00de0bcc42d406f80de21a2051c0a3144e225a0f9c89716b61ff20dacf93215906be035890080df01bc0f941ab9b662aa43b08a08834f2aa45ed8db2823b274c4ec8bcc80df0474435806f05f1063656b821318d101be0378e6b105901be037818d024a1fbc0d78134831b01bc09282d9094a06348828dd108d6218432086790ace21720c6c7891cbe42b43f741358ff61eec0d7870f07d22202037c06100de246409a811d00de018448d413590ca04d4037806115a61f347c488ac826b01bc0da886500de0494342806117d21fda037c86900d604d442d818d00de3c64416406f90ca12941408ad3034e1f5c3f783071d2e05940558a1304c61334037817f10ba15b457f418d823a21aa0a8d0dd220904960928a12826b04d408e8151031a21942368687094a08ec89d87cd0fae39ec74b8f531eb6133445485a906b2229a0c6cf19115d05461108898826b219442d8151142604d423681ab0fdd05464328125044204d65168816824b097c16b83070c5504760c6831105f1020e34384bb024a44fc86987870f122e046e7874304a6047408d815105de25f40418275026a1b5a14ccb7b1a7210946a6418d90b6063489c81f310b6063416c8e5310d2096e430846504b509ae246844f0f7d096e89f87891ce644ec4324253883612a436d423b894a44ec1f38db6836b01ac0308900836709940d941a7895a069a0d5c4a513fe44ea0c6c869031a06ac0f9826f036608ea0d5c061031a06d443181ab0477218411bcf1110cd06d60c681f3064206d41108891110244ec1f38a2a84431a1c256864503f342ec26041f380c2218a0dfc005189906d605b8f74836716fc77b83091f760264245840083570c243f38099055206ca0c6c18d00c206ac3fe87f70ff61a1c2568f110982398c43087870f12184c25a87431cbe39cc7ec8f350d3a0464105843705de0d4417e85b483570634030809b0356223425390ad1cbe1e2436c8875056e0ffc430888107d2128a0d5c1ab094e11b40d790ad1cbe1e2426786d907d221dc1ff8882835f129c5d241ab80c2223c0d5809b1fb21c1c3b4830900c206bc2da887d036a21c477c884105ae139a0d5c061111e026c19683211fb206ac0d785b50e0e21c443e85a10ed23be4420855f0fb906d62d0840708720d242ae826a836712d43f241af8b7a1be41ea41ab887216d20c6c86500c206ac0c687fc835701845f58a2d111d069e3ab8b948327022434d418f95de348c1088d80831b1fdc3fd8f87227505363d8886080c30184270816b033101fe035892c80cf019c4524061896201fc23c8a9d09b2411c26e8199204205a4196817706421fbc34f8061031a053444d83d1110506360a6883680c31a7c03088928153132c052407f833201fc823844d1f6a01fc0548198821f411c22584be8153411c2258df109620fe426f817702d2111c3d883970c5e37840548009001605042e085c514b21a54872824b053102a62c58df480ff219c3f781990962378408787b1090211c4205832b065a05dc19080a9031a053c36286c70cc2197c1648681109e1534434843d03f2423c382883910860b3403f418d89020c8418b8098815312040bb80a909020cb40b487b1029a0182087c19910c20634095810f0d2e186c3278c07175d043e0878868831b066443082f310d2186c04d893a8153226c44980a910ed053604d82550b2e2b941d88a08821f2c0439e41019fbe3ae4817816c81b31f5c37b80d881cf10341df40e38e3a05f206ac06b1209034e0358810815302a44414061912a018441940a98d12094a053c4ed2029028e182883680ff165c12a809b1a3e0ec456d406196761fe202dc7fb00b621d2000c05314f601fc03080a3043633f40008da504e2088406f8cc9034e2bf2000c07f0002028c030805308824242051c07f00a629ec0358b35014e36740518da506da02a46d683c90bae034a054c223199206cc18940a3814e367453d8b350146014c03580a91b5a0f2406a8821103e378c1f740d5814e367459a80a91b5a0f24029806b223a23fa054c07f00c2000429486dd0b06006445080e30b99029e03f806100a609c41ad807e80c3018406080531fe9028e0c6800080c301fc0518221014601fc029806b1992029c6ce80d51b5a018464d81df1b4a175c220882280c329ec0cf807f0146086c66480d51b5a41fc39386e5014e36740228cfd00a601ac00d80a900c2134441140d5814608a403f40a981be0b8a053ca7b00fe0004051821b19fa0ec457e80a71b4a13ec4ab40a780020ec457e81df0605028e03f805314f601ac59a80a31992074c6d280a91b5a029c6ce85d706da0f24069c9251bc624aa053c07f014633240e98da5038e326c53d801b033e029a054c07f059e028e0cf80a31b4a29ec05483131b3902a60d78b34814729ec59a8043033e014c0518d9d01a636b41e490770e4e1bbc0548c2f029a05c2069cb3500fe1b340518d9d14f601fc0ef8c9b00360004021819f040e2bf41db8d9506d2118a051c07f03be326c000819f14f60ec41e38afd0b6236b203fca7b000234c406980a31a62) (q (ReplayFast.packedGroup 6 0x37f481d81850306446c8208139127a13bc005886104f6105c14c845d088a2afc14682030e69049e0bb89e307060c1c12140b182ee0c7c733815f01620584246849d0076113c09386a707850dbe5ba836f04222e746c784251b5113366148bbb041e2fda0ebc22f03ae17f200fc01f222e218a0c6cb15224208240c6433394e2175c53941ab8d4e06aa17ec2fd066513061e180f507750c560768314894b324c3088d28849f093c43240bb81761292093c127025600ec51f44bf9a3612ee10e8c0086931fd4491892907c624ba14ac349052a0a3c5b34295983a0a545dc40a389762a8405144bb967e2d041418b3686930d245a544ab895626344f2828b139512ae2558989133d12ae141829113a907e611d806103f112a64de8f3712c902ee0fd811d05c2218405d8201195632842128b5e894f02ec2528203161a2ec458144a59a1e2dbc2128d02894726bc4e3820312a511be286802903760d9c38e917c88db2c1c235cca5040e3422234c1c71361119e72c85a70b060d2a20bc4670e6a105c212873a88cf08141058a5685a7119c234828505a62d8a234c7491595119e396820504160a1456c44659442084453144638dfe11741428444888311042318d57051a35fa231c44105260a146b4445d9a2e2b9c1018ce2888b1cb45b5444197522e1c1438b908873154c68b820d15cd10ce1948992847b154c5af828504790b8e19583828267265c1718a9b02662bb41458ab28847097409c441b80c23a4220bccd715a100160028c3a8823081c6464401891640321e3c3d1078e31ec0c343ff8d5e0c34259847912ed06ae0d5832d05510fee60a828718590fd613f82be87df0ec477640c5800a30a45f280c517ed0fa66098bc88783172432a42d186122f44168436184920d841bc439d87d60f94492439b813a0e6c1e04393a2c635446e385e31b8105660ac8d3d1a8a174c6a3415982b217742eb8d4a82b3056469f437994aa176c2f08dc286c317642f18dbc86b725544d2434987de2d02199cbc922f208045f84321800a2992166c383059a2a1a185c20b19bd0bc6600837d18dd0ae66fe82b885db1f2c1764245843a0912166c0891ec10aa65e48c4d04262ab2137d053079d096e8b08ebb04f108de32382208243048419042219d760f420fcc8f311ee170c49941f38bba34a20daca11140210944b6416382c611741b087a682c70e741ee849d02c506ce04180a482a3014405241259176230447d854111dd028e5db82851771007e0da81250cca020c028801f014606cc44d401f824a11b404184230d0e44fc7fd8e6302a207e43c486151cbe007c7ec41b590d20884092401f803e1a1c3c3874304161df41784125824a219c0418ffd13d10496092891d036a04961a48125113506d678c83e8824b020c58e887908d6054431090d28107218423284a7036a096c43081250106008c0f9880e824b096c04184cb00a2008c0924083810608da092c16f024908de11b88608107096c89c839304b644e4265805104b60b3418588610552132c02882cd050209bc1ad82fd08ca3c64041889a859b008c0b782cc84b7096c1bc886113d2416c0f984cb107e215a12dc37920b6218412d8237846e21a212dc37905b208ec140886108ca0144265905b04b60fec19983f502dd0fee17e808310d10fd6199807b0661096e028825b106d0fbe1488b3687d30144457439390c20e4c78c81f311c50e4e430805103e6228a1bcc86b06933c64185c05110590aa63fe80510fd239ac3ff42759a0a350c1018b0484e716bc12c426b860e0e4a11fc249065209620acc5d11a8104d61bc90f680a301ac028885a80e72e2c5c28c5480a304d43f78051094e2e3c433405182b204d402884cb08ea08fc25b84331ed218e4427803b2036019416e807300a605dc5e0423f82b211d425a8869163a217423590d31e5a05420acc86102b207ce08f89a282b30144424413583320594028830704c604d40ac8774826b098c1838165066e0b745094125847630ba028c051033101ee07b800080a30aa413a81250476132c0288bef0692096409a8053041a422464d405183e609d4132812500a208ec11f884700f61ff211fc23f113507ce1358275060e09941ad812500a208ec13981f285572bdc05d4273858e129c139846d206a1e2c3c2866b0c262dda139c7fb00f62112135c275060e08ec7714253989635e211fc30b066104d655d805280f7093412c405184ea08ec1408265060e04d477b8ed90b7e01ec15586930cc20144852823e826b09d4132830706b60a0409a82c72006219c2368fe109823c443c588610f0a19b441d8543088905660b283071ee609ac0ac41358d0e09d4132830706b6094c09a846d0982398c0fc81510f0e1e2430981190e86397c15f82731fb1096612c8d3083f312940fc43db810e136a18dc1d706350f5601a867687a701846d242d384220b4a1e8c23b20b10f3e11d8ff6878f08ec7854379a2aa216a057c23b015d070e0e183ce86e302cc01e436584763e821adc23b1f8107460e883fa86b308ec77243518476198a1a4c23b0b3d0c86030851c858708ec16142bf84760afa162c23b05890aee11d82ba85f708ec17d42f584760bd217bc23b05ed0c5e11d8a8a862708ec47643058476317a181c06122ad0c0611d8e0885f308ec4fd42f385021542177c30711e9) (ReplayFast.packedGroup 6 0x14240869184825b04b41aec9f904761f2a15ec515057901364a7804d137106a6211835d0352251c149895086bb108c4b58293141506a62ca82110846259414989c4825b10742108451088e13a41c380351f562d647048fa90a2a0e341ae8c5f002604b404489af10c206a410284a8870f13a41c38407092a107c2288487088e0f0c7f2903b005e0e344c285650b3a0e22274c23b13f10e267e284a28007271c0018952870f1144223838921260e1a219c0cf17850bde4fc80af062e0c4c21982f689cf014c1ab904489cb40dc02942d783160b5c0c344db823e02ea26cc2c31706007a08ac675022a1182105cfe50415055e27884eb02ad13461ed8e32824b13448898f3d058a0e2c09244d185022a9c7188a6a88eb17742eb8da68357175c0d543ed854629220abc47502ad0f9e1f383e307da23c21f3c8eb07ce239a257c0bb1f8910f60ff84ed09ea0f1a213c5910941015e22a84510842015a205c6bd165d0d862838a8285db146c78242cb8d921b1c226848b09b909ce1e8814e824311c4257843d05ae048200fc101003d06b60d68b8a849b00247f2401f84ae09348018273003e0304057816f1f2d093600f825704e622e41268265018202bc0b78bf68573145c1db836084e70144470401f80d6237c4078023003d06b65888fab174502d627680b4833306b4213414d84e6307a090c2b905d904060cc8101222e1fba087c9af137208144fa4101821e217c08084b1153a102c0308ecb1b3a0f94485410190be048408084b108160184765814d1b3a186c16583e510f112ae03589268243048443441018faa12ac080405780ae004a267c2a321cd12ae2588e290331119655c879888c739142c984ed214111664c889f5041e26e2104c9af13ea08244c8444f94ea297c1078a4685a709fc16141ab803a06aa0c7c2fb0d521a9c169818f058e08ec3e58b59015e3fc46fd899b08c50b4e2278595031e08ec5ac80af1fe2147c6fd82d2889f41ac00488d9031e08ec5ac8ff1015e1164108844e88b30b1c2b580ae889f2ba41428a94831f12ac11d8b5920d600bc22c841b031e07240f184650f9635242278d3a895708ec5ac906b005e116420d818f0392078c53184658956119453f44ab84761f2c2558b0b019e333c6e28bc31b6912ae1088b0716060844248c545158d11764e089c30941113e2a28cb4888b2b5c1028b0a8887063c195823b16b2106c212caad189a0844602418f84762d6420d818e884725344da89e088371a9c17d441783c22efa134c26901610fce1f982910506275a1f9c9a1050e262a145c9e70516263a1f5c5d51b810fa63078694875b44a42554379941e17645034375875a1f0a1b0c60b0c990d461a8892907d620821a8c3f307ce207a1a4c06b06910c7e12e82f485df08ec24842ab87d202ba153c97112ea08344a5429982223c3a14ac5410bd102be057806b0476237a0adc0010eb634c2055c0510156056a13cc51b1c4509ae12f8186849f120c84c89d084870b6c4b341658bc636920acc11f067102ae0b2830704d6098c05582ee820b05641b085df06f102d627883991cfd01de25c8dfd030e0c0420090c68097099c05a840f0486059409b8105020e012c03b424380a2056e87e81ae80ef103c05a824f0486056c6fe904d00ed012e0258ac08487103c082809d0485093e01a802f0205090e09b89b2843f14e427b420b8f960eea0d5c4ff06ce148c221418595d22a541468b0c82f305c4082416199fe091a0afc25d0175055e72d867c827303b47804127997a29b46c285451b0d047e0f082d7070210f402940bb823e147c84480b100a602c408f851f21124104093863b017637f41328de114f615dc6d28d7922da1892093c0b1023e147c0c380091362049c8708ba2824f02c408f851f030e00244d89089155e164435984b300a5016e02d8844823f049c28d811f017604e434683c6827302c4093851b2112106c029412781621aba08fc0b1043d02ee1508dfd140a24f405882a7001200d435790e110c20aac1978374816308ec0bb80a3017602c401180a3107605dc39e8179049e2ed2058c0a3016205dc11d8139024e25c44b78bb7023e0e0c5de8a4c823f05dc4b789710e7a0f6c08f8351166e30c435386a321c62a1a09cc49104ee2f7c5264127814605dc39e812717e60a2c1448c03167a1a9c16641278e7a028c0588177041a304c0bb82cd0d4a1aac08f8a4d1296252467f411f82ee0b3435283db0626391c4b98e32817740ec70481391331028e08f80bb01460ca439e81ab05c9047e05d832902ee1cf411d811f0c163a5414a411f847609e205dc0a3047606140c18753023d028e131823b1c120ca40bb873d17be02ec019829504fa028a05dc0b107b600f45ef83510476382419481770e7a2adc009808b04ee06fc11d86a50d4e0edc2248a43147e40e2055c09f015502c60588177047609ac01983071c121cf405d8329200e028a05dc15702ee02c40938351047609ac01980371c121a9c17080bb10c1055e0bb80b1024e08ec7048a86824f3914044826b142613c47b08007033a00fa058c1770476049c0ab821b016229820abc127065205dc11d831f200e047c39e81570d4e0b920abc12702ee08ec18f90071286047e194873d047637f422c84232076446c49e874708822184105811f02ad049e39e823b024e)))) (q (q (ReplayFast.packedGroup 6 0x6ec0374247804e11920e8c1d1040a1d1a122c1e702d908f611d8e30842300741b590ec841f02c417d4179846a05e2106c41d223d07e6057823b075907460e8899c83b307645f041c987e60a2c4e64185803e2192086c249155204342228afd047602bc0c787cb161a07e40c28b03031613bc28a915b160e2ba41438aef082e07242488a20821b092410882031b563434057818f1b9a083401c8873021908361088dab04761f2c6da8249031e373405782031a1a062c0c184ef0a2a456c6e28d6b050e360420b81c914fe10cc6674185815e00e40c241f9815e08ec0c182b3030b21cc0c241e380d60d420ecc23d041a083c5758283087107460e88293050a34620e8cb7d050e2dc20e2c08303f1070e0c78b59155d041608288648133145c04c8ecd0f9106c66118c2b146e309c5fb81c3163102d60d882fb0d4e0ac4163832b0652110c05881a707020c4c0198e2f0c7a453c5ef81c50c6621940df81ff0fa202d4053837913910716194832b00460b320d8c2b1033b0a5c17d4193941a272410789a482db0254138407f80fe0f8c255416b873a24ac1f8892082bb127c67f4149965a2c845128545165105166d28d951992151453d402195fa411464d821b042e00842808b351cde3322097c17302b90256080809504ce09947fa411197be0f3a03bc03500ed04366b5828d1755025613282f480df06c40e28a4080c30254037802d022204340908061024a04ba030c06f02220434090809500c20cbc0c98144825f445c0378111021a048404a806105e104966f0810100c2027c0158033089e287c1c0857700b6129485f8864824300d416b41119bc212c404a806f00c204446008aaf0242380c4cd411189620254037806106460cbc165848109ba08741c0844d1a361b146fe81d8821b02540378061021a0c8c1978193028a12041c080611c120a6c49c410d821a0254088840d00c20f34588411189da02540308e4518dd0436258809500de018477684df088e113419783250d8a127c20084e30a42043204ac06f005a018408084b102220c0c125812502d60cbc19280950a32146c8838ca708fe3bb422686c509360ef45ef827f22260b0a092c10102220c0c258806109ba137c22683b1025e146c18486c9048a0cd2088c10100de00b428b80950902416c6e94095867a0c94711902c80df01bc3308095005a04046f090f1089a0fbc88b865f00c20c24198825d013201e428b851b04a6016c09e821d04e61b1a04ac095061204940308111087d049628f809882230184184833104ba445c037844d0cc2114c75584c7032600f41ed84b11dda411c0ce83a120da12843608246812b0254037865f00c20c2419883d1029e1b1c10e8828812b445c037844d08b600b40308de10612026419885210a2a097403c8253071a016c53d406fa22e00b403780610222025409286c5029e052428f85150a4206040308de103b2055453d825300b50526030882880df01bc193812500c202540df406f824a0184088809509de00b42638c6f155e043c28f87990a422f7c13f830318b601bc258814f157104960308125012b025486541258222145c8838de10202143c28d8519005a01840b68ba320be00f45ef83b1029204920b6c1110a36143c28b91071bc212c408085a51d5600b4030816d04c2094c12e8fb500f215e437a88db10160b9c46b416d898e2f7c1d382f707b6444c25082cf029d0446866905b00c20444865406fa0a601ba088c12f096204440e886c902da0c9c23490a70c3e13720e8cfa30d223a2a0b6cde10d921b0c19381d90902380a088c095025e01840888d1a825f169c71186930d850446258809500c2026419384df076220a204ac21d1ffd00b623c82d1005a2ffc0808479068a09c432d86910d26053c7be8318805b12c4088809500c204bc637802d02da18c431f8e8a82db08cc15a402d9be600b45ff865b0b1a1b22097c0950a3e37cc0168bff025d04560308114825f0e540b6411188f2196c65d80950202044423341158966435a04acbff216e22fc32d847900c2131c6f08095025e0b6c0f185570ac60d2c0da8f7d083e3a9c13b8115001e411c1b141b58b1e160c637412f812a378445f81b5012a378445f810100c2122c24b849f025e42dc2458df3064a16320dac10100c23bbc7bf86dd0e061aea097c3730dba1c0c600810da1b231ba04ad0b7117e04040f48345091619746f940678b1e17f2016c47905a1009e013841d10c1009e4fc8027005a0c5c20e812d1c0606d2016c71b004e0bb40e3803906ae02540168229004e0d5c01c82ed038e0254016822508a6009c17680390d06125c36589eb04ba126421084551f0a019a016c499092a00b204ac1c703be11442298959043a14e2016c09500ad009e24a8487083a04b470183c3214e009c20e812d1c06114c223810d06263fc433e89dd13da27cc4fb8667025e00b449f836b0a8a234c0e389a8825f07140d8893f03a226a2086c10d063e0c02086d0a7083a04b4701861713da27cc874893f06d62172013c2ad006a392415681db006a061c27683011c120a6c72289af0542436c853841d025a380c30b89cf12d227cc4ad810d13da009c21a893e804f009c1a1812f0eb90ab60ed841d025a380c24a8487055a40ec1e142ad883a04b4701828104760ab414d82af13ee27b430b89cf12d2) (q (ReplayFast.packedGroup 6 0x8c0ea4057884e08c402b40cd999203340cc41ef804629ea0ecc0231a61075e0118cc883a3076c0b640638e2e381c0c8405da0fe1c9c3728581008a018c02e83e507e2171a0e4c3c909f907161b4916722bd06c61ed8dee8357008c6d541a982023f120d1c173027d06760ba813e8317008c81e4185804631520c1c02307ed044e01189f8821700b41064107804627ba079c0231b3903760118b8a818b008c3118b248103008c06281011bc2219406e80810aee14fa06ec02300b2031415883d505b2068c01e908d0de90316158810110ca0374040847308f2211c1f780c481bb008c6f081010cca15dc85e8da4818b008c79840819bc2016a034c0231b49007601180351f562d640c191af03161f2c0cf8da309de13e40348c5f038e29cc062801d1f222cb200ec0231b1a03146618045003a0df40118cc31b3e33d42bf808101ba089c6d085e720ee1c84368876b0216181c13d8d5e81bb008c67a808120ea1c84368810b04f618a2062c02301e2309a034c023235e1f2c6c68fab1b3e00d40c1819f1a5203146cb80f300d203740758b2d07ee29cc00e80411f5a2d5a079c0231f5646bc6cf8d29040a0f3467a40c5804646bc7d58d9f1a52081467a80c5079903860118c26818b008c8d780f3184d01a601180350306067c3e591af16b23eac062808917ee309c6118c290bbe061407080690026041c20b829d07f6044c6044107804630940608107146e08d4116821103562f62070c0231846309c06080e101de06c451b822f04222f4a0c7c023162105de011882900460a340448f6109b22f7c086414d80461aba09fc023185d04ce011882882570b6416d816c823b008c266410d84fe13d40ff4109804610fa082c023142903fe0118000816303fc04a802301fe02c475a82bf0a2a041415084d2820b02c475a851508f619ec32c83c681ff008c0588eb50a2a061c004843d155d02c60ef80af804610ea051c399098101be0378a4b0146294452240a3837a04fa011c02305e9025e577841119dd023607e81be804702bc04b802304760bec0bb826901460414251909501fe042408e86a506ea3f94046800b01560502051c2fb015e12e405882690476027c051810d074e1a9c1db86a502660e0451f8437229e1122051c2fb02ee008c11d80a2815f0a1c0118bf102562ab4057823b05f60bd40df918b04061a9c873814d18a60a4c5a6412b84760bd45ef8e2f025608ec17a8bdf1c5e0cb41958177031e2d647d5847d056a07140d4418f815e08ec08689930f460ee415c412b804602bc11d81bf1f564184194818e81473eac0df409785ea028c04b8023047602bc0ce8aef02562af4148828f05062c3454a89a7022609f2095c12b033b028c01180af047606745ac83051f563ea427781c90f322f7c31e827b03a107260ce823b1f56008c07581be8353008c6878dcd040a354a0cec19d0046043419681be833b028c20d8133815e264c11e82e48147028c09982f506520cac0c7410d80462a240868b12831f008c5f890d1180904ce11d9108814704cc05182c28267008c11d8329082e0472051c02303ce078408e4097812e04cc011811d031e063405181e7015e08ec17d86a70b36264a051c16d01460bea0c7c133012e008c08e80f7231504ce04b812b860a00bc11d8fe5020904360118a8913b62d3a082c023016b04346a7830b15c90196432803f858e371c6e285d51a91008e17a802304ba083a011c2f50046391c011823b00ca00fc17d80b5049a438205ac023015e1aac35381f919fe0bbc0e4403f804608ec01f80b5110a438205ac023047600fc873832b054e008c25a841d00ca33fa01fc20f070200fc011823b031e38447f240658d4a0bea01fc2ef06560aaa011c0b5007e063c171803f016a008c0c780af047606748b081d8807f02d4011823b015e164c01f82fb041e0c740328485051619e409585630aae06a473f40b5847602d472284ed1f52008c1158593063a02242c882fb041e019477886a903de07c41bf8270816b008c01fc2fb041e0b745b9402385f6083c0998381096e0bbc0bb859304760b2c14d80891c8a190c2c884f11de202d438f8105075610c422482890046075c01f83da8513375c1448864820b17fc6eb8104853708ec17d84b705960e0a099c2fb02ee083c11d833709720b2c16682d1002204cc13e8be30d5904ce057823b02660a6c0ec42d185f612e42c9820f02ee0cdc16683c304760b2c057859103fe3bc417784ed09ea194421681d8859b08ec17d84b90596164c0448e450c86164427684f109ea08ac77881f103de194421585ff1e1a375a165c5930f96189c1e180891a010ad611d8301235e2b12144c0af056a0b1c6b3828919490b1e6e58d4f0ba2177c6a842c384760b7a15acbab175a17445d342b39cb619ea052c1ff0c12164c721402d899600b4052406780ce2aba14bc4b1052d0ac603080a8855f026c40042ad83be466a0cec23b03390a8627784f30ae50a6e00888850f7a277a14bc3990c4d0a3604a81a68517123438a428785ea05dc17d42859c8a12ea13bc59d061e18ec121409383c24222048c4ed03fe024404984a1061243920f9c2770bc207ca13bcd970bbe349a139c457071909c621583ba84cf1ea4701426587ce0612130c48d19fd07460e88440843f00bc7f241bb88a2107c10f406f9496) (ReplayFast.packedGroup 6 0x11c46fa404d809a317c04c4023804607ca142c023050909de011827680cf008c033437980460dea0a4c0230291054e0118152828b008c0a24377804611621a0c02306810dce0118628836b008c0da412f804604ba0b3c02302cd08260118208821f008c087436f80461bf21b1c0230de50d860118474808f008c023413d804604f21a8c0230dd50d36011868e82b3008c0ac434b80462f7208fc023023d0d160118b84824f008c09342ff80460bfa19ec02306dd0cee011834c8673008c25f433780460ffa199c0230665094e0118252866b008c1e2433180460dda196c0230c390cae0118a5c8653008c462432580461f62191c02319290c7e011840a863b008c7dc431980463f2a18bc02317450c4e0118ac28623008c62c430f80462bd2185c02319850c160118cc68607008c3584301804632f217ec0231b250bee0118af085ef008c59442f5804635ba179c0231b090bc60118d9485df008c53742e7804633c2172c0231a490b8e0118d5c85c3008c61142df804632fa16ec0231b150b6e01186b485af008c35942d380462caa168c0231b210b360118d9a8597008c69642c7804629da161c0231b410afe0118af8857b008c59842b9804635d215ac02318550abe0118cc4855b008c64d42ab8046325a153c02318c50a860118ab4853f008c647429d8046291a14dc02318dd0a4e0118b688523008c5cb428d804627c2145c02314510a260118b98850f008c49f42838046250213fc02312b509f60118a7284f7008c6b94271804629e2134c0231a4d09960118cc084c7008c579425b8046286a12cc023192109360118b9a848b008c590423d804632da11dc02317a508de0118cb88467008c529423180462d82117c023146d08b60118d708443008c52f4211804625720f8c023166507560118b2c8397008c58f41b380462a0a0d6c02319e5066e0118cae8313008c567416f804633ea0b2c02319d1057e0118a5a82b7008c512414f80462c9a090c023163103360118a668163008c57e407380462cd2029c0230661013601180af043e014a010c2ad0cf20af40c480b08033008c0264001803200040108031804610a2010c02300020064588843b1c8a13b41e68121067203ac02940198046000400c810504ba098c55880528033008c00c8001043a02540d580531b5a424c6d285d110c900660118001105210fc044813900a5000601180190502014c0008e4721c2003400480111fca3154124825d04c6096485c82f28003008c00c89f913f6014c14081ad09ce03b47808357077200040438ab90b0e053c30483e91fcd006601880190042008c02989fb13f2139c0768f0106ae0edc1d883b9010e326c6ca80f30b0e08fc6bc846f1b4a17d474e40218046006401885891c8e087404a8e1f1d3a36940108dac8033008c018801900e6391c8708c55001a002428d8fc51fca0b5c0c38365046608ac30081f7080e103c03a4083804634c45178afc80e7008c00c8ba31716426401a83b102b2162c0298d31166a36946ce81cb00e5006601180310032020c5d18b8b213200d40ac81cd02c9020e0118e4718aa424c029407380460c440664031804612e4041807302b62f7401881ac82b7008c2d284b9010601cc05d85a310ca057c1d8815a82cb162c120415b8046014c0ad8d9d03ca05920afc0230b4621942d284b9010601cc09a80bb0336136c1988159174608cc0af816f16a20e4a0b7c023010612e403980bb03ca014a0afc023097201cc26d8331060e02ec0b781588107008c041900309b6007c13184e521c1020e0af84b9003e097413182171c8e06cc011808319022bf404d88068367008c64082af15f9020e0118237010504d601184b91e5604d431a86b0826b008c7958dd50f1d007e0118c2f0046007c82240998046014a00fc023003e026409982f9097204d45ef80dd065e0f3c11086a10226183209ac02301e22e2a05ec0231b2d02a601183608133008c5c58023015204d404c84e101e24112054c023017a02a456f40bd8266083c1d880a9026a007c07981b30d1a02f20d9c02309721ac431a80bd8762375443281e3017a045a054c023026604d400f81b30f6241140798bdf222602a434686a105a502a60118a3d089612e46f0859d0d6243ec1e0806b015106ce01181b3026504d601185a303e1045e1cb8fe88217008c14f401f8046000441490451716168c07884e101310006011810b03aa39e425c878f01ba007c09a8023208a045400089f9048a183471987a3022e0bca085c02303aa417425c86b1003e130c08590450c1a2f7c13e916e83ab008c00f868d105241143508fe717be09ea0d9c3b1208905460118c24815305ac408407b80460cea00fc135003e01ec054401f8046007c0ea8adf01322e2a09ac023026604d4350807b0b460ac425c9045171604540d9841d157204e40004135804641140118bf5026a04cc03d83b102a203cc1db83b1056212e40d982e1085e28fc0198265089639241eb4151804612e4039413580462e2c82281330b460ac403d84b902a227ec4fc809904b616e42684115804627ea03dc07b0a9e037419382fc80f7037403d85fb02690266011800101da411203dc0230132293c03d817501330454181859d0131083e0119044841b008c6d64203812a21920fcc02312f507c604a8c6e83ab01ac02888e48333))) (q (q (ReplayFast.packedGroup 6 0x45d404c406f80aa004c02b8e47003d015600980570762015c00990990016219406980550ab214a404c815500dd0156069800b0026015423b847921e101565fe8046809f01bc027832502760da4100829e8017011c009805700f2026420a81590015011e009805700ce00d402380850f320662029cde1013100d600983b100ad004e02b8031006a004c1e68f91035605a40098067018a03240ec4023891e0be410540138356015c0a5801302d6219409480230a52027c04e80530a2601541da8dc900fe46bc14d81b5050901fe0d58023025214a42cb81230c820dc40b6807f04d208143e881ac80a7052c0b58053013105ae009816a82db3cac778416b9bc203fa009c14b00ae004c029800b02b202620b4c221040a057a0acc0d31ff2425a0a5c40f028104ee17383690359015e02b80ae814b029419b4103896603fa02bc31700ae0564081814100ad040e0a580570276040c11a860082b745d407f415983da040a0a5c05703da052c081415581e6176c106414b8be6050620680fe80af019c02b8140828b12e45f341418136096a09dc3a90be6101c17f8098826b0eac0a24131953208ba097c1d506d60bda072c0e5027d04a609485e10ba60b2a094c3eb04d104960ad8245034a072a03cc07905fd01860308232823f37dc13340018002074208ac00104ad044e000816a80ff000403f41118002078a087c001025d0376000817281af00040b6406d800205c2032c00111fd013e110829d0402057a025c34b0d1a12cc87d83028027012c1db80950026127c2498499091a33fc18b404b812a02bc1d580950bfe16dc722806c8027037402580130f960d7417c8e128027012c00980d68097037402580950331012e06e83a900ca004c080804f04da012c08786bf03ca0c5c081808f0b21043e000826d02f20c5a027c101009d03760098095015d035e08a80d58212044c70940659bfa0192009c013076e2f5c036c095031d004e00083b7074a0eac01b83b5089203542288421083a0d741bb820901ae02240bb816d00263e2c036838e81af03541ae83b706ee03c40fc40d5876e0e941da84a105f21f2c04a819281a7060c1c58098819f122424d82d6817f000406a40bb80020f2a05ac8650a7a01a204cc06b0131029631d802c8133000447e4091800205d2040c001120d01e62f9805280df09a4110836905c9019e00080d280cb02540054061999a0dac665405b8002068a02bc1d9019e02c2029c2f103de0da4079404f80020672026c00106f100fe00080d6807b03c409f403980020d2200cc2e700ba0b7a007c001035d000e18c86730aaa3cac18140018002445c001400b833200c2001c00b027e0cbc001818500320224007800b027e0cbc00c800305620b6401c80890142391c0924039827e002c19780388033000c005823f01b9002e00180190266002c00c800302120224007400b8032000c099800b01120ac40018f610221002e00c800a804313b48c440198006008400084c3020212c401e803f00c2219412e820f0202378472c8ea500f216240a5821d042e0064129862f00de237402d82c111ad00fe0298335062e0244898403d80020ac40018eb1003e4384008826e8073000c0c240218002000c723801f07620ee41588f410f620b3c5ef911280330c342d3400f9e020262005c1090007000400c8003001e0f5401e82d9001602ec0d48021009a06a40ff84ed052e061a007c003001e14540c3800b0012438484b80ae801f002c00c80030072003c0e0804e801f12bc01e82d90cf2147c0c38009007e003a027c03d05b2019c33c800f009b147c8bf403f8b1e019201cc3cd0017002c08080008017000401c8019000602ec28d81870016002472c8e1f007a0b6409f84c302d211e42588de10cd2114c0a085868073006400183d502090066001800100322ac404081ee803300040018dfd1556218400c80bb007200fc6fe80b505da374c253403f807204fc000800302d2006405d8327020a146c13c8e590c5e061c0038009017e2a9201cc13f000205a40018dfd1556130c00c80bb035200e4013803f0a2a21ec2bb852b0a5a061c23b8461000e04c201fc0031bfa000455580bb035200e400c821d10ca003600681aa807321846fe803f067a00e4829818709da003a01fc0bb0a3e192c0c38009001d00f61588e090099006608080030032146c8448098803302540c783cd015d003e0ff80b4801b01a42e8820c800700f41b28001056205fc0c0825d02b2130c08f8309060e12c46f0810103e600fc26b810f009e055411581f700060034007814100ad000e00083090202378425882b109860c1c00180190786380c75880a5002207fc09180a6814b004c09d81fd21d6029415940038562130c87081a900223ac409a81290276000c7f6415584ba00f418b407589421a842d5404f87c201d4007814102aa128c05a908b009e161c29885cc82ab438400c8426821f0e7c2c980b4807f00046f084b1056205fc12e87b11bea164c18b403d86ca0004158817f030209740ac84c3023e0c2418383db1f221e6401e8bdf011604ec2588de102020554432837b22260d5401f8eed0776111c22485ab0d421a341fa403f820212c41e684c309ae0ec41fc810f007e07347f681b1048100fe0fb8239007d0dee50c8aaa86cb00041b282b083e712c482383f9072e) (ReplayFast.packedGroup 6 0x5c00a82ef005214341418287000e000c005802101ae067c0f481d30772007c06682331d3a1614306828b051e018c0be40218006002c078822e80330ab400a800b0042034c01980370036035c0cf81e903a6013c00c828f05ba0994286804520de38d48bd40198036013c1478019003614341b480e2806704cc00a802101a6001c001800b006600dc01d803f06d202641dc8034807f0b4c14480851ec100ee03380cb051a041c1448f61010e0ee400f8a3a806f000c01e800a80670b74148803301e20b82019c03300ce032c7c882f6804304cc1d88002802f0ec40694003802a07bc00188b3002e0084058803b006e0a7c0e5803f0082034c18e850f004a054c1b4807d0086030c0e486ed0dc6017a020c037000600fc05881ef0076072c06180670082002a01fc017016207bc01d8003006e072c06180670016008402388650b2a09240fd82150e561ed412f80c5007d011e0108589016207bc01d8003006e072c0618067002a0a7c00b80d304b23a741b4810302b6026201bc037008e00fa027c22d05ea0ae429d8236808f011c02e802100ae162401d80b1002e07bc001800b00ce035c06880c3042e0874027824504fe08440a782bd03ea06442878e9d0e42040c1cf871911f207c46ee807480bb015c01d80b103de0054005805d00ce035c07280c303d2073c122854503a9017602e803780ae00ec058801703de005400188b30016067c0d2817b01ae085c10e812505be0abc03e8141006e099202bc0b1040e008400181ef001601ec1ad8057037a06e40d2846b02ca01e418d8e4080af02c40f7803b000602a40618067040e0054173850d1166002c0e2831d008303f48d4403b8006002c10d820e804b007c711402183de005400188b3001606ac0c6802100ae2f141b4803b0436029c012403b8356063401d80d1008237fc3b983692326029202bc00303de002c058807f031a019c061803b84360d8a012c36300860a840c681ab042e08741898057034a14dc83f402185f6084c14f401780060424003c015000e002a001c0150016009400180078bee17d406940038162002c00a81ef000e009400180170042077c06b803b08f601ba01dc03b01fd00864c281df01ae45c40108e1f0c760cc407480fd0241005e00a800b01a6005c03980e9025d01ce04d8066802f005c06b81db01ae067c03982df048a0c2c11b84ff0452086c1128e01055e066c18087650a461e842a582eb0cce08f46fd830480e7035c0cf8045018e01cc0ea8229044a0b0c83f87270dca0ba41b984cf0499031e02280d7033e13542a2872701ca0bdc37282e7044a0ba41798291099e0bac1714017818203a417b81d517860912001c1ef000e005400580c300ce000c06980fd002e08ec061895701c1005e0058067002a031c069400383de030c0338141004a07bc0618067000e000c079800b03be0bb400a80170419000e005898505f2009428d81df030e009c00a8e231c1a1c0c29481030906000c23d82991eca37ba00bc07d0086005c0e486ed0daa37fc36980c90a4e065a064c2df04620da408d833e818b0f7c20482950131009600980ff002a00940698105000e07bc00580c50132104c033821b016201cc06182f70a8a0912062c025020a002c0f78015018a0bec06480e580ce030c10d82f681930054069800b018f03f409840c5802a009408281ef00160dac18780e700e5017602e800a80e7019c061821b03a9009608281ab000e002c0ef80d7043a03142fc80b103ae0834079802501ca01ca062c00b03be035c00a80e701fd00ee0ef857710f6104c23b8e38800f002c0e3821701ae001c046800b038e005406985151f3d00de1b4900b0391001e00581c70a36061c0038015006e002c0e3809501ae03f401f8865081202642a0865301c100de84680d2802b07bc00a80370161005601d806701860054005821b00e5005600a80370209029e06580d10365013e53e804f05a500de053803b075600dc00a837d00ce0dbc1a680cb1f220c7a053c00b012a03fc6f0837b1c0500ee0058095002a002c432803b006e03d407880ff023e029c28983a50979029e0d58323043a0d342ee8350814b087402b409781fe378481f8e028077002c01d8865002a06ac005833900ae174c5e2807f81fa0aa202bc2bf04260aaa01dc25f1bf9005603f80570076005428c800b06a609ac00f407f80ae00ec00a8013076e14640058e230b4e0ea41a38353012e097c03f4097801604f4163818703be0ccc432407f813237f4010831d06da11b202bc01500260d1c04c8067075221941f880f280ab04ac052403b802a004c1db800b04360ea41a380990076019c03f88648077005428c8013068e0ea4898800b042e097c6fe8096802b004c1db85190016015404c8e0306aa005401d83a907660e8c02b821b2262085c432807f00ce097c04bc03f012e042a03fc3f100fe29f204bc577216a03fa03fc04f07e20b4a02ec25f007d015e04c800b063a007c09e836d1cb24444711846d1e72029c01081530ca6025c0cf805700ba01e60cd82070625017602e81890526034403380c70a1605bc338806f97fa03fa02bc2a700ba0c4202ac3a900260ecc01a404f8196030c131404784be002a01ad17301fd004e04a800b80ae004c1db800b01fe002c023801300ae015401a80d30a1e01bc89883b9009e)) (q (ReplayFast.packedGroup 6 0x103403340178806019a00ac0f700cd004e05b8066802303ac03340098002092a003c0710131001688880018002001425c8007068a063a003c005000202ba002c00500ce000400380090b1207fc04780828013000418b8007800600148c180030056001403380010972168c00f85a507620edc1d39093043e4264003802300120284043827700ea02fc4328255178d00268498451025a01241eb80990012094408981068013126424b89bd137e0d9c22e4005800a00740088012800b001400d8008802700040c2400980020614009851b002a002400140158006005404c80130a36000400280f9005e422485a80bf062e162405a851b0c02409402585ba802b0014055806c8027004400284b900260b6c27180ab081a01b2009c0cf0002069c25c83c3070a00da008c01b000b000c0088001002600c4002809f013a03bc03b8071037e12e42c8835908c5004e0028001013e004404e80150026051200ac0050022000425c829b03861f2c16d80170801004e7f7811c8023001404e90e1000a027400180db003e4264808813709c20132002c001000a1092004c071211100160028001002207e4004914280230be410f800280131624002851b097233fc87081b70d1a1a8400480111fca02b4121909301260052002c16700030254009801f0066008400c828d000603b401080250052006405e80270066001404c84b90f320004123808b010e100443285211c0600dc29e8e7f02ae02fa019c025002600ca014c025002600cc853801e800b00a400280250026101404881be805300840794005804a004c0108029000a0d02014c02500260232012c02506ae000a012c0130042083c1d880f2802700940098865005202fc01c8405013214f41e940258026219401480bf0072008405e853d1fe60262009c0250972086410d8013007a016a014c039004a035c00985890436086410b821d0052008401a803b0832169472d81bb219e16242d28e5b075211ec31b8f2b1c7637740f3827306e900ee25c803b007b132405d815d08aa02e201cc039004b000c010802501ee0542012c0fb0005004e01e8013007a0874432825f007e0c8c25c8515030e0024012403f803200f608480890272000a01dc0dd02a100e606b81eb000500d602a802c806700841a08019031900a626284b9072e228401483f907fa00cc10e82170432086c1ee845106be00d41be8163007200f401d9122807b169479581608073043c2d28f2b04c239fa01ac4c5097200242c888e904c20b5a019c0290032007a014c397097200a400f803304be37f41274033872e00a4009801e8053087410d83d8804300a404c802100ce0fc41014021812a00840198035043a00e401e832b06c2219201cc3df00420e6c01a8145005212e401b83bf0146391201ac03307be00840148099003e00d40ee803901e20c84014803b806e053201cc01f013212e40c184e3006e0b6a01ac01f1bfa0c54069403387be00841cd8033003e077c8538194806712e4012c59105ad00862d2809500520f7c25c80251e56008407880df09be045c01c4021804a00841ef87ab012a126c0148039006a0d5c04b40258066009424e8021007a025401483df10a200dc01a8038806f380c32387ca806b007c10e8ec0804b00cc1ef8035098a23a405983970842009c560802510a100d604a80290072008601084e0806712e418140298052000c07b813e8053025445088651bc20442012c6a101a9008607b8002803b424c001401b81d6000a00cc00301f6077406b401781de000a002c0f10009005612980be8027035c0ee8002801b01ac040400b80d60192003c1e12131000e0098865002a006400580070006429c00640158006002c00a8007214e005a00cc0150016000c00390a701a60ec40058003002a001c85380d301ea089c114821d01ae071c0cf81ab02920064177815f046609f4282857f0a4a0e44390875f0ed6181419d8dfb07da09c470b828a8033002c0038003002a429c06985f1004e006c7d482f9003a122c24f801909e61a446f787cf01fd00660058003000e087400d8fa9044e00641528328803300540058003000e429c06980f501ae071c10e80690032009200ec0f5075e091a00cc003000e002c8538069002a002c0018007214e034c07a80d7038e006c7d482290292010c113812705d600540058003000e429c06980f50002035c0e3801d033e00643ae87671c0e1b9c26a8061047a0ba41518230803b00a413d401980d20a0400c82df05fa135433387250e820b5200dc00b000608740038015214e034c07a80d7038e089c093800109de147c0c0801d004a00a400d802080530bd42a28236804b0b9c2a2819a8043001c001800b002a429c06980f501ae060400e851f038e000439084d500c20c1404c86670f8a02fa00dc01d0ebe0bac00c86fb05c500662a28343047a0fb419640078016001c11180190016001c10e85ef0266143c01240198006005400d40078032002c10b80068033000c00a8019003704d40694019801600dc003800301ae07a400c80891ec2035c0f4801b0576045200dcbdf0112043200cc0891ec20a044c98b890f45001e001801500160ab40998007058e0b4400c801b01e20ad200dc50d0036035c0cf81d307620abc166804506d2068200cc0150266005c001400782660ab400180150032) (ReplayFast.packedGroup 3 0x200342568003001e04044328597005a06ac00480050fae1c240a38119180e0b244304005801e0004080800d10ca12b47bd4003801e0014000809b0006003402c80210202219412a859707e206ac01182b70286184c00d835702320072002c00f0202219400c8005027e0004001800d002a00442cb81ab00160f8c003801e801700040c581a904e900160058013001e005c09f8003002212c4002910c8047000c04d8255069e016406c402180a6003e00780510099007e00f8195034d007e8278198803b079c162400587f20e5c080845f0b06001200dc0c101ad001e00380668033))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24295 : (runProg 6 (evenMask 217) (s24295,get4 s24295 0) p24295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h27 h30 h64 h76 h78 h87 h91 h93 h102 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4073 u12 12) u27 27) u76 76) u91 91)
  have u81 := (R (R (R (R Z4074 u12 12) u27 27) u76 76) u91 91)
  have u33 := (R (R (R (R Z4075 u12 12) u27 27) u76 76) u91 91)
  have u97 := (R (R (R (R Z4076 u12 12) u27 27) u76 76) u91 91)
  have u14 := (R (R (R (R (R Z4909 u12 12) u27 27) u76 76) u78 78) u91 91)
  have u29 := (R (R (R (R (R Z4991 u12 12) u27 27) u76 76) u91 91) u93 93)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s24295 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4786,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1096 22),(R (R Z6650 u64 64) u128 128),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2082,(R Z7340 u16 16),Z2082,Z2082⟩,(R Z2891 u128 128)⟩,⟨⟨(R u1 Z206 1),(R (R Z5039 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1307,(R (R Z6882 u64 64) u128 128),Z1307,Z1307⟩,⟨(R u45 Z2309 45),Z7442,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3104 u128 128)⟩,⟨⟨Z401,(R (R Z5667 u27 27) u91 91),Z401,Z401⟩,⟨(R u29 Z1576 29),(R (R Z7015 u64 64) u128 128),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u49 Z2526 49),Z7614,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3420⟩,⟨⟨Z924,(R Z6280 u16 16),Z924,Z924⟩,⟨Z1880,Z7238,Z1880,Z1880⟩,⟨(R u49 Z2694 49),(R (R Z7765 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1180 87),(R (R Z6730 u64 64) u128 128),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7362 u16 16) u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2963⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z5205,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1340,(R Z6922 u16 16),Z1340,Z1340⟩,⟨(R u109 Z2328 109),(R (R Z7473 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3189⟩,⟨⟨(R Z483 u12 12),Z5754,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1654,(R Z7086 u30 30),Z1654,Z1654⟩,⟨(R u113 Z2558 113),Z7650,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3500⟩,⟨⟨Z990,Z6344,Z990,Z990⟩,⟨(R u102 Z1973 102),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u102 Z2772 102),(R Z7788 u30 30),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3799⟩⟩,⟨⟨⟨Z88,(R (R Z4947 u12 12) u76 76),Z88,Z88⟩,⟨(R u87 Z1197 87),Z6779,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2222 43),(R Z7388 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2988⟩,⟨⟨Z353,Z5349,Z353,Z353⟩,⟨Z1357,Z6947,Z1357,Z1357⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7533 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3248⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5996 u30 30),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R Z1754 u33 33) u38 38),(R Z7178 u16 16),(R (R Z1754 u33 33) u38 38),(R (R Z1754 u33 33) u38 38)⟩,⟨Z2647,Z7675,Z2647,Z2647⟩,Z3585⟩,⟨⟨Z1007,Z6474,Z1007,Z1007⟩,⟨(R u102 Z1993 102),(R Z7302 u16 16),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u87 Z2823 87),(R (R Z7841 u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3859⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z4996 u12 12) u27 27) u76 76) u91 91),Z164,Z164⟩,⟨(R u87 Z1234 87),Z6824,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2241 107),Z7413,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z383,(R (R Z5593 u27 27) u91 91),Z383,Z383⟩,⟨(R Z1461 u91 91),Z6977,(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨(R Z2486 u128 128),Z7578,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3352⟩,⟨⟨Z775,(R (R Z6166 u64 64) u128 128),Z775,Z775⟩,⟨(R u107 Z1828 107),(R Z7206 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2668,(R Z7703 u30 30),Z2668,Z2668⟩,Z3635⟩,⟨⟨Z1029,Z6554,Z1029,Z1029⟩,⟨Z2054,(R Z7321 u16 16),Z2054,Z2054⟩,Z2856,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1102 22),Z6690,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u102 Z2088 102),(R (R Z7344 u16 16) u30 30),(R u102 Z2088 102),(R u102 Z2088 102)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z5045 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1315,Z6905,Z1315,Z1315⟩,⟨(R u109 Z2315 109),Z7449,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z405,(R (R Z5671 u27 27) u91 91),Z405,Z405⟩,⟨(R u87 Z1607 87),Z7032,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2530 49),(R (R Z7626 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3456⟩,⟨⟨(R Z933 u81 81),Z6306,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1885,Z7246,Z1885,Z1885⟩,⟨(R u113 Z2714 113),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1184 87),(R Z6755 u30 30),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2178,(R (R Z7366 u16 16) u30 30),Z2178,Z2178⟩,Z2971⟩,⟨⟨(R Z325 u23 23),(R (R Z5251 u27 27) u91 91),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1345,(R Z6928 u16 16),Z1345,Z1345⟩,⟨(R u45 Z2335 45),(R (R Z7485 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3203⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z5769,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1662,(R Z7138 u30 30),Z1662,Z1662⟩,⟨(R u113 Z2602 113),(R Z7655 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3506⟩,⟨⟨Z994,(R Z6366 u30 30),Z994,Z994⟩,⟨(R u102 Z1981 102),Z7288,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2787,(R Z7792 u30 30),Z2787,Z2787⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z4979 u12 12) u27 27) u76 76) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,Z6786,Z1201,Z1201⟩,⟨(R u107 Z2227 107),(R Z7392 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2992⟩,⟨⟨Z359,Z5375,Z359,Z359⟩,⟨Z1424,Z6959,Z1424,Z1424⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R Z6038 u16 16),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u102 Z1769 102),(R Z7184 u16 16),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2651,(R (R Z7681 u64 64) u128 128),Z2651,Z2651⟩,Z3595⟩,⟨⟨Z1017,(R (R Z6492 u64 64) u128 128),Z1017,Z1017⟩,⟨Z2006,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2006,Z2006⟩,⟨(R u87 Z2832 87),(R (R Z7848 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z3866⟩⟩,⟨⟨⟨Z173,(R (R (R (R Z5000 u12 12) u27 27) u76 76) u91 91),Z173,Z173⟩,⟨Z1244,Z6843,Z1244,Z1244⟩,⟨(R u43 Z2245 43),(R (R Z7422 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3073 u64 64)⟩,⟨⟨Z389,Z5619,Z389,Z389⟩,⟨(R Z1465 u76 76),(R (R Z6991 u64 64) u128 128),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7588 u30 30),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3382⟩,⟨⟨Z813,(R Z6198 u30 30),Z813,Z813⟩,⟨Z1850,(R Z7218 u30 30),Z1850,Z1850⟩,⟨Z2672,Z7728,Z2672,Z2672⟩,Z3654⟩,⟨⟨Z1033,(R (R Z6566 u64 64) u128 128),Z1033,Z1033⟩,⟨Z2058,(R Z7326 u16 16),Z2058,Z2058⟩,(R Z2866 u64 64),(R (R Z4734 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4839 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1111 22),(R (R Z6710 u64 64) u128 128),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2092,(R Z7351 u16 16),Z2092,Z2092⟩,Z2942⟩,⟨⟨(R u65 Z237 65),(R (R Z5051 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1322,Z6913,Z1322,Z1322⟩,⟨(R u109 Z2320 109),(R Z7455 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z437 65),(R (R Z5689 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1625,(R Z7053 u16 16),Z1625,Z1625⟩,⟨(R u113 Z2550 113),Z7633,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3464⟩,⟨⟨(R (R (R Z958 u17 17) u23 23) u27 27),(R Z6314 u30 30),(R (R (R Z958 u17 17) u23 23) u27 27),(R (R (R Z958 u17 17) u23 23) u27 27)⟩,⟨Z1889,Z7253,Z1889,Z1889⟩,⟨(R u113 Z2725 113),(R Z7779 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4930 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1188 87),(R Z6767 u16 16),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2203,(R Z7373 u16 16),Z2203,Z2203⟩,Z2976⟩,⟨⟨(R u87 Z332 87),(R (R Z5257 u27 27) u91 91),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1349,Z6935,Z1349,Z1349⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7497,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z5784,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1673 u128 128),(R Z7142 u30 30),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2612 113),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3547⟩,⟨⟨Z998,(R (R Z6448 u64 64) u128 128),Z998,Z998⟩,⟨(R u102 Z1985 102),(R Z7293 u16 16),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R Z2809 u23 23),Z7813,(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4986 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1215 22),Z6796,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u107 Z2232 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2996⟩,⟨⟨Z366,Z5380,Z366,Z366⟩,⟨(R (R Z1434 u12 12) u27 27),Z6964,(R (R Z1434 u12 12) u27 27),(R (R Z1434 u12 12) u27 27)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7567,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3319⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z6094,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u102 Z1774 102),Z7190,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2659,(R (R Z7686 u64 64) u128 128),Z2659,Z2659⟩,Z3615⟩,⟨⟨Z1021,Z6518,Z1021,Z1021⟩,⟨Z2021,(R Z7310 u16 16),Z2021,Z2021⟩,Z2841,Z3875⟩⟩,⟨⟨⟨Z186,(R (R Z5024 u12 12) u76 76),Z186,Z186⟩,⟨(R Z1253 u86 86),(R Z6850 u30 30),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u107 Z2269 107),Z7426,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3092⟩,⟨⟨Z393,Z5633,Z393,Z393⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),(R Z7002 u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u113 Z2511 113),(R Z7598 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3390⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z6236 u16 16),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1862,Z7227,Z1862,Z1862⟩,⟨Z2676,(R Z7735 u30 30),Z2676,Z2676⟩,Z3684⟩,⟨⟨Z1037,(R Z6580 u30 30),Z1037,Z1037⟩,⟨Z2068,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2068,Z2068⟩,Z2876,(R (R Z4742 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4847 u27 27) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1176 87),Z6719,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2100,(R Z7356 u16 16),Z2100,Z2100⟩,Z2956⟩,⟨⟨(R u14 Z249 14),(R (R Z5055 u12 12) u76 76),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1334,(R Z6918 u16 16),Z1334,Z1334⟩,⟨(R u109 Z2324 109),(R Z7459 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z459,(R (R Z5700 u27 27) u91 91),Z459,Z459⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7059 u16 16) u30 30),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z7641,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3489⟩,⟨⟨(R u87 Z968 87),Z6330,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7259 u30 30),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R Z2755 u38 38),(R Z7783 u30 30),(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4939 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1192 87),(R Z6773 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2212 43),(R Z7383 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2984⟩,⟨⟨(R u87 Z340 87),(R (R Z5340 u27 27) u91 91),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1353,Z6939,Z1353,Z1353⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7522 u30 30),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 Z556 107),Z5962,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1677 u128 128),(R Z7174 u16 16),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨Z2626,Z7669,Z2626,Z2626⟩,Z3560⟩,⟨⟨Z1003,(R Z6458 u30 30),Z1003,Z1003⟩,⟨(R u102 Z1989 102),(R Z7297 u16 16),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2818,Z7834,Z2818,Z2818⟩,Z3830⟩⟩,⟨⟨⟨Z141,(R (R Z4990 u12 12) u76 76),Z141,Z141⟩,⟨Z1221,Z6806,Z1221,Z1221⟩,⟨(R u107 Z2236 107),(R Z7402 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z379 u16 16),Z5404,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1452,Z6971,Z1452,Z1452⟩,⟨(R Z2482 u128 128),Z7573,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3326⟩,⟨⟨Z767,Z6130,Z767,Z767⟩,⟨(R u107 Z1815 107),Z7194,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2664,Z7695,Z2664,Z2664⟩,Z3619⟩,⟨⟨Z1025,(R (R Z6530 u64 64) u128 128),Z1025,Z1025⟩,⟨Z2046,(R Z7317 u16 16),Z2046,Z2046⟩,Z2847,Z3879⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z5028 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R (R Z1302 u81 81) u91 91) u93 93),(R Z6854 u30 30),(R (R (R Z1302 u81 81) u91 91) u93 93),(R (R (R Z1302 u81 81) u91 91) u93 93)⟩,⟨(R u107 Z2274 107),Z7434,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3100 u128 128)⟩,⟨⟨Z397,Z5645,Z397,Z397⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R Z7006 u30 30),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨Z2522,(R Z7602 u30 30),Z2522,Z2522⟩,Z3412⟩,⟨⟨(R u22 Z894 22),(R Z6252 u16 16),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1875,Z7231,Z1875,Z1875⟩,⟨Z2680,(R (R (R Z7740 u30 30) u64 64) u128 128),Z2680,Z2680⟩,Z3708⟩,⟨⟨Z1041,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1041,Z1041⟩,⟨(R u102 Z2077 102),(R Z7336 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z2885,(R (R Z4747 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4789,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1098 22),Z6674,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2084,(R Z7341 u16 16),Z2084,Z2084⟩,(R Z2892 u128 128)⟩,⟨⟨(R u1 Z213 1),(R (R Z5040 u12 12) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1309,(R Z6892 u30 30),Z1309,Z1309⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z7443 u64 64) u128 128),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3105⟩,⟨⟨Z402,(R (R Z5668 u27 27) u91 91),Z402,Z402⟩,⟨Z1582,(R (R Z7021 u64 64) u128 128),Z1582,Z1582⟩,⟨(R u49 Z2527 49),(R (R Z7617 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3451⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R Z6288 u16 16),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z1882,(R Z7239 u30 30),Z1882,Z1882⟩,⟨(R u113 Z2708 113),(R (R Z7768 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1181 87),(R Z6732 u16 16),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2155,(R (R Z7363 u16 16) u30 30),Z2155,Z2155⟩,Z2965⟩,⟨⟨Z300,(R (R Z5235 u27 27) u91 91),Z300,Z300⟩,⟨Z1341,(R (R Z6923 u16 16) u30 30),Z1341,Z1341⟩,⟨(R u45 Z2330 45),(R (R Z7478 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3191⟩,⟨⟨Z495,Z5756,Z495,Z495⟩,⟨Z1656,(R Z7098 u30 30),Z1656,Z1656⟩,⟨(R u49 Z2576 49),(R (R Z7651 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3501⟩,⟨⟨Z991,(R (R Z6346 u64 64) u128 128),Z991,Z991⟩,⟨(R u102 Z1975 102),Z7268,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2774 102),(R Z7789 u30 30),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4948 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1198 87),Z6781,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u43 Z2223 43),(R Z7389 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2989⟩,⟨⟨Z354,(R (R Z5353 u27 27) u91 91),Z354,Z354⟩,⟨Z1358,(R Z6950 u30 30),Z1358,Z1358⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7534 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z6010,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R Z1755 u33 33),(R (R Z7179 u16 16) u30 30),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨Z2648,(R (R Z7677 u64 64) u128 128),Z2648,Z2648⟩,Z3589⟩,⟨⟨Z1008,Z6476,Z1008,Z1008⟩,⟨(R u102 Z1994 102),(R Z7303 u16 16),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u87 Z2828 87),Z7843,(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3860⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R (R Z4997 u12 12) u27 27) u76 76) u91 91),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u87 Z1235 87),(R (R Z6828 u64 64) u128 128),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2242,(R Z7414 u30 30),Z2242,Z2242⟩,(R Z3047 u91 91)⟩,⟨⟨Z385,(R (R Z5597 u27 27) u91 91),Z385,Z385⟩,⟨(R (R Z1462 u76 76) u91 91),Z6980,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u49 Z2490 49),Z7584,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3353⟩,⟨⟨Z776,Z6174,Z776,Z776⟩,⟨(R Z1833 u97 97),Z7215,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨Z2669,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2669,Z2669⟩,Z3637⟩,⟨⟨Z1030,Z6556,Z1030,Z1030⟩,⟨Z2055,(R Z7322 u16 16),Z2055,Z2055⟩,Z2859,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4796,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1105 22),Z6694,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u102 Z2089 102),(R Z7347 u16 16),(R u102 Z2089 102),(R u102 Z2089 102)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z5046 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,Z6906,Z1316,Z1316⟩,⟨(R u109 Z2316 109),Z7451,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z406,(R (R Z5677 u27 27) u91 91),Z406,Z406⟩,⟨Z1608,(R (R Z7033 u64 64) u128 128),Z1608,Z1608⟩,⟨(R u49 Z2531 49),Z7628,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3458⟩,⟨⟨(R (R Z934 u81 81) u86 86),Z6308,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1886,(R (R Z7247 u64 64) u128 128),Z1886,Z1886⟩,⟨(R u113 Z2718 113),(R Z7776 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4924 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1185 87),(R Z6764 u16 16),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2195,(R (R Z7367 u16 16) u30 30),Z2195,Z2195⟩,Z2972⟩,⟨⟨Z328,(R (R Z5252 u27 27) u91 91),Z328,Z328⟩,⟨Z1346,(R Z6930 u16 16),Z1346,Z1346⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7488 u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3204⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z5770,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1663,(R Z7139 u30 30),Z1663,Z1663⟩,⟨(R u113 Z2603 113),(R Z7656 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3528⟩,⟨⟨Z995,Z6386,Z995,Z995⟩,⟨(R u102 Z1982 102),(R (R Z7289 u64 64) u128 128),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2789,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2789,Z2789⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4982 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1212 22),Z6788,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u107 Z2228 107),(R Z7393 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2993⟩,⟨⟨Z360,Z5377,Z360,Z360⟩,⟨Z1426,Z6960,Z1426,Z1426⟩,⟨Z2435,(R (R Z7551 u64 64) u128 128),Z2435,Z2435⟩,Z3263⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),(R Z6040 u16 16),(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R u102 Z1770 102),(R Z7186 u16 16),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2652,Z7682,Z2652,Z2652⟩,Z3596⟩,⟨⟨Z1018,Z6494,Z1018,Z1018⟩,⟨Z2008,(R Z7307 u16 16),Z2008,Z2008⟩,⟨(R u87 Z2833 87),(R (R Z7850 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3868⟩⟩,⟨⟨⟨Z174,(R (R (R (R Z5001 u12 12) u27 27) u76 76) u91 91),Z174,Z174⟩,⟨Z1245,(R (R Z6847 u64 64) u128 128),Z1245,Z1245⟩,⟨(R u43 Z2247 43),Z7423,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3075 u64 64)⟩,⟨⟨Z390,Z5620,Z390,Z390⟩,⟨(R u29 Z1477 29),Z6997,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),Z7593,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3384⟩,⟨⟨Z823,Z6218,Z823,Z823⟩,⟨Z1853,Z7223,Z1853,Z1853⟩,⟨Z2673,(R (R Z7729 u64 64) u128 128),Z2673,Z2673⟩,Z3665⟩,⟨⟨Z1034,(R Z6570 u30 30),Z1034,Z1034⟩,⟨Z2059,(R Z7327 u16 16),Z2059,Z2059⟩,Z2867,(R (R Z4735 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4843 u27 27) u91 91),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u22 Z1114 22),(R Z6715 u16 16),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2093,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2093,Z2093⟩,Z2946⟩,⟨⟨(R u65 Z239 65),(R (R Z5052 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1323,Z6915,Z1323,Z1323⟩,⟨(R u109 Z2321 109),(R Z7456 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u65 Z440 65),(R (R Z5692 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1630,(R Z7055 u16 16),Z1630,Z1630⟩,⟨(R u113 Z2551 113),Z7635,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3465⟩,⟨⟨(R (R Z959 u17 17) u23 23),Z6320,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1890,Z7255,Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R Z7780 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4933 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1189 87),(R Z6768 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2204,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2204,Z2204⟩,Z2978⟩,⟨⟨Z333,Z5281,Z333,Z333⟩,⟨Z1350,Z6936,Z1350,Z1350⟩,⟨(R u109 Z2358 109),Z7507,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u43 Z525 43),Z5854,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1674 u128 128),(R Z7143 u30 30),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2614 113),Z7663,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3550⟩,⟨⟨Z999,Z6452,Z999,Z999⟩,⟨(R u102 Z1986 102),(R Z7294 u16 16),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R Z2810 u23 23),(R (R Z7814 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4987 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1216 22),(R Z6797 u30 30),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u107 Z2233 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2997⟩,⟨⟨Z369,Z5387,Z369,Z369⟩,⟨(R Z1435 u27 27),Z6966,(R Z1435 u27 27),(R Z1435 u27 27)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7568,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3321⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z6098 u64 64) u128 128),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u102 Z1775 102),Z7191,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2661,(R (R Z7687 u64 64) u128 128),Z2661,Z2661⟩,Z3616⟩,⟨⟨Z1022,Z6520,Z1022,Z1022⟩,⟨Z2032,(R (R Z7311 u16 16) u30 30),Z2032,Z2032⟩,Z2843,Z3876⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5025 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1254,(R Z6851 u30 30),Z1254,Z1254⟩,⟨(R u107 Z2270 107),Z7429,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3093⟩,⟨⟨Z394,Z5638,Z394,Z394⟩,⟨Z1558,(R Z7003 u30 30),Z1558,Z1558⟩,⟨(R u113 Z2512 113),(R Z7599 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3392⟩,⟨⟨(R Z827 u78 78),(R Z6244 u16 16),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1866,Z7228,Z1866,Z1866⟩,⟨Z2677,(R Z7736 u30 30),Z2677,Z2677⟩,Z3691⟩,⟨⟨Z1038,(R Z6582 u30 30),Z1038,Z1038⟩,⟨Z2069,(R Z7332 u16 16),Z2069,Z2069⟩,Z2878,(R (R Z4744 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4848 u27 27) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1177 87),(R Z6722 u30 30),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7357 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2958⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R (R Z5056 u12 12) u76 76),(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨Z1335,(R Z6919 u16 16),Z1335,Z1335⟩,⟨(R u109 Z2325 109),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u14 Z466 14),(R (R Z5701 u27 27) u91 91),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z7064 u16 16),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3495⟩,⟨⟨(R u87 Z969 87),Z6334,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z7260 u30 30),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2762,(R Z7784 u30 30),Z2762,Z2762⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z4940 u12 12) u27 27) u76 76) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1193 87),(R Z6774 u16 16),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2213 43),(R Z7384 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2985⟩,⟨⟨(R u87 Z343 87),Z5343,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1354,Z6944,Z1354,Z1354⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7526,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z5970,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1731,(R Z7175 u16 16),Z1731,Z1731⟩,⟨Z2628,(R (R Z7672 u64 64) u128 128),Z2628,Z2628⟩,Z3561⟩,⟨⟨Z1004,Z6462,Z1004,Z1004⟩,⟨(R u102 Z1990 102),(R (R Z7298 u16 16) u30 30),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u87 Z2820 87),(R (R Z7836 u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3847⟩⟩,⟨⟨⟨Z160,(R (R (R (R Z4992 u12 12) u27 27) u76 76) u91 91),Z160,Z160⟩,⟨(R Z1226 u23 23),(R Z6809 u30 30),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2238 107),Z7406,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3031 107)⟩,⟨⟨Z380,Z5412,Z380,Z380⟩,⟨Z1454,Z6972,Z1454,Z1454⟩,⟨Z2483,Z7574,Z2483,Z2483⟩,Z3327⟩,⟨⟨Z772,(R Z6134 u30 30),Z772,Z772⟩,⟨(R u107 Z1818 107),Z7198,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2665,(R (R Z7696 u64 64) u128 128),Z2665,Z2665⟩,Z3620⟩,⟨⟨Z1026,(R (R Z6532 u64 64) u128 128),Z1026,Z1026⟩,⟨Z2047,(R Z7318 u16 16),Z2047,Z2047⟩,Z2850,Z3880⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R Z5036 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R (R Z1304 u81 81) u91 91),(R (R (R Z6855 u30 30) u64 64) u128 128),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨(R u107 Z2276 107),(R Z7435 u30 30),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3101 u128 128)⟩,⟨⟨Z398,Z5647,Z398,Z398⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R Z7007 u30 30),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u49 Z2523 49),(R Z7603 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3413⟩,⟨⟨(R u22 Z896 22),(R (R Z6258 u16 16) u30 30),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1876,Z7234,Z1876,Z1876⟩,⟨Z2681,Z7744,Z2681,Z2681⟩,Z3710⟩,⟨⟨Z1042,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1042,Z1042⟩,⟨(R u102 Z2078 102),(R Z7337 u16 16),(R u102 Z2078 102),(R u102 Z2078 102)⟩,(R Z2887 u128 128),(R (R Z4748 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4793,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u22 Z1099 22),(R (R Z6686 u64 64) u128 128),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u102 Z2086 102),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2893⟩,⟨⟨(R u65 Z221 65),(R (R Z5042 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1310,(R Z6901 u16 16),Z1310,Z1310⟩,⟨(R u109 Z2313 109),(R Z7444 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z403,(R (R Z5669 u27 27) u91 91),Z403,Z403⟩,⟨(R u29 Z1588 29),(R (R Z7026 u64 64) u128 128),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2528 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3452⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R (R (R Z6290 u16 16) u64 64) u128 128),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1883,Z7240,Z1883,Z1883⟩,⟨(R u113 Z2712 113),(R Z7769 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4865,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1182 87),(R Z6739 u30 30),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2175,(R (R Z7364 u16 16) u30 30),Z2175,Z2175⟩,Z2968⟩,⟨⟨Z309,(R (R Z5248 u27 27) u91 91),Z309,Z309⟩,⟨Z1342,(R Z6925 u16 16),Z1342,Z1342⟩,⟨(R u45 Z2332 45),(R (R Z7482 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3193⟩,⟨⟨Z505,Z5757,Z505,Z505⟩,⟨Z1657,(R Z7109 u30 30),Z1657,Z1657⟩,⟨(R u49 Z2579 49),(R Z7653 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3503⟩,⟨⟨Z992,(R (R Z6348 u64 64) u128 128),Z992,Z992⟩,⟨(R u102 Z1976 102),(R (R Z7271 u64 64) u128 128),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u102 Z2777 102),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4949 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1199 87),Z6783,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2224 43),(R Z7390 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2990⟩,⟨⟨Z356,(R (R Z5360 u27 27) u91 91),Z356,Z356⟩,⟨Z1359,Z6954,Z1359,Z1359⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7536 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z6014,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1756 u33 33) u38 38),(R Z7182 u16 16),(R (R Z1756 u33 33) u38 38),(R (R Z1756 u33 33) u38 38)⟩,⟨Z2649,Z7678,Z2649,Z2649⟩,Z3591⟩,⟨⟨Z1009,Z6486,Z1009,Z1009⟩,⟨(R u102 Z1995 102),(R Z7304 u16 16),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u87 Z2829 87),(R (R Z7845 u64 64) u128 128),(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z3861⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R (R Z4998 u12 12) u27 27) u76 76) u91 91),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u87 Z1236 87),(R Z6830 u30 30),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2243 43),Z7415,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3052⟩,⟨⟨Z387,Z5612,Z387,Z387⟩,⟨(R (R Z1463 u76 76) u91 91),(R (R Z6981 u64 64) u128 128),(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u49 Z2491 49),Z7586,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3357⟩,⟨⟨Z811,Z6186,Z811,Z811⟩,⟨Z1837,Z7216,Z1837,Z1837⟩,⟨Z2670,Z7708,Z2670,Z2670⟩,Z3639⟩,⟨⟨Z1031,Z6562,Z1031,Z1031⟩,⟨Z2056,(R (R Z7323 u16 16) u30 30),Z2056,Z2056⟩,(R Z2864 u64 64),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4797,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1107 22),(R (R Z6700 u64 64) u128 128),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u102 Z2090 102),(R Z7348 u16 16),(R u102 Z2090 102),(R u102 Z2090 102)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z5048 u12 12) u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1317,Z6907,Z1317,Z1317⟩,⟨(R u109 Z2317 109),(R (R Z7452 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u1 Z414 1),(R (R Z5679 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1618 87),(R (R Z7036 u64 64) u128 128),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2532 49),(R (R Z7629 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3460⟩,⟨⟨Z936,Z6310,Z936,Z936⟩,⟨Z1887,(R Z7248 u30 30),Z1887,Z1887⟩,⟨(R u113 Z2719 113),(R Z7777 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4925 u12 12) u27 27) u76 76) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1186 87),(R Z6765 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2201,(R (R Z7368 u16 16) u30 30),Z2201,Z2201⟩,Z2973⟩,⟨⟨(R u87 Z329 87),(R (R Z5253 u27 27) u91 91),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1347,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1347,Z1347⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7489,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z509 u76 76),Z5772,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1665,(R Z7140 u30 30),Z1665,Z1665⟩,⟨(R u113 Z2604 113),(R Z7657 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3531⟩,⟨⟨Z996,(R (R Z6398 u64 64) u128 128),Z996,Z996⟩,⟨(R u102 Z1983 102),(R (R Z7291 u64 64) u128 128),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2792,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2792,Z2792⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4984 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1213 22),(R (R Z6792 u64 64) u128 128),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u107 Z2229 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2994⟩,⟨⟨Z363,Z5378,Z363,Z363⟩,⟨Z1428,Z6961,Z1428,Z1428⟩,⟨(R Z2456 u64 64),(R (R Z7560 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3317⟩,⟨⟨Z724,Z6062,Z724,Z724⟩,⟨Z1771,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1771,Z1771⟩,⟨Z2653,Z7683,Z2653,Z2653⟩,Z3613⟩,⟨⟨Z1019,Z6496,Z1019,Z1019⟩,⟨Z2017,(R Z7308 u16 16),Z2017,Z2017⟩,⟨Z2834,(R (R Z7851 u64 64) u128 128),Z2834,Z2834⟩,Z3873⟩⟩,⟨⟨⟨Z177,(R (R Z5022 u12 12) u76 76),Z177,Z177⟩,⟨Z1246,(R Z6848 u30 30),Z1246,Z1246⟩,⟨(R u43 Z2248 43),Z7424,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3077 u64 64)⟩,⟨⟨Z391,Z5621,Z391,Z391⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z6999,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u113 Z2507 113),Z7595,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3385⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z6230 u64 64) u128 128),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1856,Z7225,Z1856,Z1856⟩,⟨Z2674,(R (R Z7732 u64 64) u128 128),Z2674,Z2674⟩,Z3680⟩,⟨⟨Z1035,(R Z6574 u30 30),Z1035,Z1035⟩,⟨Z2066,(R Z7328 u16 16),Z2066,Z2066⟩,Z2869,(R (R Z4738 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4844 u27 27) u91 91),Z35,Z35⟩,⟨(R (R u22 Z1117 22) u30 30),Z6717,(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z2094,(R (R Z7353 u16 16) u30 30),Z2094,Z2094⟩,Z2947⟩,⟨⟨Z244,(R (R Z5053 u12 12) u76 76),Z244,Z244⟩,⟨Z1327,(R (R Z6916 u64 64) u128 128),Z1327,Z1327⟩,⟨(R u109 Z2322 109),(R Z7457 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3153 u93 93)⟩,⟨⟨(R u65 Z446 65),(R (R Z5693 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7056 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),Z7636,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3467⟩,⟨⟨(R (R Z960 u17 17) u27 27),Z6322,(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,⟨(R (R Z1913 u33 33) u38 38),(R (R Z7256 u64 64) u128 128),(R (R Z1913 u33 33) u38 38),(R (R Z1913 u33 33) u38 38)⟩,⟨Z2734,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2734,Z2734⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4934 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1190 87),(R Z6769 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2205,(R Z7379 u16 16),Z2205,Z2205⟩,Z2979⟩,⟨⟨(R u87 Z334 87),Z5282,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1351,(R Z6937 u30 30),Z1351,Z1351⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7511 u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3209⟩,⟨⟨(R u43 Z530 43),Z5855,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1675 u128 128),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2616 113),Z7665,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3553⟩,⟨⟨Z1001,Z6454,Z1001,Z1001⟩,⟨(R u102 Z1987 102),(R Z7295 u16 16),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2815,(R (R Z7829 u64 64) u128 128),Z2815,Z2815⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4988 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1217 22),Z6801,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u107 Z2234 107),Z7399,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2998⟩,⟨⟨Z372,Z5399,Z372,Z372⟩,⟨(R (R Z1437 u12 12) u27 27),Z6969,(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7569 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3322⟩,⟨⟨Z755,(R (R Z6100 u64 64) u128 128),Z755,Z755⟩,⟨(R Z1781 u97 97),Z7192,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨Z2662,(R Z7688 u30 30),Z2662,Z2662⟩,Z3617⟩,⟨⟨Z1023,Z6526,Z1023,Z1023⟩,⟨Z2043,(R Z7315 u16 16),Z2043,Z2043⟩,Z2844,Z3877⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5026 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1278 u17 17) u27 27),(R Z6852 u30 30),(R (R Z1278 u17 17) u27 27),(R (R Z1278 u17 17) u27 27)⟩,⟨(R u107 Z2271 107),Z7432,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3098⟩,⟨⟨Z395,Z5640,Z395,Z395⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R Z7004 u30 30),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2515 113),(R Z7600 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3393⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R Z6248 u16 16),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1869,(R Z7229 u30 30),Z1869,Z1869⟩,⟨Z2678,(R Z7738 u30 30),Z2678,Z2678⟩,Z3694⟩,⟨⟨Z1039,(R Z6586 u30 30),Z1039,Z1039⟩,⟨(R Z2072 u38 38),(R Z7333 u16 16),(R Z2072 u38 38),(R Z2072 u38 38)⟩,Z2879,(R (R Z4745 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1178 87),Z6724,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7360 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2959⟩,⟨⟨(R u102 Z277 102),Z5199,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1337,(R Z6920 u16 16),Z1337,Z1337⟩,⟨(R u109 Z2326 109),Z7464,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u14 Z477 14),(R (R Z5706 u27 27) u91 91),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1652,(R Z7066 u16 16),Z1652,Z1652⟩,⟨(R u113 Z2556 113),Z7644,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3496⟩,⟨⟨(R (R Z986 u81 81) u91 91),Z6338,(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨(R u109 Z1931 109),(R Z7261 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u102 Z2768 102),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4943 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1195 87),(R Z6775 u16 16),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u43 Z2214 43),(R Z7386 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2986⟩,⟨⟨(R u87 Z346 87),Z5346,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1355,(R (R Z6945 u64 64) u128 128),Z1355,Z1355⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7531 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 Z657 109),Z5990,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1752 u33 33) u38 38),(R Z7176 u16 16),(R (R Z1752 u33 33) u38 38),(R (R Z1752 u33 33) u38 38)⟩,⟨Z2645,Z7673,Z2645,Z2645⟩,Z3570⟩,⟨⟨Z1005,Z6466,Z1005,Z1005⟩,⟨(R u102 Z1991 102),(R Z7300 u16 16),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2821,Z7837,Z2821,Z2821⟩,Z3849⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R (R Z4993 u12 12) u27 27) u76 76) u91 91),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u87 Z1232 87),Z6814,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2239 107),(R (R Z7410 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z381,Z5416,Z381,Z381⟩,⟨Z1457,(R Z6973 u30 30),Z1457,Z1457⟩,⟨(R Z2484 u128 128),Z7576,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3328⟩,⟨⟨Z773,(R Z6136 u30 30),Z773,Z773⟩,⟨(R u107 Z1819 107),Z7200,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2666,(R Z7698 u30 30),Z2666,Z2666⟩,Z3632⟩,⟨⟨Z1027,(R Z6534 u30 30),Z1027,Z1027⟩,⟨Z2048,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2048,Z2048⟩,Z2852,Z3881⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5037 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z6873 u64 64) u128 128),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u45 Z2299 45),Z7436,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3102⟩,⟨⟨Z399,(R (R Z5663 u27 27) u91 91),Z399,Z399⟩,⟨Z1572,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1572,Z1572⟩,⟨(R u49 Z2524 49),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3417⟩,⟨⟨(R Z907 u17 17),(R (R Z6260 u16 16) u30 30),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1877,Z7236,Z1877,Z1877⟩,⟨(R u49 Z2682 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3713⟩,⟨⟨(R u87 Z1084 87),(R (R Z6626 u64 64) u128 128),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u102 Z2079 102),(R Z7338 u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,(R Z2888 u128 128),(R (R Z4749 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1101 22),(R (R Z6688 u64 64) u128 128),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u102 Z2087 102),(R Z7343 u16 16),(R u102 Z2087 102),(R u102 Z2087 102)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z225 65),(R (R Z5043 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1311,Z6904,Z1311,Z1311⟩,⟨(R u109 Z2314 109),Z7448,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z404,(R (R Z5670 u27 27) u91 91),Z404,Z404⟩,⟨(R u87 Z1606 87),(R (R Z7030 u64 64) u128 128),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2529 49),Z7623,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3454⟩,⟨⟨(R (R Z932 u81 81) u86 86),Z6294,(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1884,Z7244,Z1884,Z1884⟩,⟨(R u113 Z2713 113),(R Z7771 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4867,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1183 87),(R Z6748 u16 16),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2176,(R (R Z7365 u16 16) u30 30),Z2176,Z2176⟩,Z2970⟩,⟨⟨(R Z323 u23 23),(R (R Z5249 u27 27) u91 91),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1344,(R Z6927 u16 16),Z1344,Z1344⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7484,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3202⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5759,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1659,(R Z7128 u30 30),Z1659,Z1659⟩,⟨(R u49 Z2588 49),(R Z7654 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3505⟩,⟨⟨Z993,Z6362,Z993,Z993⟩,⟨(R u102 Z1979 102),(R (R Z7286 u64 64) u128 128),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R Z2782 u86 86),(R Z7791 u30 30),(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4950 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1200 87),(R Z6784 u30 30),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2226 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2991⟩,⟨⟨Z357,(R (R Z5362 u27 27) u91 91),Z357,Z357⟩,⟨Z1413,(R (R Z6958 u64 64) u128 128),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7537 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z6034,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R u102 Z1768 102),(R Z7183 u16 16),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2650,Z7679,Z2650,Z2650⟩,Z3594⟩,⟨⟨Z1016,(R (R Z6490 u64 64) u128 128),Z1016,Z1016⟩,⟨Z1996,(R Z7305 u16 16),Z1996,Z1996⟩,⟨(R u87 Z2831 87),(R (R Z7847 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3863⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R (R (R Z4999 u12 12) u27 27) u76 76) u91 91),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u87 Z1237 87),(R Z6839 u30 30),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2244 43),Z7421,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3067⟩,⟨⟨Z388,Z5618,Z388,Z388⟩,⟨(R (R Z1464 u76 76) u91 91),Z6988,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u49 Z2496 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3359⟩,⟨⟨Z812,Z6194,Z812,Z812⟩,⟨Z1849,Z7217,Z1849,Z1849⟩,⟨Z2671,(R (R Z7726 u64 64) u128 128),Z2671,Z2671⟩,Z3641⟩,⟨⟨Z1032,Z6564,Z1032,Z1032⟩,⟨Z2057,(R Z7325 u16 16),Z2057,Z2057⟩,(R Z2865 u64 64),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4826 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1108 22),(R (R Z6708 u64 64) u128 128),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u102 Z2091 102),(R Z7349 u16 16),(R u102 Z2091 102),(R u102 Z2091 102)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z5049 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,(R Z6908 u30 30),Z1321,Z1321⟩,⟨(R u109 Z2319 109),(R Z7454 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u65 Z434 65),(R (R Z5687 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z7037 u16 16),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 Z2549 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3462⟩,⟨⟨(R (R (R Z957 u17 17) u23 23) u27 27),Z6312,(R (R (R Z957 u17 17) u23 23) u27 27),(R (R (R Z957 u17 17) u23 23) u27 27)⟩,⟨Z1888,Z7249,Z1888,Z1888⟩,⟨(R u113 Z2720 113),(R Z7778 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4928 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1187 87),(R Z6766 u16 16),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2202,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2202,Z2202⟩,Z2975⟩,⟨⟨Z331,(R (R Z5255 u27 27) u91 91),Z331,Z331⟩,⟨Z1348,Z6933,Z1348,Z1348⟩,⟨(R u109 Z2356 109),(R Z7492 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z510 u78 78),Z5779,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1668,(R Z7141 u30 30),Z1668,Z1668⟩,⟨(R u113 Z2605 113),(R Z7658 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3545⟩,⟨⟨Z997,(R (R Z6446 u64 64) u128 128),Z997,Z997⟩,⟨(R u102 Z1984 102),(R (R Z7292 u64 64) u128 128),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2795,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2795,Z2795⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4985 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1214 22),Z6794,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u107 Z2230 107),(R Z7395 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2995⟩,⟨⟨Z365,Z5379,Z365,Z365⟩,⟨Z1431,(R Z6962 u30 30),Z1431,Z1431⟩,⟨(R Z2457 u16 16),(R (R Z7563 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3318⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z6066 u30 30),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1772,Z7189,Z1772,Z1772⟩,⟨Z2654,(R (R Z7684 u64 64) u128 128),Z2654,Z2654⟩,Z3614⟩,⟨⟨Z1020,(R Z6498 u30 30),Z1020,Z1020⟩,⟨Z2018,(R Z7309 u16 16),Z2018,Z2018⟩,⟨Z2840,(R (R Z7852 u64 64) u128 128),Z2840,Z2840⟩,Z3874⟩⟩,⟨⟨⟨Z179,(R (R Z5023 u12 12) u76 76),Z179,Z179⟩,⟨Z1247,(R Z6849 u30 30),Z1247,Z1247⟩,⟨(R u43 Z2250 43),(R Z7425 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3087⟩,⟨⟨Z392,Z5622,Z392,Z392⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R Z7000 u64 64) u128 128),(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u113 Z2508 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3388⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z6234 u16 16),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1858,(R (R Z7226 u64 64) u128 128),Z1858,Z1858⟩,⟨Z2675,(R Z7734 u30 30),Z2675,Z2675⟩,Z3683⟩,⟨⟨Z1036,(R Z6578 u30 30),Z1036,Z1036⟩,⟨Z2067,(R Z7330 u16 16),Z2067,Z2067⟩,Z2873,(R (R (R (R Z4739 u12 12) u27 27) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4846 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1175 87),Z6718,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2095,(R Z7354 u16 16),Z2095,Z2095⟩,Z2952⟩,⟨⟨Z247,(R (R Z5054 u12 12) u76 76),Z247,Z247⟩,⟨(R Z1333 u30 30),(R Z6917 u16 16),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u109 Z2323 109),(R Z7458 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3158⟩,⟨⟨(R u65 Z449 65),(R (R Z5697 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7058 u16 16),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2553 113),Z7639,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3488⟩,⟨⟨(R (R (R Z962 u17 17) u23 23) u27 27),Z6326,(R (R (R Z962 u17 17) u23 23) u27 27),(R (R (R Z962 u17 17) u23 23) u27 27)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7258 u30 30),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u22 Z2749 22),(R Z7782 u30 30),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4935 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1191 87),(R (R Z6770 u16 16) u30 30),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2206,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2206,Z2206⟩,Z2983⟩,⟨⟨(R u87 Z336 87),Z5307,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1352,Z6938,Z1352,Z1352⟩,⟨(R u109 Z2361 109),(R Z7513 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u107 Z551 107),Z5866,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1676 u128 128),(R Z7173 u16 16),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2617 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3555⟩,⟨⟨Z1002,Z6456,Z1002,Z1002⟩,⟨(R u102 Z1988 102),(R Z7296 u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u87 Z2817 87),Z7833,(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3829⟩⟩,⟨⟨⟨Z139,(R (R Z4989 u12 12) u76 76),Z139,Z139⟩,⟨Z1219,(R (R Z6805 u64 64) u128 128),Z1219,Z1219⟩,⟨(R u107 Z2235 107),Z7401,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z377 u16 16),Z5400,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1450,(R (R Z6970 u64 64) u128 128),Z1450,Z1450⟩,⟨Z2479,Z7571,Z2479,Z2479⟩,Z3325⟩,⟨⟨Z761,Z6110,Z761,Z761⟩,⟨(R u43 Z1789 43),(R Z7193 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2663,Z7693,Z2663,Z2663⟩,Z3618⟩,⟨⟨Z1024,Z6528,Z1024,Z1024⟩,⟨Z2044,(R Z7316 u16 16),Z2044,Z2044⟩,Z2846,Z3878⟩⟩,⟨⟨⟨Z190,(R (R Z5027 u12 12) u76 76),Z190,Z190⟩,⟨(R (R (R Z1301 u81 81) u91 91) u93 93),(R Z6853 u30 30),(R (R (R Z1301 u81 81) u91 91) u93 93),(R (R (R Z1301 u81 81) u91 91) u93 93)⟩,⟨(R u107 Z2273 107),(R (R Z7433 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3099 u128 128)⟩,⟨⟨Z396,Z5644,Z396,Z396⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z7005 u30 30),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7601 u30 30),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3397⟩,⟨⟨Z883,(R Z6250 u16 16),Z883,Z883⟩,⟨Z1873,Z7230,Z1873,Z1873⟩,⟨Z2679,(R Z7739 u30 30),Z2679,Z2679⟩,Z3696⟩,⟨⟨Z1040,(R Z6594 u30 30),Z1040,Z1040⟩,⟨(R u102 Z2076 102),(R (R Z7334 u16 16) u30 30),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2882,(R (R Z4746 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1179 87),Z6726,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2962⟩,⟨⟨(R u102 Z286 102),Z5204,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1338,(R Z6921 u16 16),Z1338,Z1338⟩,⟨(R u109 Z2327 109),(R (R Z7467 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u14 Z478 14),(R (R Z5707 u27 27) u91 91),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1653,(R Z7073 u30 30),Z1653,Z1653⟩,⟨(R u113 Z2557 113),Z7648,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3498⟩,⟨⟨Z989,Z6342,Z989,Z989⟩,⟨(R u102 Z1972 102),(R Z7263 u30 30),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2771,(R Z7787 u30 30),Z2771,Z2771⟩,Z3795⟩⟩,⟨⟨⟨Z87,(R (R Z4946 u12 12) u76 76),Z87,Z87⟩,⟨(R u87 Z1196 87),(R Z6777 u16 16),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u43 Z2221 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2987⟩,⟨⟨Z348,Z5348,Z348,Z348⟩,⟨Z1356,Z6946,Z1356,Z1356⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7532 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3237⟩,⟨⟨(R u109 Z659 109),(R Z5994 u30 30),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1753 u33 33) u38 38),(R Z7177 u16 16),(R (R Z1753 u33 33) u38 38),(R (R Z1753 u33 33) u38 38)⟩,⟨Z2646,Z7674,Z2646,Z2646⟩,Z3581⟩,⟨⟨Z1006,Z6470,Z1006,Z1006⟩,⟨(R u102 Z1992 102),(R Z7301 u16 16),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u87 Z2822 87),(R (R Z7839 u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3854⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R (R Z4995 u12 12) u27 27) u76 76) u91 91),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u87 Z1233 87),(R Z6820 u30 30),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2240 107),Z7412,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z382,(R (R Z5588 u27 27) u91 91),Z382,Z382⟩,⟨(R (R Z1460 u76 76) u91 91),Z6975,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R Z2485 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3351⟩,⟨⟨Z774,Z6154,Z774,Z774⟩,⟨(R u107 Z1827 107),(R (R Z7201 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2667,(R Z7700 u30 30),Z2667,Z2667⟩,Z3633⟩,⟨⟨Z1028,Z6550,Z1028,Z1028⟩,⟨Z2049,(R Z7320 u16 16),Z2049,Z2049⟩,Z2853,Z3882⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5038 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1306 u81 81) u91 91) u93 93),(R (R Z6880 u64 64) u128 128),(R (R (R Z1306 u81 81) u91 91) u93 93),(R (R (R Z1306 u81 81) u91 91) u93 93)⟩,⟨(R u45 Z2300 45),Z7440,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3103 u128 128)⟩,⟨⟨Z400,(R (R Z5665 u27 27) u91 91),Z400,Z400⟩,⟨(R u29 Z1575 29),Z7012,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u49 Z2525 49),(R (R Z7611 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3418⟩,⟨⟨Z923,(R Z6278 u16 16),Z923,Z923⟩,⟨Z1879,(R (R Z7237 u64 64) u128 128),Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z7764,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3715⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u93 93),Z6638,(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z2081,(R Z7339 u16 16),Z2081,Z2081⟩,(R Z2890 u128 128),(R (R Z4750 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24295 ok24295)
