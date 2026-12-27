import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s35641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 15101075617) (lf 7379409277394614468624) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289221) (lf 1080956277599633448) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 1153035862943596552) (lf 1876163) (lf 1876163))) (node (node (lf 110511187370119) (lf 3342697) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044928033423917192) (lf 8855446040869469945872) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 42336231399437) (lf 131954281152576) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461640) (lf 17181081620) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10035389073414974177288) (lf 878307490654584856) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104703966975552176150) (lf 8265006119719660945432) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132505178595473) (lf 1080966173204283450) (lf 132505178595473) (lf 132505178595473)) (node (lf 1657386792662171728) (lf 1153051257985663012) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 101715094462613) (lf 14228676692) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227823600260169882) (lf 8264979101420431556638) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385289) (lf 14161477688) (lf 5973385289) (lf 5973385289)) (node (lf 17248985325) (lf 17181818990) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 6862963493724590800912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165191) (lf 8855256905078282829868) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 11408850956) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399558) (lf 3277173) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8633913990596238000266) (lf 6862945483724127797272) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129756131049668) (lf 13825409102) (lf 129756131049668) (lf 129756131049668)) (node (lf 16040943787) (lf 15839002732) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 878304192522305566) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 927825094175735832) (lf 135802505322663) (lf 135802505322663)) (node (lf 8855446076609772716176) (lf 954868682172563520) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8255348851) (lf 129753781469226) (lf 8255348851) (lf 8255348851))) (node (node (lf 7969822190145161576584) (lf 107214598504502) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115691405495) (lf 8265069173412979130398) (lf 106115691405495) (lf 106115691405495)) (node (lf 761939) (lf 17181696060) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 1153035866164822072) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 13221798021) (lf 13221798021)) (node (lf 12282306727) (lf 131951059927056) (lf 12282306727) (lf 12282306727)) (node (lf 128106595147973) (lf 918828890037256236) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 107756703416332) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797121270329483274) (lf 3441023) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 129753983303844) (lf 8855211858086892765208) (lf 129753983303844) (lf 129753983303844)) (node (lf 8781650092566125265038) (lf 864791192066850870) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177957) (lf 140751448309840) (lf 16175177957) (lf 16175177957))) (node (node (lf 14295441557) (lf 13087637548) (lf 14295441557) (lf 14295441557)) (node (lf 66524279021593) (lf 94568603549726) (lf 66524279021593) (lf 66524279021593)) (node (lf 1098997070630109380) (lf 8855365009061525962828) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 134706416615636) (lf 129754720993336) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10805797013) (lf 1008916274136809507) (lf 10805797013) (lf 10805797013)) (node (lf 175926223028280) (lf 116559507521576) (lf 175926223028280) (lf 175926223028280)) (node (lf 1728667) (lf 6125057697579801018376) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 8781695128555888640080) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 7527172381168909221904) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769480) (lf 123157516910646) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500754985) (lf 101164599672846) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10671497359) (lf 918841536031588368) (lf 10671497359) (lf 10671497359)) (node (lf 63225878470707) (lf 7822239225953552613400) (lf 63225878470707) (lf 63225878470707)) (node (lf 62128917192781) (lf 7527172404258653405242) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927759) (lf 107763145932836) (lf 7449927759) (lf 7449927759))) (node (node (lf 12282159251) (lf 13087719478) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 116558836432926) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827033) (lf 1728524) (lf 1827033) (lf 1827033)) (node (lf 13872496543862660726840) (lf 17181425726) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8191210140627843104910) (lf 131954482544752) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663171) (lf 7600923341861002149928) (lf 1663171) (lf 1663171)) (node (lf 193520556769360) (lf 129751499767816) (lf 193520556769360) (lf 193520556769360)) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624741008) (lf 711647914015047696) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412634141899923931268) (lf 109962706092076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 828740400519954444) (lf 1892547) (lf 1892547))) (node (node (lf 110510650499205) (lf 3195245) (lf 110510650499205) (lf 110510650499205)) (node (lf 10994520700901422022666) (lf 6346391613663047041048) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 59928551661581) (lf 116561655005256) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110232232) (lf 11007164452) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 88520417992841) (lf 954852741401444376) (lf 88520417992841) (lf 88520417992841)) (node (lf 101717107957911) (lf 7600959361861928157208) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353741) (lf 8855337980866691924032) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363565) (lf 127554489745446) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88520954912905) (lf 16107462768) (lf 88520954912905) (lf 88520954912905)) (node (lf 173727132655660) (lf 7600923336363444011038) (lf 173727132655660) (lf 173727132655660)) (node (lf 8120967257) (lf 14161526846) (lf 8120967257) (lf 8120967257)) (node (lf 17181868268) (lf 1153025970157371442) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 125905692598437) (lf 7822194185559232315408) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259986953) (lf 7600896322462261133356) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 12348489740) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885804043) (lf 3408249) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964965) (lf 7822176175558769311768) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920481182758551622) (lf 131956428636256) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129722662989) (lf 101165807665208) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7748434236364146507923) (lf 918841536971112478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 8855446045267516456984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728707) (lf 7822338331533634011208) (lf 1728707) (lf 1728707)) (node (lf 16846348531) (lf 1153019372550635562) (lf 16846348531) (lf 16846348531))) (node (node (lf 2080595979) (lf 1008913531397734458) (lf 2080595979) (lf 2080595979)) (node (lf 106115691372703) (lf 954849990474891294) (lf 106115691372703) (lf 106115691372703)) (node (lf 680011) (lf 140752455336016) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 1044942872669356092) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 2617319431) (lf 2617319431)) (node (lf 127005875314855) (lf 7527091316375616405520) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311039013061) (lf 8265096202707324796972) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 936853181466918924) (lf 16040927463) (lf 16040927463))) (node (node (lf 17043571204107) (lf 878285499884830736) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040419495) (lf 105563317338136) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412365) (lf 7822347328837284118582) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177901) (lf 140753461575790) (lf 16175177901) (lf 16175177901))) (node (node (lf 1237015) (lf 878304193461829676) (lf 1237015) (lf 1237015)) (node (lf 101717107875993) (lf 7527046288075924013086) (lf 101717107875993) (lf 101717107875993)) (node (lf 1098995421161226388) (lf 1080976068808933452) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 974951) (lf 12751192124) (lf 974951) (lf 974951))) (node (node (lf 1261716) (lf 109964249989192) (lf 1261716) (lf 1261716)) (node (lf 141300197744801) (lf 6863008542915004121128) (lf 141300197744801) (lf 141300197744801)) (node (lf 1126021966727823514) (lf 91268592222216) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3293461))) (node (node (node (lf 13745036271623) (lf 3408225) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112224777) (lf 8855337954478412857360) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181279307) (lf 109963645616186) (lf 7181279307) (lf 7181279307)) (node (lf 66528037642281) (lf 114358739402766) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113810124955787) (lf 107212048367632) (lf 113810124955787) (lf 113810124955787)) (node (lf 133603213631667) (lf 7084387477402337886232) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750363153) (lf 900822188109135930) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192058063) (lf 130852890460196) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 6715326495144419672198) (lf 13087752250) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 32439015923739) (lf 6863008537417445982238) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728711) (lf 1728672) (lf 1728711) (lf 1728711)) (node (lf 1007723) (lf 17181474884) (lf 1007723) (lf 1007723))) (node (node (lf 10805829777) (lf 83572547584016) (lf 10805829777) (lf 10805829777)) (node (lf 55531042086981) (lf 7600959370658021179432) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345375905) (lf 7231952413996934955016) (lf 141302345375905) (lf 141302345375905)) (lf 3309861)))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 7379454313390888255504) (lf 417827) (lf 417827)) (node (lf 5302198343) (lf 123156845821996) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 93469226123276) (lf 1925283) (lf 1925283))) (node (node (lf 92919001391241) (lf 3342703) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550774955) (lf 7084261376612771282968) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114897932) (lf 113263388508236) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960491) (lf 93469226270762) (lf 7449960491) (lf 7449960491))) (node (node (lf 87970662170760) (lf 107212585238552) (lf 87970662170760) (lf 87970662170760)) (node (lf 135802505339063) (lf 900803496411463704) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085524113) (lf 8265060184905422045248) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057856721) (lf 7674728331454972461094) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119309428007061) (lf 983107) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592315) (lf 864777997927317534) (lf 4362592315) (lf 4362592315)) (node (lf 8120901657) (lf 15570985064) (lf 8120901657) (lf 8120901657)) (node (lf 210014640652350) (lf 140749836877880) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2483200005) (lf 3408201) (lf 2483200005) (lf 2483200005)) (node (lf 1026913085091496068) (lf 100065222246416) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259970569) (lf 837764096744439852) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 13959299084) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476885643) (lf 3506553) (lf 11476885643) (lf 11476885643)) (node (lf 33538124849165) (lf 94568200896536) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920480632667160590) (lf 7379535399074901999670) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13429720636300764741676) (lf 104464342564924) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1243006692703223812) (lf 89620801847326) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35737953558553) (lf 6862945487022662680606) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327135043605) (lf 8855365006862502707272) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1153025969620500522) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 107214866939962) (lf 1269907) (lf 1269907)) (node (lf 12819325087) (lf 94569274638376) (lf 12819325087) (lf 12819325087)) (node (lf 614427) (lf 855758700151930888) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 140753326932028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3473749) (lf 4765048839) (lf 4765048839)) (node (lf 15503515783) (lf 7527109330774125920272) (lf 15503515783) (lf 15503515783)) (node (lf 119310502109321) (lf 1008900882584829996) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 140753326931980) (lf 16577847527) (lf 16577847527))) (node (node (lf 43432789794823) (lf 774698305241579536) (lf 43432789794823) (lf 43432789794823)) (node (lf 12819161231) (lf 116558433779736) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434569) (lf 8855446061760190873654) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307497500845) (lf 93469494558756) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080563219) (lf 1008900885470511148) (lf 2080563219) (lf 2080563219)) (node (lf 105565532897432) (lf 8855211861385427648542) (lf 105565532897432) (lf 105565532897432)) (node (lf 729111) (lf 1080977168320561230) (lf 729111) (lf 729111)) (node (lf 135805928259766) (lf 15838576700) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1288063580369010710) (lf 1080976073842098252) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1153027620231119008) (lf 7379535391378320605224) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843423) (lf 1153014972222357512) (lf 1843423) (lf 1843423)) (lf 3490073))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (node (lf 92919941079177) (lf 8265060158517142978576) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 123157785346106) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 7674701296663068655630) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892706439) (lf 10939990040) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620322978) (lf 7822257240352062128152) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085573325) (lf 918836586618650682) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080995317913796814) (lf 8560118002699601379364) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10330428896601853558792) (lf 13087801408) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001528610987) (lf 7822239229252087496734) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023647) (lf 14161313828) (lf 2023647) (lf 2023647)) (node (lf 2056435) (lf 134154378182736) (lf 2056435) (lf 2056435))) (node (node (lf 123705863954585) (lf 7526956208386795044880) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926681115943859833552900) (lf 900812292504485928) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564843680) (lf 1044909887320457224) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3309863)))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 8855193839290336739344) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 7527091331768779194412) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 11006148620) (lf 7315726437) (lf 7315726437))) (node (node (lf 6198790635083801870468) (lf 3457393) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167038635) (lf 8264852997332330070040) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 13691191372) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 12751994942) (lf 15906726091) (lf 15906726091))) (node (node (lf 114359947894920) (lf 10603749406) (lf 114359947894920) (lf 114359947894920)) (node (lf 105015642841239) (lf 918817894920978456) (lf 105015642841239) (lf 105015642841239)) (node (lf 8265082710607389065360) (lf 8855365002464456196160) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919587536) (lf 11408998442) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6789122479188201341064) (lf 918841538581725238) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638576148511) (lf 8265060166213724373022) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272265) (lf 2097375) (lf 15101272265) (lf 15101272265)) (node (lf 17248821441) (lf 9002866893062316474424) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074084997) (lf 3375437) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912192706764834) (lf 112159850332176) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135754527523827993837576) (lf 8855337969871575646252) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547813) (lf 16375513100) (lf 16443547813) (lf 16443547813))) (node (node (lf 42332338626565) (lf 3416479) (lf 42332338626565) (lf 42332338626565)) (node (lf 130303739125925) (lf 7527046284777389129752) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532717199) (lf 8264979114614571089974) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057873069) (lf 140750240350270) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10268876947) (lf 1008913530189774888) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136281) (lf 7600815249972386922526) (lf 66524279136281) (lf 66524279136281)) (node (lf 102762974708232082422267924) (lf 954873080219074632) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1675403390463279188) (lf 12348522552) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10671579275) (lf 1008913531800387648) (lf 10671579275) (lf 10671579275)) (node (lf 35738356260921) (lf 105564391079976) (lf 35738356260921) (lf 35738356260921)) (node (lf 2056415) (lf 10738532360) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 1153035866970128452) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355786375) (lf 3473751) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 7379562399781945344016) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 109963377180726) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 87970460172302) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431691) (lf 13087408144) (lf 113809185431691) (lf 113809185431691)) (node (lf 130853293572238) (lf 6863008534118911098904) (lf 130853293572238) (lf 130853293572238)) (node (lf 62127843434513) (lf 7600923351756606799930) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211051) (lf 97867541135396) (lf 7584211051) (lf 7584211051))) (node (node (lf 10671562903) (lf 94568939716652) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 105563719991326) (lf 1531963) (lf 1531963)) (node (lf 581655) (lf 14161084424) (lf 581655) (lf 581655)) (node (lf 66528305946681) (lf 114361960628286) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 88521357615247) (lf 116561319755860) (lf 88521357615247) (lf 88521357615247)) (node (lf 581699) (lf 8855274917277769089064) (lf 581699) (lf 581699)) (node (lf 1585320401323098192) (lf 104462731952136) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3440927))) (node (node (node (lf 84122371432583) (lf 3309923) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447385737) (lf 8265069165716397735952) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 112163071557696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 90169885884436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9346855575561) (lf 837753097467224088) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 7379562404179991855128) (lf 1499191) (lf 1499191)) (node (lf 132505178595529) (lf 8855392020763685584954) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913489) (lf 1153025969217847332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573028832560988168) (lf 13691805772) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126004372998078634) (lf 7379535385880762466334) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023575) (lf 140752454991910) (lf 2023575) (lf 2023575)) (node (lf 16846250171) (lf 17181769832) (lf 16846250171) (lf 16846250171))) (node (node (lf 12953329817) (lf 6346391609265000529936) (lf 12953329817) (lf 12953329817)) (node (lf 125908377215173) (lf 918826691014000680) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 8707718961494147710984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195179))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 90117) (lf 90117)) (node (lf 123705863905425) (lf 7526983229984559317008) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377182341) (lf 100067101294636) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876131) (lf 1153049057083326472) (lf 1876131) (lf 1876131))) (node (node (lf 110512261111943) (lf 3391851) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044936279962468488) (lf 1008885489422041104) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388872717) (lf 12885884992) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461608) (lf 1153022669609173012) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1225023080250851340) (lf 900827138058944536) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104730989123407757334) (lf 8855301930079440338968) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556937) (lf 7527172407557188288576) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662138960) (lf 101166210285606) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88520954929289) (lf 15033720928) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738222026797) (lf 8855274911780210950174) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120901717) (lf 14966784056) (lf 8120901717) (lf 8120901717)) (node (lf 17181917428) (lf 9002839868166017318962) (lf 17181917428) (lf 17181917428)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 7379472327789397770256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503777927) (lf 819749698234925100) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 93462515236876) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793767399556) (lf 3309941) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1417261) (lf 7379454317788934766616) (lf 1417261) (lf 1417261)) (node (lf 129756332400836) (lf 123159530176596) (lf 129756332400836) (lf 129756332400836)) (node (lf 15772246187) (lf 15973220462) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 878307491057238046) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 8265096191712208519192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 696403) (lf 1008911877701107776) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 130853293113386) (lf 7852679219) (lf 7852679219))) (node (node (lf 7969822190145161560200) (lf 878307492936286266) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953575611) (lf 927828392710619166) (lf 12953575611) (lf 12953575611)) (node (lf 761931) (lf 140751649882174) (lf 761931) (lf 761931)) (node (lf 3227907) (lf 1153051259327840312) (lf 3227907) (lf 3227907)))) (node (node (node (lf 882795696851320965) (lf 3408207) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 11342766215) (lf 9664659472) (lf 11342766215) (lf 11342766215)) (node (lf 110514274869385) (lf 8265069181109560524844) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 127550328635404) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797121270128132100) (lf 3473791) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 15839109284) (lf 774702706844860440) (lf 15839109284) (lf 15839109284)) (node (lf 8781650092016033906830) (lf 8265042165009354391606) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823949) (lf 1071984265401319528) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108257235077) (lf 878301994438541356) (lf 117108257235077) (lf 117108257235077)) (node (lf 11511308769138242404392) (lf 6715389548831227346974) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 972894631594852500) (lf 927853681478058060) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 991351) (lf 130854232637496) (lf 991351) (lf 991351))) (node (node (lf 10738679956) (lf 1008916274136809539) (lf 10738679956) (lf 10738679956)) (node (lf 175926223011896) (lf 123156577386536) (lf 175926223011896) (lf 175926223011896)) (node (lf 2056395) (lf 90169080578056) (lf 2056395) (lf 2056395)) (node (lf 3522833) (lf 1153049061915164752) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 7600959357463881646096) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443753096) (lf 131953610063926) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642341) (lf 9529950222) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113810124972175) (lf 1008913528579162128) (lf 113810124972175) (lf 113810124972175)) (node (lf 11289920813158002606098) (lf 8264961083723387158552) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750395921) (lf 7822320309438543102010) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503521126143666995278) (lf 114360215797796) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10671546503) (lf 12482723875) (lf 10671546503) (lf 10671546503)) (node (lf 67624059232307) (lf 123155906297886) (lf 67624059232307) (lf 67624059232307)) (node (lf 1777863) (lf 1826828) (lf 1777863) (lf 1777863)) (node (lf 13872496542763149099064) (lf 114362363281476) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8191210140627843072142) (lf 5829855753602429288464) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 8855301938875533361192) (lf 1613893) (lf 1613893)) (node (lf 141302345441489) (lf 130851011411976) (lf 141302345441489) (lf 141302345441489)) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 92368640737296) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 112161729380396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 855761998686830604) (lf 1892515) (lf 1892515))) (node (node (lf 92919001325701) (lf 3211631) (lf 92919001325701) (lf 92919001325701)) (node (lf 10994736881380184383522) (lf 86871619387416) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100344827939109294114947140) (lf 123158724870216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992018976014504) (lf 90170691387428) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 114908697059465) (lf 1008913529116033048) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669491) (lf 7822320290746845429784) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085556881) (lf 900825486644019264) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107217) (lf 129753513033766) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101715631349909) (lf 16107724912) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564735) (lf 7822284265248361283614) (lf 1564735) (lf 1564735)) (node (lf 6510288921) (lf 14966833214) (lf 6510288921) (lf 6510288921)) (node (lf 210014909153390) (lf 1153035865762168882) (lf 210014909153390) (lf 210014909153390)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 774711505958748292) (lf 8264916043329066860560) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57729796874309) (lf 7822257251347178405932) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 491532) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403045515) (lf 3424633) (lf 10403045515) (lf 10403045515)) (node (lf 33538124898317) (lf 8264898033328603856920) (lf 33538124898317) (lf 33538124898317)) (node (lf 12322785372643846045710) (lf 15033368672) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 62129722466349) (lf 855785095008075832) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1220629) (lf 954870333990141982) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1008889887468552216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990867) (lf 8265060189303468556360) (lf 1990867) (lf 1990867)) (node (lf 16577880243) (lf 1153022671085568042) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959676955) (lf 102262634922019) (lf 3959676955) (lf 3959676955)) (node (lf 12953575583) (lf 8855446048566051340318) (lf 12953575583) (lf 12953575583)) (node (lf 1007699) (lf 140753058463827) (lf 1007699) (lf 1007699)) (node (lf 3318163) (lf 140750642249788) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3375445) (lf 4764803079) (lf 4764803079)) (node (lf 127004935774343) (lf 819734305072136208) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035269) (lf 8855392013067104190508) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 140750239547404) (lf 16577798375) (lf 16577798375))) (node (node (lf 17043571204103) (lf 878288798419763216) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819193999) (lf 109961363914776) (lf 12819193999) (lf 12819193999)) (node (lf 62127843434573) (lf 8265069186607118663734) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057627309) (lf 91270471270436) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2080579607) (lf 918828892922937388) (lf 2080579607) (lf 2080579607)) (node (lf 106115288604825) (lf 7600833264370896437278) (lf 106115288604825) (lf 106115288604825)) (node (lf 729171) (lf 954876378753957966) (lf 729171) (lf 729171)) (node (lf 974903) (lf 13153894460) (lf 974903) (lf 974903))) (node (node (lf 1310868) (lf 927853686511222860) (lf 1310868) (lf 1310868)) (node (lf 141300197695649) (lf 7084369471799921393704) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510321749) (lf 6789149491433807593480) (lf 6510321749) (lf 6510321749)) (lf 3375385))) (node (node (node (lf 13745036271621) (lf 3440993) (lf 13745036271621) (lf 13745036271621)) (node (lf 57728185999369) (lf 900799098364952592) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302214667) (lf 112162668904506) (lf 5302214667) (lf 5302214667)) (node (lf 62129453998121) (lf 127552879132686) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892706443) (lf 878288798956634136) (lf 13892706443) (lf 13892706443)) (node (lf 133602945163411) (lf 7379535382582227583000) (lf 133602945163411) (lf 133602945163411)) (node (lf 62127843385361) (lf 7822338323837052616762) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194343) (lf 134151425392676) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253401) (lf 12885426211) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 7084369466302363254814) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023635) (lf 116012436684880) (lf 2023635) (lf 2023635)) (node (lf 1007675) (lf 127557308317776) (lf 1007675) (lf 1007675))) (node (node (lf 12953329823) (lf 6862873421732043227152) (lf 12953329823) (lf 12953329823)) (node (lf 46734412128261) (lf 7822320299542938452008) (lf 46734412128261) (lf 46734412128261)) (node (lf 1153045214564909264) (lf 8560117987306438590472) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 7527028265980833103888) (lf 1351843) (lf 1351843)) (node (lf 6912860231) (lf 131952938975276) (lf 6912860231) (lf 6912860231)) (node (lf 1990851) (lf 1310732) (lf 1990851) (lf 1990851))) (node (node (lf 110511187435657) (lf 3375473) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611234443) (lf 7379409281792660979736) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082885) (lf 116561923440716) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133265261412394) (lf 11946688562) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 114358941237384) (lf 774708756708950046) (lf 114358941237384) (lf 114358941237384)) (node (lf 101717107859607) (lf 7600977376260437671960) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178546321) (lf 8855355995265201438784) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347153) (lf 1153029267886997542) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101715631349897) (lf 1597560) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356211743) (lf 8855337962174994251806) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272277) (lf 15571083368) (lf 15101272277) (lf 15101272277)) (node (lf 1720442135784570942) (lf 7231979461982978293816) (lf 1720442135784570942) (lf 1720442135784570942)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 4630683653) (lf 4630683653)) (node (lf 1026915284114751620) (lf 102264245534736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 7527172396562072010796) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 15570108428) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3539321) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723173) (lf 6715389545532692463640) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858300615) (lf 7527109351664846848054) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429734148748914294828) (lf 882809991307231294) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 10182981044251920580612) (lf 107212987891742) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023607) (lf 7084306415907579953182) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762974726248130400632900) (lf 927851482454802504) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306159701) (lf 114361155321906) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269899) (lf 918839888039215168) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 774711502937882664) (lf 12819292319) (lf 12819292319)) (node (lf 1007643) (lf 140746615259144) (lf 1007643) (lf 1007643)) (node (lf 3211529) (lf 1153029269497610302) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 127005875298439) (lf 7822257235954015617040) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595131529) (lf 1080958476622889004) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 10738581518) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961376916589078724614) (lf 9663963152) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040583311) (lf 123155503644696) (lf 16040583311) (lf 16040583311)) (node (lf 44535523123217) (lf 1008906380142968886) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906480301) (lf 765702100633337892) (lf 15906480301) (lf 15906480301))) (node (node (lf 2080563207) (lf 1008913530458210348) (lf 2080563207) (lf 2080563207)) (node (lf 101717040758936) (lf 774706005379743774) (lf 101717040758936) (lf 101717040758936)) (node (lf 680007) (lf 1008922872817385556) (lf 680007) (lf 680007)) (node (lf 66528440393785) (lf 15972810812) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1288063580369010702) (lf 112161125761100) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 140750441922720) (lf 7527109343968265453608) (lf 140750441922720) (lf 140750441922720)) (node (lf 1827023) (lf 97865662087176) (lf 1827023) (lf 1827023)) (lf 3522841))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402149) (lf 8855355968876922372112) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772278987) (lf 131953878499386) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404873) (lf 1153025967741452302) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892837519) (lf 13087473688) (lf 13892837519) (lf 13892837519)) (node (lf 1089971177395601554) (lf 8264979098121896673304) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178595533) (lf 7822347331036307374138) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 1153022670682914852) (lf 1974385) (lf 1974385))) (node (node (lf 10330573011789929414664) (lf 13423108168) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 102816351084699) (lf 8264961087021922041886) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826967) (lf 14966620196) (lf 1826967) (lf 1826967)) (node (lf 2056427) (lf 17181573200) (lf 2056427) (lf 2056427))) (node (node (lf 123705863954577) (lf 8264825971336519286800) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111747322053) (lf 7822338313941447966760) (lf 117111747322053) (lf 117111747322053)) (node (lf 876645) (lf 140746615652360) (lf 876645) (lf 876645)) (lf 3326247)))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 756683910288834576) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 7600878308063751618604) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 90163980304396) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204227498123) (lf 8855148807692109463576) (lf 129204227498123) (lf 129204227498123)) (node (lf 1062963875027697860) (lf 116562057658446) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906726059) (lf 13154648132) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 13087522846) (lf 1204243) (lf 1204243)) (node (lf 135802505322675) (lf 7822347312344609701912) (lf 135802505322675) (lf 135802505322675)) (node (lf 8855378520966094717072) (lf 927847084408291392) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153054011731837136) (lf 107763548586026) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7969714099905612644488) (lf 927841584031383587) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228341815) (lf 8855355976573503766558) (lf 4228341815) (lf 4228341815)) (node (lf 15101272217) (lf 140751649783858) (lf 15101272217) (lf 15101272217)) (node (lf 141303419248833) (lf 1153025970560024632) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 10847144904496058220550) (lf 113259361976336) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485877768) (lf 900814491527741484) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 2097164) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217707533) (lf 3359103) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611226276) (lf 7600833261072361553944) (lf 11611226276) (lf 11611226276)) (node (lf 8781650092566125297862) (lf 837769594302578742) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726093) (lf 936856485370658884) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108257235091) (lf 11543085091) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953443865) (lf 8264898036627138740254) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311307415701) (lf 8855446071655795523656) (lf 119311307415701) (lf 119311307415701)) (node (lf 1675405039932047444) (lf 104465953177656) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 12550660251) (lf 107215269593152) (lf 12550660251) (lf 12550660251)) (node (lf 1441187619047702584) (lf 109962437656616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826971) (lf 855771899257929736) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 9003056050843736145988) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 7600923328666862616592) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 112162400469046) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 1062937482520002574) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365063) (lf 878301992559493136) (lf 87420906365063) (lf 87420906365063)) (node (lf 130854635782286) (lf 7084369463003828371480) (lf 130854635782286) (lf 130854635782286)) (node (lf 53331750395977) (lf 8265006138411358617658) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211047) (lf 101166076067876) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268893319) (lf 94566053601324) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399027) (lf 109961766567966) (lf 34638710399027) (lf 34638710399027)) (node (lf 974871) (lf 14966390792) (lf 974871) (lf 974871)) (node (lf 13872496543863466164312) (lf 127556100358206) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88521357582479) (lf 1080987068958376032) (lf 88521357582479) (lf 88521357582479)) (node (lf 614467) (lf 837761897721184296) (lf 614467) (lf 614467)) (node (lf 1585320401323098192) (lf 107761266884616) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3473695))) (node (node (node (lf 92918464454791) (lf 3342691) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160329) (lf 8855364976076177129488) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 113262583201856) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 93468420816916) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44531361898509) (lf 837753098071392280) (lf 44531361898509) (lf 44531361898509)) (node (lf 93694038668630720082395158) (lf 7527136356769936703512) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912858284177) (lf 954865383637680186) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722695761) (lf 7674728330355460833316) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573028832560971784) (lf 13825761358) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126004372998078618) (lf 7527109338470707314718) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076798002143725928598) (lf 14161362986) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17249034485) (lf 130857722298476) (lf 17249034485) (lf 17249034485))) (node (node (lf 15100813465) (lf 86871082516496) (lf 15100813465) (lf 15100813465)) (node (lf 117111478853765) (lf 927833890268758056) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 1153025967338799112) (lf 1892581) (lf 1892581)) (lf 3326251))))) (node (node (node (node (node (lf 90119) (lf 3506487) (lf 90119) (lf 90119)) (node (lf 123708011454617) (lf 8264852992934283558928) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172896167502018) (lf 102266124582956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 1153051256106614792) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432581) (lf 3457387) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044936279962452104) (lf 1080943083460100112) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59929625468997) (lf 112163608428616) (lf 59929625468997) (lf 59929625468997)) (node (lf 8855486620552901755048) (lf 1153051256911921172) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1225023080250851336) (lf 918823944382414872) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 105015777091763) (lf 864774699392434200) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178579145) (lf 7600959383852160712768) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792527921232) (lf 11140562982) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 101715631349911) (lf 15033172035) (lf 101715631349911) (lf 101715631349911)) (node (lf 173727132655674) (lf 837756400163045406) (lf 173727132655674) (lf 173727132655674)) (node (lf 5973385241) (lf 1728572) (lf 5973385241) (lf 5973385241)) (node (lf 17181917420) (lf 1153022671622438962) (lf 17181917420) (lf 17181917420)))) (node (node (node (lf 872488965) (lf 3260741) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 7527046280379342618640) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486430125394151096454) (lf 7379535393577343860780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 1062942977795899404) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 33538124898341) (lf 7527028270378879615000) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 131955623329876) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 16375873652) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 900827138461597726) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 8855392002071987912728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942163) (lf 1080969471739166784) (lf 942163) (lf 942163)) (node (lf 16577896691) (lf 134151828045866) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 918841538850160698) (lf 1269787) (lf 1269787)) (node (lf 106115691405471) (lf 8265096195010743402526) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007709) (lf 140750642372676) (lf 1007709) (lf 1007709)) (node (lf 3252619) (lf 140750239547452) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3440975) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 6863008529720864587792) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035271) (lf 8855364991469339918380) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 129749620326412) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797121270329483268) (lf 3506559) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819194023) (lf 100065759117336) (lf 12819194023) (lf 12819194023)) (node (lf 1712209) (lf 8265060179407863906358) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 1099005863165591656) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295408773) (lf 837764092583575587) (lf 14295408773) (lf 14295408773)) (node (lf 106115288719529) (lf 6862963501421172195358) (lf 106115288719529) (lf 106115288719529)) (node (lf 1098997070630109332) (lf 8855446073854818779212) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147447) (lf 134152767569976) (lf 8121147447) (lf 8121147447))) (node (node (lf 10738679956) (lf 1008916280780783688) (lf 10738679956) (lf 10738679956)) (node (lf 106115691389089) (lf 131952670539816) (lf 106115691389089) (lf 106115691389089)) (node (lf 1663131) (lf 6789140484234552836104) (lf 1663131) (lf 1663131)) (node (lf 3178773) (lf 1153051260938453072) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 7822320286348798918672) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 12214796342) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 104463134605326) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13892722831) (lf 1080971122617221136) (lf 13892722831) (lf 13892722831)) (node (lf 11289920815357025861650) (lf 8855256894083166552088) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62127843418129) (lf 8265042167208377647162) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090831) (lf 127554355527716) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12282224791) (lf 12483584058) (lf 12282224791) (lf 12282224791)) (node (lf 67624059232299) (lf 131951999451166) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023641) (lf 17181696012) (lf 2023641) (lf 2023641)) (node (lf 2056315) (lf 127556503011396) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140077751713934) (lf 6198790635077291409424) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 864783495485456424) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709622460577) (lf 17180983304) (lf 123709622460577) (lf 123709622460577)) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 6862945479326081286160) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 113261241024556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 9932275724) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 3244399) (lf 110511187370117) (lf 110511187370117)) (node (lf 10994736873683535806474) (lf 6715326495137909162008) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344237589254090412032012) (lf 131954818023496) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 11141382182) (lf 7449976939) (lf 7449976939))) (node (node (lf 114909770817679) (lf 1080953530968047640) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015777091751) (lf 8265042148516679974936) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178579089) (lf 7600977398250670227520) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363537) (lf 17181229094) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 119307817394325) (lf 983075) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356244535) (lf 8265006123018195828766) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901705) (lf 13959323728) (lf 8120901705) (lf 8120901705)) (node (lf 210014909153342) (lf 936849882932019256) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284316102818) (lf 8855211853688846254096) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 44535120437257) (lf 8264979109117012951084) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 12751192076) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723179) (lf 8855193843688383250456) (lf 59927477723179) (lf 59927477723179)) (node (lf 12322920481182758551566) (lf 16107110512) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13429734148749317144620) (lf 882806692772347960) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 46730922074131) (lf 1008913529518686238) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653868811560468630) (lf 1080947481506611224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728659) (lf 8855355999663247949896) (lf 1728659) (lf 1728659)) (node (lf 16846315699) (lf 1062942977796046890) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959644171) (lf 102265521111098) (lf 3959644171) (lf 3959644171)) (node (lf 12819325111) (lf 1008893186003435550) (lf 12819325111) (lf 12819325111)) (node (lf 679963) (lf 140753462091886) (lf 679963) (lf 679963)) (node (lf 3326211) (lf 1044949469739221052) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 2617368583) (lf 2617368583)) (node (lf 12282290311) (lf 7084387473004291375120) (lf 12282290311) (lf 12282290311)) (node (lf 114912455598217) (lf 954857687056285740) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 936856480001851404) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789811215) (lf 774698303698001936) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583339) (lf 112160387203096) (lf 16040583339) (lf 16040583339)) (node (lf 44535523155985) (lf 927841586850152502) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906676941) (lf 6789149506826970382372) (lf 15906676941) (lf 15906676941))) (node (node (lf 1677910023) (lf 918841537910636588) (lf 1677910023) (lf 1677910023)) (node (lf 864792845495894168) (lf 7822194193255813709854) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 729159) (lf 8855446074954330406990) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 13959299132) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302559) (lf 954875284275494988) (lf 1302559) (lf 1302559)) (node (lf 106115624272032) (lf 8264961092519480180776) (lf 106115624272032) (lf 106115624272032)) (node (lf 6510321741) (lf 8560036922513145774088) (lf 6510321741) (lf 6510321741)) (lf 3424537))) (node (node (node (lf 40133852209157) (lf 3473761) (lf 40133852209157) (lf 40133852209157)) (node (lf 10920940896786378424328) (lf 7600977371862391160848) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 13893214411) (lf 113262180548666) (lf 13893214411) (lf 13893214411)) (node (lf 66527500509225) (lf 129751902421006) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10671480967) (lf 774702701744513048) (lf 10671480967) (lf 10671480967)) (node (lf 133603213598867) (lf 7527109335172172431384) (lf 133603213598867) (lf 133603213598867)) (node (lf 62128917192721) (lf 8265060181606887161914) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194319) (lf 17181212708) (lf 16175194319) (lf 16175194319))) (node (node (lf 31337759301641) (lf 12886237248) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015911276715) (lf 7527091324072197799966) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728663) (lf 122609506451536) (lf 1728663) (lf 1728663)) (node (lf 8255332411) (lf 129756331606096) (lf 8255332411) (lf 8255332411))) (node (node (lf 15100813471) (lf 7084234350616960499728) (lf 15100813471) (lf 15100813471)) (node (lf 97926681079912863791333380) (lf 8265042157312772997160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 882780298319200264) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 7600815242275805528080) (lf 1368227) (lf 1368227)) (node (lf 5302181895) (lf 11543707692) (lf 5302181895) (lf 5302181895)) (node (lf 1990819) (lf 10737909772) (lf 1990819) (lf 1990819))) (node (node (lf 110512261177481) (lf 3408241) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772000427) (lf 7526983234382605828120) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323595) (lf 123158993305676) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 12349341752) (lf 16040960235) (lf 16040960235))) (node (node (lf 114359947894926) (lf 10603487262) (lf 114359947894926) (lf 114359947894926)) (node (lf 135802102669479) (lf 8265060162915189489688) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353681) (lf 918839885153534016) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314385) (lf 1153035864956862502) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 119307817394313) (lf 837769597188259894) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362592311) (lf 900806794946347038) (lf 4362592311) (lf 4362592311)) (node (lf 14564368585) (lf 15839518828) (lf 14564368585) (lf 14564368585)) (node (lf 17248952545) (lf 7674701319752812838968) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 105562780467216) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 7600959372857044434988) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 15838576652) (lf 15906676901) (lf 15906676901))) (node (node (lf 909820593553129611) (lf 3187075) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 59926403915789) (lf 6862963498122637312024) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300559) (lf 7600896327959819272246) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177963) (lf 936853186835775550) (lf 16175177963) (lf 16175177963))) (node (node (lf 1243039678052057092) (lf 11274616867) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 31339772715033) (lf 7379454321087469649950) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762089264516544363790356) (lf 8265096218100487585864) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306045013) (lf 127555295051826) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1532059) (lf 918841539252813888) (lf 1532059) (lf 1532059)) (node (lf 864796144299327646) (lf 100066832859176) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12765696388744587329562) (lf 78074452492296) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3293449) (lf 8560226103384309628990) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 10134560903) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 8264979093723850162192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668971721) (lf 102266795671606) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 801728704132038670) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365067) (lf 10939924496) (lf 87420906365067) (lf 87420906365067)) (node (lf 104465014505614) (lf 131951596797976) (lf 104465014505614) (lf 104465014505614)) (node (lf 62128917192783) (lf 7379562422871689527354) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855504637150434525356) (lf 8707628904894762926116) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3691241495) (lf 1080958479508570156) (lf 3691241495) (lf 3691241495)) (node (lf 864792845495894168) (lf 100066161770526) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 679959) (lf 1080980466855444564) (lf 679959) (lf 679959)) (node (lf 66528306077785) (lf 16375513148) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1288063580368977934) (lf 112163273244748) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 140750441873568) (lf 7822257249148155150376) (lf 140750441873568) (lf 140750441873568)) (node (lf 1826975) (lf 101164197019656) (lf 1826975) (lf 1826975)) (lf 3359007))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168319113) (lf 918813496874467344) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893197963) (lf 12483231802) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404841) (lf 8560226076996030562318) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7600770206283894702214) (lf 819738698689306648) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089973376418857106) (lf 8855274908481676066840) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912858316945) (lf 927843785873408058) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946281) (lf 1062939679261163556) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028832560988180) (lf 13423370312) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001260109995) (lf 819742001653530654) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023623) (lf 140752454975524) (lf 2023623) (lf 2023623)) (node (lf 2056379) (lf 129757942218856) (lf 2056379) (lf 2056379))) (node (node (lf 123708011454623) (lf 684626316250775568) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840344261) (lf 8265060171711282511912) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 7231979435594699227144) (lf 876647) (lf 876647)) (lf 3457321)))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 1335435) (lf 1335435)) (node (lf 10773096719422698307588) (lf 94567664025616) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512007) (lf 7822239236948668891180) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 1062939679260966924) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454313395251101828) (lf 3506545) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12550758539) (lf 711652312061558808) (lf 12550758539) (lf 12550758539)) (node (lf 114362968260804) (lf 123159127523406) (lf 114362968260804) (lf 114362968260804)) (node (lf 16846282987) (lf 13959954512) (lf 16846282987) (lf 16846282987))) (node (node (lf 3422724115) (lf 819744752982736926) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 8265069170114444247064) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855446076609906966672) (lf 8265096213702441074752) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1153054011731804368) (lf 114360618450986) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7969822190145161576596) (lf 927841584031490102) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341791) (lf 918821193455861790) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 1004407182856798264) (lf 14564270233) (lf 14564270233)) (node (lf 141303352131776) (lf 8560226100085774745656) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 116557896908816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485861384) (lf 7600977387255553949740) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 855785088431357964) (lf 1892455) (lf 1892455))) (node (node (lf 9887652990688889487364) (lf 3383707) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129753983303844) (lf 7822194189957278826520) (lf 129753983303844) (lf 129753983303844)) (node (lf 8191291231262545068174) (lf 7527136373262611120182) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726061) (lf 140750643003460) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295408787) (lf 11544059948) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023593) (lf 8855193846986918133790) (lf 66524816023593) (lf 66524816023593)) (node (lf 134704738771093) (lf 1080973869785677896) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662549) (lf 114361557975096) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550627475) (lf 918844288233209928) (lf 12550627475) (lf 12550627475)) (node (lf 1441187619047702584) (lf 112161460944936) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728715) (lf 882793497022201864) (lf 1728715) (lf 1728715)) (node (lf 3293455) (lf 1153049061109858372) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 7822284257551779889168) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 113261912113206) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 1098966279539032078) (lf 1908841) (lf 1908841))) (node (node (lf 9731956871) (lf 878304191582781456) (lf 9731956871) (lf 9731956871)) (node (lf 130854635749518) (lf 7379517368183718068248) (lf 130854635749518) (lf 130854635749518)) (node (lf 62127843418185) (lf 8855301948771138011194) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211023) (lf 11006345252) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282175639) (lf 107213927415852) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399019) (lf 112160789856286) (lf 34638710399019) (lf 34638710399019)) (node (lf 12618104419557378146326) (lf 855758701561626632) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 13872496543863466033208) (lf 129755123646526) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8191075032088930599054) (lf 123156242038880) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1614019) (lf 7379562412976084877352) (lf 1614019) (lf 1614019)) (node (lf 193520556802136) (lf 114358336749576) (lf 193520556802136) (lf 193520556802136)) (lf 3490079))) (node (node (node (lf 110510650499207) (lf 3178857) (lf 110510650499207) (lf 110510650499207)) (node (lf 828755251310133384) (lf 8855391997673941401616) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535388921925) (lf 116561118134336) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108474212521) (lf 9932603412) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44531361898505) (lf 878304192119652376) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855654) (lf 7600923333064909127704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353743) (lf 8855446063959214129210) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 1153029267752779812) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88520954929301) (lf 13826023502) (lf 88520954929301) (lf 88520954929301)) (node (lf 1126004372998013082) (lf 7600896314765679738910) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1777753) (lf 14966669354) (lf 1777753) (lf 1777753)) (node (lf 17249034477) (lf 134156257230956) (lf 17249034477) (lf 17249034477))) (node (node (lf 12953329809) (lf 6715326490739862650896) (lf 12953329809) (lf 12953329809)) (node (lf 125907571875973) (lf 8855392010868080934952) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 8560172030501967134728) (lf 1925349) (lf 1925349)) (lf 3162419))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 8855148803294062952464) (lf 123708011454609) (lf 123708011454609)) (node (lf 7822338331541218279556) (lf 105564659515436) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 9529573388) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454789) (lf 3178861) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 6198817661073102192664) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 113263120072776) (lf 51132458639373) (lf 51132458639373)) (node (lf 1049465172316979368) (lf 765702107344224292) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1225023080250834952) (lf 918841536568459288) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 101717107957927) (lf 7527172385566955733016) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912724066449) (lf 7822320312737077985344) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192107241) (lf 114360350015526) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715094462601) (lf 15033983072) (lf 101715094462601) (lf 101715094462601)) (node (lf 173726931304492) (lf 7527136360068471586846) (lf 173726931304492) (lf 173726931304492)) (node (lf 6510288969) (lf 1826876) (lf 6510288969) (lf 6510288969)) (node (lf 16779215084) (lf 140749434224690) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552453) (lf 7600833256674315042832) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 7527109346167288709164) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 140748897206284) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3375481) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 7600815246673852039192) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806735) (lf 14228062292) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722712141) (lf 2097312) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12013756563) (lf 918823944785068062) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 954846691940007960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1745107) (lf 7600977402648716738632) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 17181261866) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080595987) (lf 954870335869190202) (lf 2080595987) (lf 2080595987)) (node (lf 12953575607) (lf 8855392005370522796062) (lf 12953575607) (lf 12953575607)) (node (lf 761883) (lf 140751649931332) (lf 761883) (lf 761883)) (node (lf 3260675) (lf 936856480001851452) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1006706695) (lf 1006706695)) (node (lf 100616656707719) (lf 7084369458605781860368) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147913) (lf 927836089292013612) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 17180360716) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 11476983951) (lf 102264782405656) (lf 11476983951) (lf 11476983951)) (node (lf 44535523156041) (lf 918834387595395126) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175177933) (lf 140753058922600) (lf 16175177933) (lf 16175177933))) (node (node (lf 954846693886673028) (lf 837764099630121004) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288719513) (lf 7379472335485979164702) (lf 106115288719513) (lf 106115288719513)) (node (lf 9002984002601856041108) (lf 1008918474770874444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974963) (lf 17181376568) (lf 974963) (lf 974963))) (node (node (lf 1310874) (lf 1080973874818842696) (lf 1310874) (lf 1310874)) (node (lf 141300197744825) (lf 11275272232) (lf 141300197744825) (lf 141300197744825)) (node (lf 2056347) (lf 8560027915313891016712) (lf 2056347) (lf 2056347)) (node (lf 3277077) (lf 1153052362060709992) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 8265042144118633463824) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302231115) (lf 105565599039546) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642313) (lf 107761669537806) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10671480971) (lf 89619862323216) (lf 10671480971) (lf 10671480971)) (node (lf 102816619585683) (lf 819738703118647320) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192777) (lf 8855337977568157040698) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194347) (lf 129753378816036) (lf 16175194347) (lf 16175194347))) (node (node (lf 12282159239) (lf 12482797626) (lf 12282159239) (lf 12282159239)) (node (lf 34638576115755) (lf 10604183582) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777815) (lf 1071979316391034894) (lf 1777815) (lf 1777815)) (node (lf 1007731) (lf 129755526299716) (lf 1007731) (lf 1007731))) (node (node (lf 10805829785) (lf 6346364587667236257808) (lf 10805829785) (lf 10805829785)) (node (lf 46734143692805) (lf 7527172394363048755240) (lf 46734143692805) (lf 46734143692805)) (node (lf 141302345441441) (lf 7010591485112017682440) (lf 141302345441441) (lf 141302345441441)) (lf 3260709)))) (node (node (node (node (lf 1335429) (lf 3195197) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 7084306408210998558736) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 116559775957036) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 90170691190796) (lf 1925315) (lf 1925315))) (node (node (lf 110512261111941) (lf 3285391) (lf 110512261111941) (lf 110512261111941)) (node (lf 90068884532266470469812234) (lf 6862900447727854010392) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100344827939109294114947084) (lf 13422755912) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 11409817642) (lf 7315742763) (lf 7315742763))) (node (node (lf 114909770817673) (lf 1080971123154092056) (lf 114909770817673) (lf 114909770817673)) (node (lf 105015777091735) (lf 8855337958876459368472) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353737) (lf 7822338327135587500096) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347177) (lf 8560118003799113007142) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094446217) (lf 1335416) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356244511) (lf 8855301933377975222302) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973286937) (lf 14161674320) (lf 5973286937) (lf 5973286937)) (node (lf 210014909087806) (lf 1098979471933276216) (lf 210014909087806) (lf 210014909087806)))) (node (node (node (lf 4630618117) (lf 3375433) (lf 4630618117) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 774698308798349328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166948361) (lf 8855274919476792344620) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 13153894412) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3473785) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 756688308335345688) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920481182758518798) (lf 7084387493895012302902) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13429734148749316948012) (lf 140749837697080) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 46730922074117) (lf 1080971123556745246) (lf 46730922074117) (lf 46730922074117)) (node (lf 1515577) (lf 92369580261406) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 8265069196502723313736) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 140748897353770) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302683) (lf 102262634995770) (lf 1302683) (lf 1302683)) (node (lf 105015911309471) (lf 1080950780041494558) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007691) (lf 9126903816) (lf 1007691) (lf 1007691)) (node (lf 3350935) (lf 140753058463804) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3424597) (lf 4764852231) (lf 4764852231)) (node (lf 15503646887) (lf 7379535378184181071888) (lf 15503646887) (lf 15503646887)) (node (lf 128107668906181) (lf 8855446056262632734764) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 1044949469739221004) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789794827) (lf 774708755769425936) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040419471) (lf 113259898847256) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412361) (lf 8265096208204882935862) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676909) (lf 8560036937906308562980) (lf 15906676909) (lf 15906676909))) (node (node (lf 3691192343) (lf 927836092177694764) (lf 3691192343) (lf 3691192343)) (node (lf 105565532897448) (lf 8264916051025648255006) (lf 105565532897448) (lf 105565532897448)) (node (lf 974937) (lf 1008919574282502222) (lf 974937) (lf 974937)) (node (lf 16577781943) (lf 15570108476) (lf 16577781943) (lf 16577781943))) (node (node (lf 1288046537603203086) (lf 1008918479804039244) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 140750441922744) (lf 7084387486198430908456) (lf 140750441922744) (lf 140750441922744)) (node (lf 6241820749) (lf 93467615510536) (lf 6241820749) (lf 6241820749)) (lf 3473689))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168335525) (lf 7822338300747308433424) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772262603) (lf 116560715481146) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487820840) (lf 17181032462) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 113810124955783) (lf 774708756306296856) (lf 113810124955783) (lf 113810124955783)) (node (lf 837769598262853778) (lf 7600896311467144855576) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858317001) (lf 8855355991966666555450) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040911055) (lf 7674674287159932289060) (lf 16040911055) (lf 16040911055))) (node (node (lf 31337759285257) (lf 12885450816) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911211163) (lf 7600878300367170224158) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827015) (lf 17181179987) (lf 1827015) (lf 1827015)) (node (lf 8255266875) (lf 130855843250256) (lf 8255266875) (lf 8255266875))) (node (node (lf 88521357598865) (lf 7379382255796850196496) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681115941660810297348) (lf 8855337967672552390696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564909216) (lf 936823494652952584) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 7822176171160722800656) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 6863008545114027376684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 765702099425329164) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261243017) (lf 3441009) (lf 110512261243017) (lf 110512261243017)) (node (lf 102815948431499) (lf 7822131139562495524888) (lf 102815948431499) (lf 102815948431499)) (node (lf 130305886871749) (lf 131955086458956) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 1310780) (lf 16846266603) (lf 16846266603))) (node (node (lf 936836693155233928) (lf 10940039198) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 105015642841255) (lf 8855355973274968883224) (lf 105015642841255) (lf 105015642841255)) (node (lf 8855446076609906966728) (lf 7822347334334842257472) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1153054011731837160) (lf 101166478721066) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 119309428072601) (lf 878304194132918326) (lf 119309428072601) (lf 119309428072601)) (node (lf 4362592287) (lf 7600977379558972555294) (lf 4362592287) (lf 4362592287)) (node (lf 14564368537) (lf 2097363) (lf 14564368537) (lf 14564368537)) (node (lf 17248952513) (lf 8707718987882426777656) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000343173) (lf 3490121) (lf 10000343173) (lf 10000343173)) (node (lf 10846928731713944436742) (lf 109960827043856) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135164195684672269221896) (lf 8265042159511796252716) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 15972810764) (lf 16443547845) (lf 16443547845))) (node (node (lf 42332338626571) (lf 3219847) (lf 42332338626571) (lf 42332338626571)) (node (lf 59927477723149) (lf 7379472332187444281368) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405666967695) (lf 7822257256844736544822) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873101) (lf 1044939577892864062) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1243039678253408260) (lf 13087604776) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 66524279136297) (lf 7527028273677414498334) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974726248130400632852) (lf 8855392028460266979400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675405039932162148) (lf 17181327410) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10671579283) (lf 954870336271843392) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 102265856147496) (lf 1581121) (lf 1581121)) (node (lf 1827019) (lf 7010402333927667777544) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 1153049060707205182) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 837748703581650960) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 105565330604086) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 828750301896310798) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956875) (lf 9664225296) (lf 9731956875) (lf 9731956875)) (node (lf 130854635782310) (lf 10201530392) (lf 130854635782310) (lf 130854635782310)) (node (lf 53331750412305) (lf 7527136375461634375738) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 1153014974101405732) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 94566053412899) (lf 10268893331) (lf 10268893331)) (node (lf 105565532782744) (lf 102265185058846) (lf 105565532782744) (lf 105565532782744)) (node (lf 974919) (lf 1080987063925211232) (lf 974919) (lf 974919)) (node (lf 66528306077753) (lf 2097212) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551816850382935736334) (lf 1008922877850550356) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 565315) (lf 8264979106917989695528) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 9127297032) (lf 1843297) (lf 1843297)) (lf 3408159))) (node (node (node (lf 79791760605864921497911300) (lf 3195235) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160357) (lf 7822347307946563190800) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772246155) (lf 109964048269376) (lf 15772246155) (lf 15772246155)) (node (lf 128108608430249) (lf 8781695092272004923406) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1187857) (lf 878301993096364056) (lf 1187857) (lf 1187857)) (node (lf 8929061901273685835922) (lf 837753101628162072) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573321) (lf 8265096210403906191418) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946257) (lf 140748494700580) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84628054252196339615170568) (lf 13691543628) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 855786745484361882) (lf 7084387480700872769566) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1630359) (lf 14966636582) (lf 1630359) (lf 1630359)) (node (lf 16846315707) (lf 130857453863016) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805780625) (lf 6198817656675055681552) (lf 10805780625) (lf 10805780625)) (node (lf 112713432342661) (lf 8855355982071061905448) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 7674701293364533772296) (lf 942183) (lf 942183)) (lf 3162411)))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 10773348923201055662114) (lf 6715389541134645952528) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15503843527) (lf 8264961094718503436332) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 140748494503948) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793297612932) (lf 3178869) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772115115) (lf 92369177608216) (lf 15772115115) (lf 15772115115)) (node (lf 129756332400842) (lf 131955220676686) (lf 129756332400842) (lf 129756332400842)) (node (lf 16040943819) (lf 15570567272) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 878301993499017246) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 8855364980474223640600) (lf 105015642742935) (lf 105015642742935)) (node (lf 8855446076609906933904) (lf 8855392024062220468288) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1153054011597586640) (lf 127554758180906) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7969822186296669536392) (lf 1008913531129298998) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228309023) (lf 7822347315643144585246) (lf 4228309023) (lf 4228309023)) (node (lf 1008925627771322520) (lf 1004417078461595704) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3162371) (lf 9002947957855609290808) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 123154966773776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614661) (lf 8855355984270085161004) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 936849882931986444) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797105876965343236) (lf 3408255) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15839109290) (lf 8264916047727113371672) (lf 15839109290) (lf 15839109290)) (node (lf 8781650092566125297806) (lf 7600923349557583544374) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307900154029) (lf 1044949473497514064) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10268876933) (lf 11543273516) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023577) (lf 756691606870229022) (lf 66524816023577) (lf 66524816023577)) (node (lf 134704470204565) (lf 8265069198701746569292) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 127555697705016) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550627467) (lf 927851487487967304) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028284) (lf 113260972589096) (lf 175926223028284) (lf 175926223028284)) (node (lf 2056403) (lf 140748226887688) (lf 2056403) (lf 2056403)) (node (lf 3375377) (lf 1153051260133146692) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 8855301925681393827856) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262138234951729288) (lf 116560447045686) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642343) (lf 90169483231246) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113809185431687) (lf 900827137522073616) (lf 113809185431687) (lf 113809185431687)) (node (lf 1466419) (lf 7527091320773662916632) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 864793391090106426) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449960527) (lf 104464611000356) (lf 7449960527) (lf 7449960527))) (node (node (lf 10671546515) (lf 12215148598) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399003) (lf 113260301500446) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777875) (lf 140751649439752) (lf 1777875) (lf 1777875)) (node (lf 113643491687329514818043960) (lf 134153170223166) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8191210140627843104918) (lf 123158389522528) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630403) (lf 7527136365566029725736) (lf 1630403) (lf 1630403)) (node (lf 193520556802128) (lf 127552476479496) (lf 193520556802128) (lf 193520556802128)) (lf 3522847))) (node (node (node (lf 92919001325703) (lf 3211625) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044936279962468516) (lf 954842293893496848) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551710789) (lf 123158187999296) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789159081) (lf 114359142055956) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 44531361882121) (lf 864780748853870616) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 7822284261949826400280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085573265) (lf 1008908579166224442) (lf 123709085573265) (lf 123709085573265)) (node (lf 1657386792662171752) (lf 8560226089090658467876) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 84122774184073) (lf 14228414548) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126002723126591642) (lf 7822257243650597011486) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288981) (lf 140752455024682) (lf 6510288981) (lf 6510288981)) (node (lf 16846332141) (lf 17181802604) (lf 16846332141) (lf 16846332141))) (node (node (lf 15100813457) (lf 6862900443329807499280) (lf 15100813457) (lf 15100813457)) (node (lf 125908377247941) (lf 1008898683561574440) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 1153029265873731592) (lf 1990885) (lf 1990885)) (lf 3195187))))))
set_option maxRecDepth 524288 in
private def p35641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211a8a4c6c7228f143424f514580e205e28a1c7450ed60e6c3c69141a1ce177289fc5150be144f63cc85eea277163489cc6670ec144ce2e881ed2265434e81090d2875306bc1d445d98b0e139c2ec51378a561722869c3ad06f60df417490d28d0b193c3425135a036071a899c16507663f72898c0e700450f461d383d0a25f1404260512d8aae10ea895c55902e544a60388172874b17541d24fe98b0e13a42ed43a5874a3fa2893c0e5201543ce40a881b117a21c43ea886f21e60742892d0cf0296448e43981d10fbf207c3ef51218a1617b288fc5c70f05200e4568802a23b05d488dc86b223322b43e65117827a008a88ac7750f05444e40a881b117a21c43ea886f03a244462d385dca16342c445d510f829e0e6488650f1a1e21f52886c58b0356442e87b81d0a17f136c2ed47dd8fba42fc1df51098a4e1512883c3f30a81441627a846d0939440e0aa90c4a203019c0bc50ff825605d287ec5270a8143ee438886ea13f1a54383909ea1f3048c17750f79fee05d2051c14b218902860508009014543d636b8702a1e715442ee50f1917a219a1d4c5d5075205940ef50ef8bba219c876c8bd0faa22ec85e40db82c6036a0dcc1b901aa0772875c1fb038943a643790bf90e2206a426d0bf1099439e43390e5917a22ea871c77521c31b1c3c250df8e960e543c650dd8256071286dc1bb0baa3fa41bd815f02ca0bca86cc8671fbd435e0a081c4a1ab1d2c1cf878ca1a70a7c30b50d1875e05947f450cf8b161772866c78d219722ec45e88150779432609f81390045431e20c8460a18b0e3c0d581d0a18710f4418c84d117220c2427c8ad109d4306291857f0a6e405c7ef50bf917222fa85ed00d03a142ee43887dca173019c08250b78eba42d64378871116142ce3ea90b1917a205223bc4770b91414e2e89052844300d411050af8b2a150a856c3f30a8542ae19f859102f142a632c86570af5420610a86592101049e3068611024e0bd2853c8b1214b21c43e850a38c521a0a069c0a901a542863158682a13f18a436a509d8a7e1d02111c20b044541f605885c88fcb41f43f247fb84321fea84dc691212d426602d857aa12f02a414650958f8e223c3f3509384321c9c179509184321cb4179508f8fd61f82112c20b044920463f288a510220e1a846c41b08c1422e09181c8a113192c30b50798dea41e2843c41d004542161eb853107dd087e105821ea10716542bd508180c6095280fc03f203d06f60df81bd00451ee645b87b8a0ff22f4453479f8f3e001a3d0c7a1000d41f6452881087e30f5c311853107e13f361098fcca0f7125c2e447fd916a1ff23e9c1790f631ec43e948a38b86127a3d5c739026a1eac45150798d1a18fc83c4231842608c283cc6ad0bf2221c45a8874846318bc11850778c6a41d61098230a0e7017c2bd440d87ba1032838c0630af5228644788a090f718e4116c21304591fee09190588fd722d43f547ef8426010431d82308f4b1924341468f8f4a1fba145c28b0d1e1fec3d7c5f90f5e21ea145c68f051541be34b86990b91094e30b802304a6185c011874f20db059c19547f98fda22dc3fc506b836a0dea119c213046541a61ee80410c76102244fc3dd008218ec20547c9913e1cea11cc20d04711eae3d587c8a0cf227c3fbc8b50fed1ffe3f688b70ffd41962b3832aa0c711c424f5061802a10740a3859d08c1417e80d81c8a0bb16542a2505b8f76208e4528822a0b31c9c17a422b842608aa82bc8a50fc9415635180b30541414e2c985eca0a3083c026823aa09f1efc826c8bd0fa9412e3248680a08f15743ec88ad10ad410e393874094d329a4823904309ba131c53d4a69a096410c53484cb14c5412e8258d2d099a34c2825c4e509b2349a824c219036206d417a504789d6137c2698d40a08b290c56b8071191d410e5368a7309a22982820c0490c8608ea5d9cbb30cd630ea81fc28304fa18bc340503d836640ee05985c8a0731d0c3b09037878240d645588ad10312cf659e8b35172a19a45c95033915e40c644d8834a05f17442cc85110bd92cfe5ad8b670cce2d9206dc0db20552cf68178b3f0cce2cf2817c66b0cda2eba345c7150d131a2c2fd8688a05b174429385930af540ae0d781dca053174c80150279e7e1bec7a050258d3a1bc2811c57b0b921ca43a850218ef21ddc30b4463836e07940dc802288bb118c2b1845ca03f0f7429f863708191a7e109863b04651a7634f869d0b9140762ce819ea03706c40d98022a03316740d0501790d2405645c884ca02706e405a501188ce1232807c475098540362ad878ca017174c20c846d09de12f2804c775200f0a441be50058ba213dc801c4190981400620c85d109ee12f27ffc7750f0d3ff6236849a9ff737246ea82611bbd3fe62c8814b067e07540bc8ff78faa22f43e54ff583561dac0e98ff38f1a0de63ee88711189068e3a786168333068c2b3819886ef0de42e38376836f057c0db81e49fe308a433e827e9fdf18ac3404fed8d761b3430b4feb8d7a1b3c30b4fe98376077a7f3c09708bd3f964c9898f0c2d3f8e2c883390eb93f861c98fd69fbf15fc2e585dc9fbb06bc0ef4fdb8b9a177c27084e315093f6656b8c83066231927ebc15503a13f562768fd38b1617827e8c5cd09c63f3e2c585d89f9b00f41194fcb82460bca7e4c20b0441) (ReplayFast.packedGroup 6 0x1642bd41ef82c2008a06ac1ef01a90a2e107828a9137002483044638baa118a448c59d23ed223e0d591c8911316048e148858b964302441c589228522060fc915490f30e747fa48778ba644ba110c627044121c61069096903f098c8204237841a08da171c21105c50b9610882e48477083411d423f841a08fa146c20f05190a261078288851f083c14743ed87ae0fb21f7c3d707dd14e629185388a6f148c29b45338a4614ca10ec20b0439202e40f880a8b6b21c42da482d90e220b241bc871106d1e8e45287a290bb22dc42e47a1916e1e82410c8b71041203e45b880e8fc722dc3f14875916e2222349c89b0d2520f644d883c8f83226c3e047f591361fd242ac8ad10a9218645688aa90b722e443048599172216241dc8b91075204e45e885a8f5b204c3d6486590262242431c8131101209e4098826882f219420b47bd90ca1ef23dac8650f691f1e44787c68bf322d42fc479f916a1e7a349c8850d25218644186928bf321d42fc485f90f217e242ec8770bf116d643185b490b7217c2da485990c216d22aec8590ab9215e42e855c90ab215c2ae482d90b61572415c8550ab9105e4158416905320a420b47ad905a105a003c7ad000d1e9e3d380068f471e8c00352218e86487e3b5917f835645fa90ec643047b083411e521b80360bd2883c595220d48660d781e702b2077a7f1c7451fc544862e89120a3971e548e5500389f2400a8afc20722bd43e610c90f8a15f149c857513d8ba244f21f8c03307e1426e107909a81b7175406d502b8baa40aa90bc6392085416610c9058a01f174c807440587ba1012205c3dd08151cbe295872e825314b4094422f842608ba12ac21504a917c62e885f08bdb17442f645eb8ba217aa2a4c5270a91150e29385428a8f149c2a3447987c211e2203c3dd080d10261ee8408897b174c25e442587be1092150c217054112fe2e984be8977174c25d44c18ba61302261c5d309850bd610c82f485ef086417b42f384320bca177c21905dd0bc610c82f09f9708647e541e38baa078a7eec5d51fb907762ea81dc83bf17540ef41e18baa0782418c599106145e61d79178875307ac1d45055842e41520dbc5d5036d485601190c92427055c0cd51c389be470a89fc5d103fe44fa908c1af241f05941d981e58baa0792906c41b0af5482e0e792098b6212aa903c41909f61182902c4670915480e00a8146a403162c0bc911b1f9d47fe2c587d31fbd47f6236849e8fa71f4c439510d829644328fdd1530eb947ce127865aa37b043c050518b8c0e1a0a437c5270e7e462a41fc145038510e63368438906b174c20c857a837317540dc4327875e059419348318ba2140c2f647d190e220fa3e6c83108691506867886f10d621c445688b10f9a46f221cc52700ea16441a091f30ab6155c0bc87cf0fa2226c4388835116210e43b183e30e6215028fcc89b0aae20d421d51bd8b220d0403a866d237947de2898093033615dc23051f5866e1d143ae51f38a4e16441a0866d23e21d842ac88af1162226c43888350fa210e40b883e30256150a8f8c591068201d433691ef82f2429c3b051ed89e2126a8f5c14b03a147a626791b4a16342c41e0507f825644223eac5510fa9210683f8840a3cf20541df51e58ee61dc430b51e38cd247863a18760a3bf171c3c34833915a20ca8eed11b02e1476636091d8a3b7163c0bc51bda37a05e28ecc6b50c2d400e3769002a2cf1dac8b345ef8ba21e542f751d78ec2229c45dc8bd11761e328eac5d10bdd474e85a8760a3a31dac1cd874b0f19473e1ce90efa1de47362a8854f1fe5472e2e881f3227d47262c4876b073a43ba8e3c337238b1d143b051c38cda01cc1f2843ca383467441750038baa03cc80145358a4614d20f8c5d50b3607c42f751bf80e6041a3eac3c1102a206445e88ad0faa22ac0e891bd8ab61d828ddc33d078146e6334866d187146de1f28fbca36b104421d51b38e0a46c645588ad112d46261cb8743067a052c8b7d18922dd1ea600388650f5146be0a581748a8b149c2a251ad8a26045a8d5c06f02f146a61cf8fd6a34f06648d2c19b02ba0d3a8d1c5770335468681887cea3231d8436e9191115d467e3448ec68f87207c3e1519d917a21020bdc6490de105c60bd855102e1466e3ca914ca333439444951978a0a128a8cad1191031441e2939106a15b149c856519387ee128a8c8c7031133226c44c518f8cd21d828c6c25b1ba9462e1fc85409ff73c241358ffaa31322f48c3c8150781461627c9028a3071b1c3c350b3871e052c1de90b3218946063b5917f873a3fca8b5c59122d545f68ae875ca2f701c40958172a2f317540b281bb03c945de3cb83cea2eb11b42e451738276008a8b8c357065545be3ea88bb03a245b62d9878ca2d705d4192d0a70eb90c8e1918579064944b6896875a9fe73fcc0e85169828205742cb819ca1a3175486851678e860e44866516583a2458e85983c0a2c3024c80c515f8ba21e6c89f515da02a22a28adc08500f2008a8acc79707a903562ea81af03ba036c06a810b2192066a82ec52720b9202645c8808a2af148c1f28532900322f44005155835e071a8a9d0e5114d214e45e88530ab943a687483c0a2a316cc86a45458b2e15128a7c7310eb945362e8850f0b3217aa40ec81f103943763e590dd02e9452e46188479136)) (q (ReplayFast.packedGroup 6 0x439498183c92459473e8e78fde945328a46084805900a200c85d917f91824542514cc0722fe31245148ab0a5ff06ac1ce876b21dd28a66038a2925fe303a991c7430eb94bfe99192fa928b052c095904d25421d0c4a292fea64b090413f53239faa21a480a85cb0a6e04ac433904d03d64c7c5a09321a5423012027c85d009e20a298fc1b503914c6e14180832567023c0114a29980e28a497d8c0f180e30549598c0703d62d02959c5cb0a463f54435911910d2405443390e5209a13b4398814b26322ec498183c9128224f43a192a110a6301420781b50eea0df41bd829f05d24c240ba817326024aca984c12b03914c0e3c1876526354c0633b867d0c2d4bfe429875b0cbe4c4c06480cd01964a363d68006945328a47ea91cf83d6473c60151ff848609f28e7c86721ca41348a88b40945328a498190d8a2ff31241e283cb183a2afc97f81eb169e052c8e7917f0e6247fc60f834517624c5c62851ffa39e45fc9468c2d036a1dd48f1c37b0f0a1c9c3188740a2ff44543c18c2d0eca45fa8e7c74318a1307619791cf0e62478c55e8a2903d63f545a6886710d6052c82690e5223205e48a8806f183a0d145d851e395623f7c435886123c60d145d887631829478e19793011829473e1e591cf157a28a40f591151faa2d346158867209a4a828e7c3cb0b96478c0f5911515121e0c55a8765239d478e7ef886b10c20f2c3c486a5065e4c7c1a28bb123fe478c98451ff9fbe21b444c84ed00de1c148ff866902964c4298fc5cb07964454982cc15180a220c6015303a1ca4134981915126094c7631886950c2d4c6e3a1878d07160f3a98cc06f0682480298bc06f0ec60d0445890a502f14c5682d83ec8ec70d043348762a55b033495684aca627073c0d281c8a62307ac5a9530f83d62d0a986c5b1091d4ace033816f25654c2e14f837ca54306ac950530983fa28ba983c3a7079d4c160fe8a1ea60707f40f589f898934c0c55e858b18914c0e2c2857f157d4c067ef886b10c21d743a28c02a5ff07f451552fd80de47fa514c1fd14514bee0fe8a1ca5f318cc20452f78cce16343a1846708221b742548845108e4b8446185ab0f154bd6212857aa5e7055494652f1819a495a922c533248a12428aec53322ba1d6a93ec845118249f2970c861106621543b0843b02920cbc97052ef905a22c2976c74b10aa2302975c3e309414ad695a81cea5d311c425052e7916243ec2ee52e590c21d72971c57508c14b8603381a0a5bf106425d52dd82b6066a8fbd1090a861cc41f191f6a5b716bc24752d990c220cc8fb52d7a1f6177a96ac1f701260662969c46710254b462b2857903354b3e2e2849ea59b03340e952cb8822425a964c5cb0afe136c1f29242a58f441423692c5881618cc24f52c383ca4b0607380ed0045471e33691c6a49713cc236924aa417104490552bfa5221e1a7fec4f31ff9473e0d591ce90ef1bb443b52bd812206620dcc1590372036c86452bb85d21cba87ac0c721ea130a95cc63b0819418e363850520c54ace9598534a56f211c43652b58ab212aa959c3e308bd4ac61cc81ab1fad48560ad9214a55f1b7425784ad0ab24ab62d881ce81ab056406a52ab80ae09fa931c07124c546063a19180916b0fcc45a52a98b861e1a953c84711861e42861c3e50b9e430c29a52a5819a21e28bed17d0a6d4a8e0959264a5430e748f5529f8952452c3c5529d829603340b9929ba232499a077c0ef20554a66232848aa52f143c2cc85eca52b06bc0efc1650766077a949c65d106610ea895c43d087614c489552658b1e1cc42a483e3087a499421b52918b861282947c2490e9e196a942c1b50eea4a12946c1ab24714a2e029809aa5031d0c940520b819a482a944c8470fb54a1e8f285c8a50b1e143c185c90c621a6436a52838ab61d72940c6dd0f1549fe7f6846f093549f6254927b8b5e1e2a93cc29d06f949de3e59275a09a43948a8d151235149ce2c985eaa4e3185c23986e5097549be3728616a4db1d0c3c5526ba1aa454c7f150a7a4b2429c8e25269806e026a933c7d9108a482a932c5590eae05e2931c58b0cce10f421d85590aae05cc298875aa4c31a94380525f8ed641fe3a1878c8d3b1cc483f44b98d3a12e423c51c58672471292ec4190979496e238849ca4b3053c19c8178a4af104425552558cde494e42e887ea4a300ec203524f8cce44b20f7c16703dd49360728116a22f046403d8087222d492e37684bea493405c299511788da441480d849f022a070c36180d9222e102a923c535202a21a42ee5245907a2142921c535202a21a42ed47cd8b9e1f322dac5b511611f361f287cd0a6949062da88c4a47f057c011523d8c6e102291dc46d097548e63b583991fe548de23384aaa46b06d40e252338bb6405c29b47a98f52217a918c0e5098148be12082dca45b0904195506d848e41b28fbd1f70eb547263988fe2a183218486091c907c61cc42a4522b84820a0a914c79f0f89489e35082a0a44b48940bc469f80821a7a912d1192385488e85a85e0a3ef155c21a51c98cce1d8a8e1c86b0bc1450e826912f90ce1782860c83310c2199c21a85570ec1425e23384a8a0c346742545041807e10227fac241064522f624a85c891731b7425448b78c5a101245ac41908b1151e04f80370076151a456c0370076150a455c167114b) (q (ReplayFast.packedGroup 6 0x436c1bd837d03c217243068727053a03cc8838478a75731249f1834b15a60d146308cab065e053c3a2859123a2230443091190eba05d49d5873102564174645513183d62d8a0afc15f279a3f740d781e1028a058c89853e3989228fc9fb83cb27ca4f8a9fcc39f1d314fde51f93f127954fd63ae93f3a2a61e2a9f8c34518c232ac3a283ab07462d8c9798c70a7df06dc9f781e508c6171421084bca7df15dc0b184bd27db11d401153eb898212fc2bb85c503c94fa62ca90aca7cf1a6423c53e5828a072a9f1c987130644d49f0c07b27a30374088455d8956211c2ae53c981ae03740115359836606c4043807b004548e62838118a21f07f408c485f8dea12b220bc69f0501012e2d4846708d2214c42f804b082d31261a5935924720d145628ad3221e4f2456393d11516312456852fb8ed622ea91cd359221e0d2c1a292fb27924f4491c53dd86c23a3a9ecc1bb03c14bee887834527b2319465393c927a231d46248b669faf4bec7eb53d9a21e4f449ec8b6127b20d1462f910f029e4f249108c6ea7b3443c1a285cb27b2443c9ee53df8842037c25e53dd8b96220c7ef8867209a43948a893c927a22d5a9edcb5d09922d7a9ecd3c927a231544478b54a7af187c7e4908f04754d7e3b5935ea7ab18343a0530f812a4c3a8bec74322f94f4e3cb90e0a7a307ac9e653cf8a2604620afc15f1fb94f360d781c4a79707f41e953c9a46a0f141e581b50eea478a9e3c291057d4f163698784a7871b4c25050b78bba1cc485b53c189924efe23384aca77b1cc48b553bb8d921e129acc20126b14ee616f93b78eea0dea9dac14f02962d529aac14f26a948fe0b1923e91731374233841111714ece07081e0a76313fc2f853af87460f4a0f1c3ab01c2078a977d2ef0ec14eb628585f0a75716440389258a75303cc0f053a780ce116a9d2d0e523a14e8e2088cf2a743183436a5369836211e42e44b4d969a075a9acd10f039549162e783e5248943de0aa90f71fad4a76208929ca0af415c3dd530f8cfe144c22e510fa6b20d2c0958345065e4c3c10081eb26d2443c91c539d8d920b0a9cad39507360e7c5ab5395a72a3152768ced1273a3c641588e20a73f1dc43a0539d854a0a9c7154ed19dba38641558ed0a737047c0b453998c0e1d02792cf551c720aac79252038012480a9bec03d26db18e4119530fa6da4554987879907a54dbe005801b028d4c3e1a5935902560d14197930f26d332ac9b48c7507364df29b4ccbb16ea0e749b7530f86964d641a29239068a4d64095834b065e443e887930f18aa2d541ce9368a61f16249cc8ac7029e4c3c0ba53998b96220a887cad118be2d848878c6ea72f0e74886523998e22d8c0d59238a72b0e745aa53898b124e2215ec6c90579442e0a5910aa72700fc20653918dba2bba9c7d1530ec14a76038929ca71b16942ee538b8f22439c2ed53898b06164459153878b9e14da222c455088a15ea9c2c64d0c9615ea9c1c7832703171c0e3537f828e06c40e3537d98ea2b5c8868b66a6eb4dd425e537b8b9614da9bcd37926ee16242c8858d16194de62bf85850b022c329bbcb270b16354a9bac2d309754dce31c8740a6e31dac9355369a6d231529b7ccbb16ea44345734c1d8c5630729b6c3c71d4d48e65b18c7119563184569814b0e8648e23f2c21f07131f941c4536b8e9622ee45d85daa6d32b148868b54a2fb172c8be5359836a4d640e35367a23a3f429b2c14f02e94d661a283c507964d629b1c1b5038d4d861f28534a6bf47ec3c6535d8eba42d685a85daa6b7164443091190ec2156c0ba5359836a44543ba837b26af1c9c7e5535582962dd2054c0a905114d4e27e85f0a6a3169c2d28ff2a69f0e8c803534d85220dfa9a5c2990c2d4d260a7916aa68f14242f85345883213e4230534389da177a9a0c0970692057480c533f8a0e044a99ec3fb028a42ba99dc4c10ac617aa997d32f08b14c8628486c71146438245dc8bb10cd43c68789302a6231b1c24d530fa23221ac7ef4c518016026a413c827000d313e0378104989702b40114c2b8106008a610c3a1079d30763148788928b301c1008944969f13f4376871c969b4a242574945928a301c0f58c21169a313c55f8b4f18a21e5c0a58743261e30725a6c1eb169a2af45608a891586172c3cb888f261e2ad25a6c1eb26222d346258c4d02961e5c987922118554c460f58c130f2e4c3c5a092fb26414c3e0da87750742478e8f19114a60b0e9c8bb4c21982207ac6108abd15124ce45594c21981e30842e59304a3570d048d54c2183d63084988930f16a21e5c7ef911510d61cc44308fe298431dd40da8c2126631e5c88a83a306f61c9c9984c2198424ce67ef9337a4ea219a99ac4f3097d4cce1d1837aa6633f2c0e4532f80761032996c3e10b914cae1a283cea6530f8c24e532790e61f0c08253038b96176a97dd0f11fbd251660382011289498e3989114928b30445588c07128a4bec6078fd510d644644198861181230542769262a45b01c433390a6a39f09340114c499fbe28a61cc81ab10ce41347eb4945980e28a462489451821307690f8c2c928b2ac460e8c15181e07ac8e792fb168213b47ef886b10c221a480a88670b96148c2b38565084e052c98c8bb126061cc429b8533025e04b41eb89450ace15941d0922ca60713b40a593191762) (ReplayFast.packedGroup 6 0x42d43b050ff84c63b2a86dc5890cd2474c2ee4da58c6a08b245ac59323a9217e325875083c716242ee40698696078c0348a8b107f07ac8aa455d895a0e962d185da83c74d2486d858b00d231241a2832f26aa078c1ee855d18ca257c5aa80db146222d42f0886710d6439488c83a5029220fa2aec1e307c60f749aa934921b6162c0348c49068a0cbc0a78da516ce245c87f89fb0aba21ac4308833238a217c1f98b5b167e143488b811916be019c20884cf086d217e0348da516ce4d2486d858b26aa078c0a7832f068a312487f89fb0aba21ac43091c50cba21a441d8867233a0f8c5ae85cd221e2d6c9fc8095240e2d7c9ed8467091604640888513018e217c5b2510fa692436c6d2806916ba2d9c2c5935503c6053c1978345189243fc4fd855d10d621848e2911910ce43948ce9337084e136c59f910f025605dc033842910a616a408c81110a02031c2558b5ea21f01a491a90bfa3a22d5a2aec34500d24cdc9a490db1892470c2ae8b5d221e173485f93f88abb245c1ee840107e6070c5ad855d2035470e1a28069266e245c1ee934921b631240a2853b221e0fcc5ad91350abb01ec2ae510f96ba17342ed84db09c24f6c5ad910f16c944c633f9344907f44c40ba40db835e20fc06d513182564f326d2d35522a9078e9a490db00d231241a2832f03c6369487fcb67276a2d526d2cc492692436c0f19355065e43fc6d2856707563f7287fcc492692436c0f193550b160d141978c65116a1784433886b21ca44641d28567029243fc2a143a59fba0e941c5925f18a936960a7858b0a8643f4095873102ea44c488c93fb2385078e9aa806903c645544fd41e3989236942a1935506960d140f19155273601ec02d8110a7fb17342ed41e3868a3124034935527fa053c6d290fd0e62150c0a2812b2692436c2c5832f28021d147f188b121f642940bb806703c6246c48b91350aba2d6c91c930f16ba2d94a01c5cd09c2176aa00c993131e2d9c06dc0db226936969aa80691b4a45545b34da5868a312403493550ace4ff42ca934921b6162c197940113f628dc7ee81af074a0f1c0e28a33025647446d288c0a8031d140a78c490ace4d549a490db0b1601a49fc81e31236245c9f29135038e01ec0da8b570aba16869d288668abb044408c80c701be13145af85db082216842d1855c9b4b1d140a78861223247140bb84310852369442a53fda2aa2d529fcc59522aa2d6a45ac4c509da138c27484d718c6316c62c88b518b94d56034834526aa07ac5aa535580d24d549fbc1eb16cd4d569a490db00d23124197935503d64ed69e593b516b54f2e2c584e900e2178488d9258a76b053c2ca93b90d3a2d744358fd0a6ab0f2c1e2806903d64f2c4fd4827904e0fba929d2530ce14d4610a821305014cde5b3874516a942b601e80410a8501a69a490db00d242b4911c1550e8a16241cf935123534cdc2ee510f8cfe02549a250ada35201a40e6934921b631241a58345065e2b149da910f18b2488c8568c5aa447173419785890e864bfc2ee8c5510d64454430914ea21f4d2486d834b068a2b140e693b5235201a42c4922318b6443c3ec886b0bba17842d384e903a228c41c593caa21f0d2c1a28ac52692436c2c48c49065e44649d581790256019c0388a31221e1624262850d2182318a911d34921b60d2c1a28ac5039a4ed48d480690b120cbc2e684db0bba4804433886b00e2413488c8a31275604ac9e5838b078a47ac0d281c4a3534d2486d8069068a0cbc8d49355244631643a19138a4470d140e6834b26aa2b149da934921b601a4624832f215a488c62d50ad8b2a257c4b08589215a04ac9d5911910d64ff426285e0a44716540e693b50b1217342ee886b10c244649d5812b22121cc4991469d90c2446434e51398b12139c9119138a773165488390ad0e6204ac8984301841a08441805355878e0f2c9fc51a980d20d148d4879718c546a61e3832f0f2e05543a2839f100a4bcc17f8c73036a4ee2034c06923521e5c65651a980d20f2c9a490db06962b5c2c58345039a4d54632832f2352290c9fb8fd4a35301a41e5934921b60d2c56b858b068a07349aa8c6518920cbc8d485e127ef219c435904d22324ac40ba8c75025648d28d4c4c509aa139c2708ca1191e326420c8595012a0fcc22d406980d20f149a490db06962b5c1978345235231949fb93ff8256072a034d3cb00d14fde2c5839f21ed46a603481ab18ea0e8c9e54069a692436c1a58ad70b160d140e69355131a26446328c490a5e0cbc52193fb27ee4ffc8d485a70352069c2ed920110d601ac03491190f4e05d43e38134a7ff16542c587d9209a446443381751f9e04ac2e690ad19314fde56b81cd208a48042d393f6a7fb4cf42ca83f3215a496c09e80230106107422d53fb898a138c27684e909ae32646568c8f194222d633f859511694d261009348a7ef2d9c56b8c8f208a163c0bc87cb209a46a29f8c219042e0ddc4b253e38fb6211c9f187d8a3431644333807102f2468421e53e3819a104442a85a909554eae2c88174a6933124916c59322791a762c8869d1fc545462d784a88d3b1a740ba51318e8a4d2286dd3e327e20d14630834b15a632ac62493ab18e2436c1e591150e623f8c453904d21ca454489850db8eea16444c1852707a61e5c65493f9245a2d8c64585d50376)))) (q (q (ReplayFast.packedGroup 6 0xf644144c378c6e30da383c6490e0d502623a94088443082c11054c3a09a47aa921c57f0b96490aa60c5930a8552fe0fd941e840b166c102486f8b2a21baa5ec76b072241faa5dd119297320641e054b78dba45443c753ed898212fc21093eca96b1764273886d11321c12841c527210552ce29394b18b9212e605784b8a95f07fc81754ad80b2110c21254ab88ce50429fac76b27e952a674c83b91d294ece0f481af276546060fe90f1292a071c0d2883f123623cc4c9918112d1529e4d492f3133d52560fe947ca1e307f49b183dd1b9a184c300874103fa43c40e554938aca0ca2a3ec3a30799514e1ee83e10a1a1272878c60f003e43c415182a10c02004415182331da143c60fc860f003e43c4a5382a128a607e41f0861307be182436986c9038e16ec2e387830f3251f41e682cd0596130c08a81110126145a878c1f907ba37340088601046641d4a29834b01220f541e6811902220eac262871301ca1b4c3cc851722c205240e3838b034a261ca49949521e22762a49c92b292624caa53c2bb1281514e0088601057e0b0c83a834b0122514c1e651ed87ba0f848f654a58b2643f2a51c0e5097952861ee83df0c1218042cc851108b2116c04a8682a93f02ec922549d8cce39daa4dc8990df9523647e876b291952662e99478a92f1804309860f0c123f92a4ac38b1302524e2c485cb12d252463a192faa91f141c24e547d832251f2a46c9111216243c47e89070b1217342708743073a22ea73bc6dd019a39daa45c5c70f094ed62e693b4938b27144ed54898a2651c2a43c39d217952162ad81d0a90701bc90054818b8e07f40e2547f84360aa41598e1c86df0dbc2e4547d8a520f7c1a381810ea215eaa3dc3a707a53f9e2ce83dd07be19fc7f3547987c214a4a3bc1b528eb1dd42e452cd873a4b324e5c4f3262126fe4e584c909b626fa4e5c9cb099e26f2988c3dd07c24c426e6c5971b9951ce1f08529035e1722a38c3dd07be024c2ce845aa8df0f741f086c7094151b66e48ddf1dca096c78450f1a1e2074272ac0cd1ca94eae19f93aa81b3036423a84bca8d713fc0ff85f0988709041d6832a986f14fc2054a2b8ba61744515946b1886134c61b546b89ae13a461a4a2b8ba617445158a27099e288aa34c589282544962d285b32249519e0fc89449b2b361c6b982b31b292f2e599839f179547fe03d91fe8dcf1bac3738616a8cb1264834546384820ca2a30c2410769359e36e80cd1acd368632d86169aeb35946ba8da0a8bf086410b837e903f083440f545d8ba21e72a2dc057013151661c19166a8af085c150860f004551562e692fea8a70b2c088545185a209f2a27c2cb06fd51366b1944b9ae60ac46c3543f805a50fa6bac2b11ae951260d591eaa88f133c9fd54458c5e09e4a10c039045d4256098909528411fa603b87b58f6a1fa2a17c6050da9364e14a82931b2650bc12a54438c9e1c3c8515441805a0294a1fd0570449364e30482510045356e6b98d5b04d2364a8e7c293239d509e3c194270f0d32be1ce8cae9aef360c6b982591aed50f602b8254a877172c44751ef829647baa1ccd771ab6096c6b95437806e0272a1acd731b2609746bb518182964602979c74b25e550ce2138516a8630e5c1ca839116d1415e82b80bca85f006430b542d8b964bfa5bbc39f07362ddaa14c049285108f6024823c809b0134a14542b809a08eaa14c64504751afe35f8616a84f1b243ce53038afe4c0aa12c4d70bc1218e43187f2a847014c07a5421805a087217ec2fd1b05507e2cd91d485fb364c1338d7285f70bf42ad82faa83b09a46ea505b805e0fb482d80bea8371e5c7875419889a41a2a0bc1f9039550562cd82032241504e06684d72286074aa08c411099e12aa698c0f322f134b66988d2d099e3502a07c12506320bca693c4e11a4d34ae26584d11a55349e26a84e71a4d34c626484db1a6105fe02a817f1c215036374841f0975502e23684f30d860ffc24d540981d2404aa03c4530c5a00ec205540583f64a5a922c5812489500609080ab00454fee2c385e0a0f3186483c53f995f2441c57d51238a9a156489185daa5b3163433392d8a7eb135436e93f50f16153c2ab85db256e12a29fac8c3118a211c87d84a90a9a176a953c6dd11721d2c95351b98b2e02140a1819aa1ff38ac76e82b51ea13cb601d862d08a61022787c69b0c6a0ae436a4bed8cd2199c5f64ecf8e864fd26e6c1410a85371e6e68ef11d9e097c6e34dcd9e1e09641328dcc9e1f37ac12d8f0e9deb22644364ed7842e084c15d4ed5884e1a02769c6330c6e1e22722cbc50cce2eea6e4ce4504d209746e44e279c4e3d5a722d0ff1b85389e77682b11c75389677582b11c71388e7a78e3305623b9270dc6cd0f092ece5d891b91766314a708c037013d0a961528ed71c4e0ac479742a59c220aac1528e1e9c23384477b42a99c4a391471182a91c3539161578ed29c4b391477a82a71e59387670e82ab05623b5270ece25054a387210fc25d043d4ed62c484e126b91c1e38390a2938b277c33389c4a6ab062404c4f5d838217227a4cedf1eba0acc7a44f3186c23cc2919c57f24654d263e18872a1e315fc87850db866e436a99bc5cd21b5470e27885ea9c23391c1538f2e840b081489e4e0f9c220a947074ed3856a3b4a88bcc4906a5443e0348352a16b) (ReplayFast.packedGroup 6 0x55faac4d2211465561e0a5922118d1560626d84e3146d4d7e880935eaae7488462a535f9f96219c87285cd18b215045da80692aed44068808a8b22022d549af957303fa42bc1ee933d122e1e5cabc81c5226a0f4c2dd8167083a0c448415573a6be4174398931f290316242e689fb16ae138c7e887430ed622ec435838b10c255ca9afc5892b0a07f43cb94812b0255e43a183d30f062d5c197838b0e624d7aac2d5810f2e16242e689fb16ae138c7e887430ed622ec435838b10c24cac59783410eba1cc4ab8ccd10f054406ab881fd220255ee3cb947aa20355c42898ac503fa16240e281a5220155e60fe9158aae355e4abd905d0e621d0c2c485cd0bba21ac43095710eb9560e97f8ac6aaff052cabf557baaf255ecac085cd2b0555c61d39570a05313e48145583911e2b1aac0c3a1036a1e5cab787750f0a0dec36082e90e8155ee7e5886b2232219c872904d029655e4abd957f8e864a84aa5838b146646ac3cb932b176d55ee1d087432af655f6398956eaaf73f2c43588610b1255ca946c0c9251955e656285cd0b121774433904d263e4a8462a55778e8655dcaa5510182963f2c433886b209a44648f581cf0716031c1e68117065e440235cc6b90c2d41962b29064a5574aac04d5577871645daabac39d24bd473e1d383cc85b70b748e782daa29f0cbc8a755738eba55c61979176aadf1e5c88a54dd89f25372572cae5107e3202ab6d12308692b965728c80aad718cc9c955698282505a06cc41901b1559e1f28fb8a493136c1f292490bb5559625f84c308321482ab1c07124c955860fe81ca943328640388beeaabf0d045e2555da0d21522572cae516ca557465485cd25fe31caaaec1f926c5556e2cb8300aa930e9caaa4ae595ca2d92915c3452455551678793338f0e33462e381c895cb551457295452a921dd40da814b0e86551c6688339100a0e7c17f82df2665551e9118c62aa8b5514aa49546aab3052c0959312aaaf16440bc876100ce1974141555583fa0f32aa3d5472a8b551456a8ca91f9621ac88c85910eea06d41d0837b05d20b9c1be9555261246baaaac32f06822f144c5931b842e090414f829d26024c6aaa2d54516c9552e892878c9f9717348674b299f96424c2ff860d0daa1e1a572cb2924462b92aa2d5452a95554e1ce92faaa8b55149b15551a236433aaa7c6a52a9b1cc43c35545aa8a552eaa3954982964884639554796522bd42e6888eaa8b32340fe9544988715942b38c42aa8b16340da8ad5195229040a584db27f601c443591192a874c240b9554182825404a9fc8ad033554f619f8acaaa77052c90f52e18cce4b82a9cc6670cd22842a9bc1ff26c554d62cc84f7218d54ce75585e91f2954c61cb916f0aa240e23eac1ab071e1f54a96552388ce03340e79289095546ce8d98760aa37546c74a534da09a4394a9150f7836a1dd49a650d5829e05d487b87cb0b66439486a552f870642caa96c1ab071e4592a95cea10bd23db244ac893112a439441d878d25b7169496d55298e9e107c8165527827a05140115525836a0eb4804516f8e860e5c8b74c2ba602166427b841908b2118401d8c2aaa470e5c354d07f0b6647aa353c6a90d4e2172a90c391216252f2a8fce972a3b3d5c2f48f4caa373cf42f48f46aa330e3c0a594491fee42aaa8bc1030f7e545682690e503a616cc83f55138b220cfc3b0551189123d8a8f7c59123dd124627280bb0d56124438287d18fa22272a87c46708225352a86c24103de0a4c16a5007836a401aa85c1b3038d542615085fd0465541e1ef85290af554162e4852726dd4da600d852d26d14d463558700a427180c305868126a117662e685d88277165c09d9212a147428c314942eaa07540c7bc87111efd540e38a87131ee954066e68597247a0c0290ac567242953fe06e94fd849a53baa7dce390a62383296ac15b00c946962ce8093234a4b52926c501249953e61f2866d1f7953de0d98475016953d610c8215065153ce2b5852b05ea0ca2a49c15d29260682a78cf4b1eaa14c473e51a38ac6468aa77c41d00c953b61cb839116ad53ae230845b29d318b420654e7930e260c86454e58b3a066c0ce8097069d538e2ce8dcd028211340cd4a7989ca13842658a78a9c3148c2e78858a0c31b748c887030a9a418444951918e864642a6fc4dd0cce430aa6ec6ed25bd536e87294bca9b31d0ca6bc6dd0f22452c9df51b99b9a0c048dc923ca7b3057404883490341247e075900e923b247448f802290b7056c040819a8c8305040e5430182824422028c7430b061d7439983010606014417f436987624f62028c7430a46160c2e7882d0ec21d741ec864100a2186c3b5866904761fb442e86a70db211a442d836910b14f562fe93d4a4bb13ec92e50298dda40a2a6ac7430ed61b7494f54d38b3213dc2f654d18ac617b2a67c391072a2912a66d0e510a616ac83f41dd89fe17b42b18567097a17140ee54cb8b9e4d82a64c6690cce2a8aa63c1c70d92477aa62c1f721ad436e3a290daa04f409c79e517d8b1245f2990c795264146ae2c891aa837307a40dc47638b221d8a853c591214d430e2c090c28f9b16043e64b77872a2dda696cd271a5934ae26a8d2aa6ab00dc9aa541d84ce5072919c5cb2465087e30f821ea6ef4e249bb51c58b22471292cc59124b11eb61ec87ac9053)) (q (ReplayFast.packedGroup 6 0x73444786f30a4e11ec1a283a106f60c2c1848c2107960c6c4f98aab09ca19a47b98f791b323caa610d363071125461c481b503fa071a18dc74322d50a661db81cd111e00c41c494950636565cacf83a118421dd40da837b05d208641be813d028a261c4a882972b3a0a64367825292a328fc60886ab017638d43c08e38863711ec1db81cd111e1bcc01883890eea06d409e812b06360e8c1bd900716510c6e3ba83b7039a223c1d08c21200e1d0c8b58abf06361e047a24389806204ac1db81cd111e25446168389068a3a0c7528f61078a3a9a752c3cb078e3a621c4c03102560e24616d59f0e8645ac56941778b22052c0bb4389a60e0e9c1c48951006204f40a283b7039a223c1e68c2d057e0b0c10b8f5f0ff63fd4acc4c2dab861aac7be937d0ef630b21c4d307006211ec75286cf028a1df47c182b920ea0e9c1c44f8f883a420a1c4c3cd038209041c485730ae20caa7c1c0310f020edc0e6888f12a23a941d3813d028a0aec10b8f5f85263d7cacb8e831f313d7e120832305ea184c395906c9d4b4c1c0a295770efa1e046168ea49d8b17fc9d04c2d8a4e0704ae18ed1289a41542e4495192a2443c4a88031028a0edc0e6888f068a30b47c2822b18e20e7460886ab1e920f1c7bf4c2d868a07f409e814520ee30b415d8217074e0f4c3c08987226a037408882db00fa1c1c5f68ec4985b0d140fe8c2d03fa51ea616c3c70f023d7c7c1839d18593e0e0a29077038e3b440d98c1f8d360a824a8c031076e07344478f832a92567c0a289511f0a31c418d8c1e92a346040fe813d028a56ccacf8f45028a4df48ff89509f0b07f40e382c30b8e56643c34951a26a085c76889509f0707f41ea87812a92567c87c8f8f1f0631c45698c6106c649aa018d31f00613bce10c82e704a5307e55f9371183d38161ce839f197100c61db81cd111e00c4ab08e0503960f2c1e28f611d073a0c1ce8af29d07052c2c88e83262e3e8a741c39d14a93816034803087130b5ca5982d486371aac7a04031876e0734447847b2ac2072c018959706360e2470295970de60b0c3f790af0a421a248134e05ab2e0edc0e6888f0de6570c3558e0507923bca1c4d5970f023d1a18dd05d063500c623d956103960edc0e6888f00623a0c0e482c30b8e06c411382292aba1e1482c83c9071255740e481b120b206947c2874315a6530cad4859102961d7445388b1209a42940e7817901f238a27c2c213064656fc12390af07ba417a795c4450a413bce7cb839d18e13a0e018956103960edc0e6888f0de6570c3558e05079207242e381b10f0e41647a083899fea567a018c25708f655841db81cd111e3fbc0e485c7036200c43c0958b0a924174113803b063609f4120959e80630f3c3c1905900620ae4ae08f911e563e141b08c7080630f3c15183b72b823a0c7c88ef300620e2410e4fefab4211ec1db81cd111e1bcc36a869b2b863b44ad0847b0de61b5434c86950c0a08cc8568041267a158c2a485211fde1e0425d8c8b14f2199c7e155c3985a55fc55f55c1874e567aa61c1a50e86530aadfc6f30a421024813854304e615942b38328a98716443ae94c3114d56f6142827d0c9e3fbaac5c7812b42562aaddd1532275569637995a4ab732f0c334814b147e13948d5870511321f3aacac6690ec2565445855b78c524c92adac39d144156ce161950b04264f84011431b8de611ec290831aa25b163433384dd22590c6e18d8f9eab6300f40a355af8e86052c8f8516b829645aaad6c243050156ae06684aaab530e741cf8a44ab4f014c04c55a58cd23912acbd59715a5567eacf8ad29f8b09040b0c3230656058417a4a67849a0caa18dc4dd14cd0c6618d83190af53e8e1ce8bd69d0b15842e44e0588f63a147d18a3f15a613940b78fc51c0a148422690ae94cf139453355a384820b52ad0c6310c661522acfc33918c1566e2c1858d1a6955f620e8460a16f019c08b488fa16e488c44750d589924ff2447cad3216e0ce42c8888f02564352abbc635046543561cf90d4a16f223c572957d2aee2b14572888f2afa16242e6959f0e86566c19790b72add567609e814505860afc1148299052e5674a93559faaee560e2e69582aaef16240958fcb10ce21ac8729119235e0cbcabb506da0da008aabed57d15a55676129874d20d955f6572888f2b0a31843a1814b02565674abe916aab3b0cbcacdc7971841566631c9074ab2f0d045e15595a14a46baaaed05d2ab9564e9798af2a2ff1f648bf55918fb2563e88c91aaab1b1084261558ba0ba10242a45587ab0a2b4a11ac2352aad223e4478b63111e2b4c447931f2b0b052c9108c70aaff1d0ca9d55798ba61064841548185220b5a9afc74323e14c6605682dca20303c4011488f95ca223c9af8a8b05f244040a783390e8a17344fd84e31fa24c643cb886710d62cbc4008861223201a4aab83cf046a0e2c181535fa446223a880d10f2af1223e4478a8b111e2b94880935f03fa16242e68b5b09b61e5c91a83d32afe2d5a9afcb5526be2d6c4fd95811fa201c4ac2886b290220cc88c9264a6bf17341d08b5b0f2e15049958b2e911f4d7c44752aba5560a12447c5cd111e4c7c563557f871652429afcae522024d7cabf81fd1f96219c82685cd246a561cabc8541068a4a845db557f95ca4d7c7e5886b2232219c872904d263e) (q (ReplayFast.packedGroup 6 0x52c3d3d22118cd04c63d387c7026146de3a283330eb91f5633487d4a33f1d3437347ff88ce5382172c33f10c2446440191c51fc64eac85582ff06061c8c08e82e50ffe207a7bec5c5039120b6569882d006231fc67cc33f029616440da839719f13a0e3ba91150f0a1cfc36a4dab8e7e1b3c3c34d378296164467cc6a90f96338e98481748d53413487286a899b71d0c3ba86d70f222304430875d0e624454384878697d71cfc3608786905b31c44168031035631fc569833f029645925f4c76b248252f2553d01f0f0d26163c287830e7a3faa416c0310cc30e741cb8cda809f07bc7c740318062081402744698c12184c3a8950687a3180c305868086371804304868085c34e143404051836617040ae94f52a0e22ac864404f806207e49b18031154e050418d805103f21d0c70283d5065e0d2c6388bc303561dac83f88bf118223144048861100642ec7be83d1084e328c4c28c610a46160ca70815505fe47d43b0846708d220b40eb82e10e6a198402743d18e86566c3b0866d19150c6e028803103f20d1c1e84051806207e4028834717d248d409c831a97d300c4028834b065e0edc3cb8ae5178619a4553814118e2409c2c18ca280a300c40fc83cd074600c43cb83b715ca55a45f58be900a12fae553803103f2071c0d98beb00fe539a5f5c031154e07e40e381b319c640645f54ce382b6539a5f5c03103f2071c0d983cd17d24d8c553838b027e04e41db879715ca484ca53901b27c2008c90a82430342158c96a80c701e229e4a6c8c9c97d300c40fc91ce97ab542c8644aa7a82e00c2028cca317863184638833700a129962d7848c941b0cac191874d05e920ae04993ce806300c4741882b141a1e64100913d0b321bcc53294c9233d299662490ae94a70f9426e86670b0606ac3b5907f117e230446188c529c220cc44c90bb08ca10d4207855921ea075a506c82b040211ec506913d0f3216648cc90af065e31247f780a10296294c98b8dbf00e248845e84a538de61a242c895391f7a294c81383e5149d294e5328a530cce409a50ac6692321284602092b8941b52bc2c8882b0de6080423d8799215e27bc1e9946b065e31247f7838b0d12285429185cf141a2844334902718d128465e88a1117d1285637986890b2228546718beb14c719a48134a158cce36ac0a585910e86409c9d192ee941b199c8db49ef880e00fc0e549eb880e1014834803b0c5a0a12415c20108f620ac50a913d0f3242bc1e9857d0b320cbc6248fef071646644f58b25141a2c3a4f5c47b23324d4c0508aa713d627bc5758b0b14c62c224f7c66d00e6409c6ff83e515e127ae4f591e113dd2a9e5548aa1154e298e29185cf1421285623d915f295e2c945878799215e46646248a0d955a1a24a7c482b840211ec8578c491a6e44f43cc8fef0b320f4c050919907163124197882b26a633e2415c7430b2220ac98b8a0d0a46173c8ff8a4f14c628460d5876b08ce490483f4a0d94a64784532482b82962f54415921f1b7e01c45e8482b8a46284450a8a0d08ce10440d5876b29c220aa5eac14b243e2f5298bc06f1b7d49ae0388dbea3ff0f9403a8dfea3c702846df4d37a15e3124197847b22be52bc3cc8fef233233e63448591178a33e4a7c8c8c99f333e469b91e18cda409a8ccced3080943e609687a8a15f0804836c79907a9409e3a1876b073a475a741c0311d06561c7f7c1b50eea4d8c1e583c523c53e8e01e90749f331aac3824051873a1dac83f88c11006218446288bf02aa0142741cad31d06567cac38e830e861dd40da814b07460dec16f8c611f2320141cf82fe9ebf1d74453904d21ca45b48f54e839f22561c3ba81b51ebe00c41db81cd111e0e841be837b05d20b9c7419597130e328c51f85cf20124c6c4a28c8b0cce0f942484e83ab0e1dd401883b7039a223c0da83a106f60b9c1748f5f06fa3e44379847b147e139480489450d56360c79e94790a424c6c7414f91a8fa561a7c2c06f23dd3e0e22b86888dff466437f4f7d841e08441b54f5f80620edc0e6888f03fa0f341c5814b292a5524acf8c61194631c48e888bf11822314430880300a12afe01e957680630c2401887312b0e3ffcac381b5076e07344478abf0de600c4398847b039204f43ba911507960f241be837b1ebe4d3c5944f5f9e921a6c10b81451ebe1b54319829d21fa549c0f7856514cd3d7e174869b0d9e0a5c7794f4987ba51e42b090fc9e8b048c17a4abf957e00c4752c73127021e1a55fcea5221e1a9455f8ea5076e073444783451d052fb63a7874d1fd52afe9b18ea5221e4f94752832f00621cc41db81cd111e11ec1a28bed1f0a1e243c3822b078e1d94638839d1e922afc5d88591185b1d0c616907e97db0d149f2832f0d4a41dc7a293830d9e0aec1e38217130e44d412680dd05ba045408886d7098a01f42048bed21fa1bf42be889710c247827a2d3e50de6261c7a2913500260e9c12680dd05ba0b5434a82a09e8b180c30886d49d4b0f341d18ea49e574aac04182849d4b473c63892f318c13a0eadc8ad29c731dcc1504c2d8cd24e3a018c309006130869be9069294925460d982a08713164c884923d29810c26100922c853311344568408806300c409e838905320c2418dc775036a4d8c1e583c5222a424c1bd430992a20e243ba8299065e06d4018812b076e) (ReplayFast.packedGroup 6 0x51e40da877528be2a7c567915d0cee19f486948ed912a1d0c1cb8ad509ca54c48b783c10cc6197c0a8815502a6205440b90e52a2a20ec83f8791019216942d787690ece1bd42459317091e0f5c01789ed0f5223b4a9288f493db1d0c5758ebf13d923ee248884123362b2a44ad2210aaa2b442e78acb2002570a420c83523ea12442c684df1842210456381b50eea1d0c1cb8ad10b9e0f9456a86672b16421c39887870d4a1c1444e8895106e03e421e48f98cce54c2420cc2109be20d48fa84910f2a21041978333067a2aa427e88f9036a1dd488a88b30f0a1cc43528397157a567447d4abd872e2c6c55e80cd0176545a554c795084e11ec2f58ac723323ee41f28ae118862aa2420c79509be56e447c8775222a22cc3c287310d4a1d0c4208b1b11f7527c55d48f995e223ec47c8aef0e864bc2adcc79509be1634213847b09fa17ac2b18ac70eea46644598fb907ca2af41cb8cdb0176130406395169843137c2c6883523ea12440d58c212a4252f491088bf1182230c2aa8559202a20cc44c92ab164a199c382843508fe12145f452ab8b1a173c1f285330eae10d2610c4df0922570c3ca84fd1ee520d641a8c2123ea12445658acf23361d0c1cb959f15a927b657a959f15dd20d661085930a4e47d424885d113da2b2c47888f3158e4cf443783971d7e06d43ba88150b920f0423a8333158a07bc41a49ed8b26149c56588f111e621bc3a1887924424bcc063814913da2b12610d1f509224aac24891f50f2a11ec21395c10a4e1744ae18ac7036a1dd42e488b30f0a072434c847915623084adc55c3959e4a963a192a4ab834cbc955c4df0a4e174423d8ad50cce0e5ca988333158a4aac563952526c60eb49428ab128d717a405d8e48a5571d0c2c694bd244223042ac886110664aac21a532f8f2a13f493952f18b9e160c29184cd08ce10441f292f11086211441d901510aa12349b0815102a602e405b8130a2bb106427b8599265e116431b946b0f0d40063a181ab073a1dac43c907f018e22fc800846510b1421e2c1915c94a70e7452949eda00220d641a874d210d22a6018882d115227b2ad4c68f0f7522a624888a92b5227a2adfc1ab17d156e60598ed0ab5352bc24895a92b722c243a1839709961b743c888c3108e425c2ac92212a6e2baaadcc49103fe4d8cad484dd159e543c56355b384820a02a51c65d24271cc43ad4ebf8e864394a8a8ebf0f2122a624888a913d122de0959360915354dc24895a903fe13fc2f68563242652bc45b838f29463ad49ba85c51151528ea5188b788f62bac578866709ba22daa51c1ab09ba2c2c29185cf17d21194a5155a9a7422b524f6c031105a124423d89ed295e07fc9d08af91606199c26e95a915fa484c27f88b715fd56a69d08b03295e2be426e950f2a6e2ba28b1c1ab071e458c0e955a18b3213dc2f5559f89ca0334a6b559d819a562ea8a884b0b9e160c9849360aa53169c2d281d306f241fa972c743297a487c460855125c9541ea8a8814a9eb075494493ce9083163497888410eb940de81b875ca9cf1a8c23c54c381961e7aa5cc833086922de1f288b6a42707fc90954b3909a14ca802d0052a6a42e606390b8a79f133425552f189be119c97852b98e8621e28fac491159133e62c99108892347d467c8490a48b166420c84f708b5421e23995290c2d34de0a5934d0f9634da71fc3df210d34de98493aa91671e549dd48a983fe071a214c42910a9225e19c8c5689231244a5791f5036a22a444b8341067222ca523c77506fa402414f86d49167052c5dc897112da315c4598775075a0df41bd829f053a0ba41738c2a916728d44248c7a912f22cc45484910b3252bc8fa81b5029611ec3ba8a3509ca1d0c4248c7b083213dc9e78897148e1cc43c386a528d64cbc32e8704948f4c248b5484989ca2122459c491267a149c45494af23ea06d42e8847b0eea51e4437945f0b9234dc1c5839f06fa0dec05986a308f213dc4598351148e13948048e3f234302ec60348b385d20b9c7798c2b06ad21260668848915312448cd8c808f9b173c33393610f9a40542ab88a9227512468fa81b502964684197834106722ee463b8c570e864914640866709ba54dc51a8071116631f42e783e50922549460348b38b22072409581730f9e1ec481888b3087a4aae95c875aa48b31dc3ba81b508f61e549d091150f0a28d439886a50d92137c60380bb248a31f40e4814524e6308438892aaa34347d40a594b92a6e52cc51a8c7d234231daa59d1f50eea06d4a5954b9a3ea1dd40da8c8118ee1e549d091150f0a28d439886a50d9252cc26f8c07293e31f2a59c47b0e860724095814522d61cc4a5292f90f0d47d6a4a91f4930b47944c254a7914e44eaa4ac33f029645baa3dc33f029654b2424c6dd277e212442387df1186073c2d9926ca65f13dc20c8599265e54d2a35c6330c5211629e7c59110c244643b081790cba019ca9a51a189ca46829d1c743295e07fc9d08cd50bda337427f913b19b2229c8ce88b8a3430f948d047b987ca137c75e85e51f711ece3dc87b2a7431e5489f538f83fe072a9b8c2e529713d7e19f85910e860e5c7af531789ca02ec355848e9d7f031c36b9004916f3aec45b8ebea3f347bc8fc87ce8aa7154c42c52ef90b21f5a95cc3e30e625292920c67f0e31484e27f9052a3eb))))) (q (q (q (ReplayFast.packedGroup 6 0x1e542c194d3268227046408a1517c2283c5318a4c97c31d0cacf839d18cd285666c8a6317c12706416813103f64d8a45bc4670cd2418241ec82d0262166c0fd85ed098a22dc19e8333138220f462c8a1509fe145462e92f718c5285645b8333067a270441e8c59105a04c40fd859b0bda52fc23d87950a36318c529936318a920f6416813103f6166c2f688b7067a0ccc4e084c5107a13fc9ec8515177e2f1497b8bba907b20b409881fb116e0cbc2cd815d0342019c0ce813f025617b419e833313821314a5f8795107a537c4b98975177601fc89a483d872e160c6468a4121861d5c41e49c1826220b40fd902f252e534c3a1839713824d045188c632b3e31724e0cbbf1416567c5e248b78b0620b4098859b03f617b426289c1142a144427f8515116e330c97b86670f9a409c095923518d9330e416813103f6166c2f68a150a2213fc2e78523190e119cadf953718d122de1cb87430b9e160c2918c8d18c6327c0aa8467082256fca668c73109622dc91a4a15938220b409894bf19861e5450a88f91b163162661c9c10b9e148c416813103f64a5ca698a1514ca28ec23395bf26c628ca532c3970e86567c8b7815518b928566c58c629383160c41681310b3607ec2f684c51382144427f93d90a2a2854ad28743072e409c3b088a721ca1e4436e936318d928562c18c8d193e2f141f28743082219b421a90330ec127062c1882d0262166c0fd85ed098a27045328a15146e199c3e69027025648d45194a158b3617b4262934129a6282c50a8a3a94cb2704416813103f6299447c952119474d8c6344a65826220b40fd934129a61d0c1cb959f2a6219a45df49c3872e36224e0c8f5148220b409888f502ba14bc2cd81fb08f6270464683e508fa2f141a4819d1d5a04fc20349c183f64d04a698bc5193e0e5c0669507237523d641681310f2a52fa428c467279d20d65e8866919cd1d662c185cf0a650c06a968c7082631d6418088f5106a20b442881310e62556cacd89c109be299419987571972333c1f28d34938333949798cc2826321443a180310eb2198418088f5106a20b40b5847b026229941978333138232e40a4921e8263566c4e192f3026220f466749c3ab36339441e8cf690a30c04416847b02ba299419789c1194623d44e184df14ca11ec416830102ba0cbc4e088510eae566c41a875907ca31c469ac743297a487c46085592971270e1808c8a938305048434851906a1d641808ebe907b137c3a185cf07ca14cc4258851107a41348729515206203e43c684370b6615640e84131ab361d0c4e08ce5138634d4a5e8879243e173c45f80cb0192054480a8533270e0fac0984ebfab3631c46518c8b297a173c1f294b294cb56743acc8350eb2545c75f483d90962144872883d14ca1e3275fc759106a362c6304759906a0e5c18088f500621d6419e8c8b1d7e137c3988757222a1dd43ce87870e1e1c4c1d68fb49cdf38ec6f280f91cdd3afe41a83970e8620b423d8bc319163afc2c68ca307ca173c299884b21eb4394a8a87911997031c36b8be9875a48ba3acc835072e0c04416847b191611f41d68bc31d7e0d244f58ca307ca3e4a23ec66d2a610c0641a8ccb0602545cace4301a5e256e43ac88350eae0cf43a1882d0b3a1cc41808ccb11ea31c46518bc3297a06ac43c85230b9e22a445f88c317d2033409590151132119464e85350832537423e90f5195156e6665959d906a562ea908c70a5e300c46658661106a4bc4a8b8d88a263025c89852f1906a20b466580310cc2362419e8c7117864bc4a5e88a9117e04ac0a09015270e328a6c4c74322de154481b4ccb836a20b441a80310eea517c6658731222a1e1c3ce86c11b123184a7ac3331b1705548b74d898b3a05744c38397075a434c6c48d8b241b1d3c9064ccb906a20b4665855125e2545c8b7549f819a119ca7a52f18b061544651814111522f0c19e916ea3c305040e44ccb906a332ca8b92f0999700c4665879d222a1dd43c28631105a167441a88f502ba47846548743072e22a4acf8141193a1d042e98419268b14ac3a6857aa3eb181c30990d2999720b42ce88f5106a47d43a18397293e025c33f93451996545c3ae4ccb90c2229c8bf9515019a332aa8bc33318c1527e978833d06662f32978c3970e8640da8fac82d23ea0504651882d23ea04ac2ce88f5106a4e1c42591e1072e025c33f9515268a033464e51f5906a20b445491e197861d0c1cb833d206d466e80f9114a197050498f50878b2e5404800c8ad033d3afe2cb81412a0222b45704c218c661012570c15d0692067a554c1f702824692420c59d03ee050499e885b1b9a0f7442048f5906a23d451f48fb867a0e0c86548f5905a11ec0fb88f511f616740498aa9027e328c29185cf157a327423395bf13d92af620c84fb29d52aa60fb81ca91f720b447a81f72b3623ec0958ca31916173c9b0884b21ca52f44f6d36318e123ee41681f711f60cbc19e92bd178523ee41681f7246a23d4acd8ca3191631c447d85230b9e409cadf80910cce119c654924d193923ee6458c7123c22f0a47ac1f70c8123b61d690069153057404b8349203922460fb91a50cfe224244ac3492579210680d94c4906b00c463f482d806220b4454883523ea124423d8841112a23ec4768333067a1d0c1cb8ad52b3e2b1c5658ac50ba2) (ReplayFast.packedGroup 6 0x136c955447da6c611f48d291b908fa035c5e68bf3258d46e65e1941500622ef25f9c4e717892f369b1847d17e64b148dc8bcca58b0ccc5da4bcdabba2f5c9798bcca3732fcc06b847d23724fec43390e5244652f45e451b997e6035c8d2847d072e57740e683b5258a46e47558433030e36ea5f9d363234a0574aee847d01ae2f0c5f992c7a7f6219c87294bd176d2fce21384cf09b62fcc8a4846d177d46e626295dd072e4b1432e858d084e136c3a18bf30d8e1c6436b8791118221843ae87310f0e170c8a44bf397a646e497f85cb17e54b162c691d7204e2f5a5fac03117e911f619e847d01ad475e3a191ad0ec2169497351ad8e86475a855c03d045510a619f814b0b1a1d0c9a683971fe6229c3e591eb0b561d8485584290fb1469608b83571d29458627a92c6822f0cf419f8a9e81af045c06b902f282a175c0188c84a1b7162486d50c38b3a050c86150db902a206c673d0e521f64b1206bd36301ad2aa60188c9494fb0ccc62c47d5838e1b4c96740d781ae00c408b8ce7012648e464a40d7822e339c06b87d5065e45840a492208fab035c1c781cd0faa0ed475c8eab0f3a0d3c28995368fab035c53e9341155250b43ea4aa9871e06ac04991ad018e57640e94891876a0e5c75c40d7a1b62244a448093235a035c06e896521911f565e087d5194929f62c48aa91082556c9a0873114fa257a86dd5e118de31cc2e58fdf10ce413486d934118aa3f840d281c6a1b725a44b28093234a2edc09f90db18aa53fc89a55e192ca2102673c0f72bc60ccc19e8c8b18d2316467395e0abc7045c6348c8b2bc2556c39892e4abc350b464451b98b2e05048dc81c30b8a4522aeec7950a2a17c208bd5dd022e40bc56555df80622c1a8fdc74323f652f2aeec117205e0e5c2eb8031190a142c08a8119018e019c7fc55db8cfe1e72180c73d2575045e9b1811715a60cfc0a58300822f4d8c08b55d5a4462b121dcc3b91d2d5716a93905c822f57147da85892baa06ac1c795d70bc257640e980c72bb613143ce811706ae3abc19e8a9eabb7144c08a55d98fbe231ca5e55d7a9b6219a08bc095022d57567da8ac6a9df091ca7755d3818e402aae8c6690e053ac6a548eb0ab9f01f4a7fc16729fd573610c821706ed572e16195c9807a5662ae3cc6b201631b29ffc33f0b124ffc43555c5959654f4ae293632b8e1f649ffd11927fe46baae3c14b218a31a2ae2c5890b222c3243bc0e510ed570e818886cab830cbc3b055bf8e861d6aadcc6cb0585502e2e9846d2816503481085c927be06f2acfc411098e10daacec05d04a9471e63b8bb9238e315a5f1c6670cda2f8aa9bc091023154c60e6888f192d451e2e29146aa5b17140e35507a7920442a68c7ef09415316200849ca9730fcc24e509980be426266bc14b2442335a3e6c4dd0f99471e2c691c6a96716449a690dca58b4e3483f521da58a127210fc21f211e48729e7c39302aa45929d1c50b20a54d862748436a09f413c082535d8a1a128a9adc4e9020d4bc63e590aaa5bb11b427a849ea59b04ac9ad52cb83564b32941c0c703a548de3138224a223100483050c387f6418645690ad00851f763ee81d0a067131c9654fb58b120e5c3a1814b269a449475fc86722223fca756c3f31b99362ea628597028237340d981b10802008c8ad92dc9b1315a42e44d3587e6165471f807d08b533ce27894d12475339e5dd8a372a7a165c9ec4ce589e217b2661c59b0bd932be64d80cd14792f860da85c8809f4cf4027952694fb46dc45388b1209a43ec8888fe094ef1b2c24f4a658b124d7250bc551250523d61998c5e907b0ccc416c33f158904c62649236806320b409881fb0c8222dc41e803118f922de23d882d0262166c0fd85ed107a22dc50b8a650c8223d464488f919492996416813103f611ec2cd85ed107a22dc50b88f5205e534c53b8dcd02824cf41ee81c510b6406c4c48a6511a929de416813103f6534c817847b0b3617b441e88b7142e23d46528a651479285e197833318be37340a08a171499294e1c7839318a929366e69501028200ec0cc4a17889a066245bc8f5107a20b4098859b03f617b4262847b02ba22dcaa08ca519121d0c2c6936318de52f490f88c10aaa156497048b7905a057447a883d0262166c0fd85ed098a40bca69934129c628545268a1714ee22dc53e4a4d91ea04c441681fb29a64d042cd85ed02ba538c41e8a15072e1d0c9b18ca52b3e54846794a15867a2f024e0c39f195d20f641e882d026207ec01889c111ea28546408c5718ee0e7c9b192a718ce294c63d4a15905a04c40fd94d3205e00c447a883d13821d0c51a8c8118ae31ec1cf959e938320f441681310b3607ec2f6803102ba2704197819d034204ac0338a150a2214545264a15905a04c40fd815d0b36270419781a100ce0674095883d006223d450a8be129be31da5f0c82d026207ec018812b107a173c2c18d0926c2212c87293632aea3372526cc7729be320250ac8f5105a04c40fd883d0062534c640936318f62f8451a49c1907a160c41681310b3607ec2f684c50062270428893d90a2a285409592352746293464049c1905a057441e85830262166c0fd85ed098a52fc0188795138228540959235033a0d246408c67149b409c334866717b928562c18c810f9a31da4e0c031026220b40fd94bf107a)) (q (ReplayFast.packedGroup 6 0x4a843ad865f0cc631bc4b1896707da148c9198c6b10a604bc096928d2ab10a2e0fe8d8102963f544359119235621b444c883310c2219c1d3904d09da07e42c487310e864a846378967176e25944b495890a461cd43998069048231ac42983232aae21246c187571f32191c0b9806704fa1c0c38295450db60a2c73d464792ce258c3988531025e04b4aac816f018e032c064912b05aa001c63495450f5a09fc13e864708ae3cb478855898e861cc48d58bb712ca25a403482410646555c3ab8d8326661c0c38286d70dba1a9416b82dd18da1e1c0758e389b0704ac901936f024605cc0118067007a09f26c0c14b2b11208638287571b023cf46c188bc87db413423d814b0a46172c919853310a604bcaac83ed019a032c410528d9092032c94655538cbe012c083510181d64402414d22114a120864108828a96b4ca40e453338da64cca994c5c509414c4636981c902564bac92152f782564ca429a52e7849e0b72970c0cd28214af640787eca49f01c4927526188da13bc93c849f0dae498295ad55902e54ab636882c30c76128293ec35d1e3949e623684ef25bd49361d3932a9f9f11b436987850f12127c2778fcea47301c408251c78d8e11b4279849e874b1f6c826884710ce0e9425551b58ba6503468c5161983a1c5a89bc5c3093e14147e7c5c70b864b9c0e44d0f89ae17342ed8867209a46746874d198c2e408489b4d138b4e176a687c4671a07033495a41cf839e4ab42d3919d10ce3f3a2aec7db209a211c433855c8fab1e143c186c10e811e9e7be849c8c0719a47cc40938b120d04aca40858f4e035c3ea8085282a31fa042cd130f4e343c03c808501261f5406b8d190c0602445f18427010a019c2c691611a0631f463d93032b8646d2301c4270a1a1b1c8a49311094611c42058603219134663d38d0f00f2021406b81c312da25c480d4d0f83961e9c06b813f027225b46874d138faa1e9c06b8dcd07ba25b46c54d0f92e2541a681c4e71a312af6120923c912b199ca5a40938faa56bc3d3809324711f563d380d7112a2af43ea858d238e3444687859b2bba17b42918d13098a13fc3a18d0d08221b74970927c8fab225406b87d5205e00c46814abd912a1e9c06b8abca38f225401851a7883e15ea55ec59718fe31e4aee902f20a6320463b84c509fe4bdc63d4895912a2af42eb87d5084e16243d380d718f231f462b84db0b9a148c96481550e8a176c095886710d6214c4308411238e31ec04892bd065e44ec9268c80912b2af42eb87d50f4e035c2c48c7918fa136c2e692c907ca176c095886b112a21844198bb90cda10d493c843c957b035c63c87a70bae1f54213858909b617342ed886b10c21d0c526914f2ab51f5606b87d501ae56bc63c85cd0f4e570455e91a701ae1d0c2c4923109c2554aaf0d36318cd469e04985132a6e16741a791a7034215dca75803f08b52af606b8c792b821e9c049859d02ba066c09f8abd0b9a162406b8c7b0e861324aa9d3632aa6319aae0c0d70f4e25b442055af81ae31da9fcc76b235949e603385572b820662909c1bd24f2008a896c4e12aa523fe47f890108f62be49fc927f0e6222443ae5033a4261e0a66cd22119b1332e2ee8867233a332c57e86ed01ca2fa2665d4ab199640ca75bc4db223220cc430812b1d6e05bc932912ca4ff141c04a910707e61cf422e867724fe4c02ac3c4dd11721b742338411108a4a7c2d58854aaa3488466a54b3848209f2a30c4e709c2340a68cc4cf1a314d36319840ca4632b94689503f836a517a5efcd0317be56bc57d4adba4462b6a763d1af223221ac47c8fdf1a1d1e9e06b8ac926c6052c06b87a696072c0cabf8cdc91232b241a08bb890cb52bc9a647d580623442330c4ff246111f63f5823a81af4d8c23e87d511220cccaa880312b0e505406b8427065e4af40a0813f22c232740488865039a52cc333879d0cc23b1c75c86dd28c23b24324903eab0f325462d859b27b155462eb88650f3a3a9aa7fcc73285a3292a63cc0314a7315452992c491234d8c448803108fa1f5443280d7039a52cca6394150f3a19847578eb906920ed2a63c6670b1a409c63554b3806232a4a0a8c96912311f43ea8865039a175c3ce8eaf06924d8c44854939fbe32929a6c50b038e171490e52e789424b1e01f8c36a34b091c03247d5a6c61f5247ccfcb00611f5643280d70b1a23e419f8ac715aa0e5caeb94bd116e231c0189587103a2b34962850b0faa2ac247cc86501ae469447c8ad4a34b469406b52c587060efa75bc4e70b1a4302594c12316513ad640d90fb27f522de27385e090cb11f443295dd01ae3ad445b83971d6d48f6141827d0cf608ca75bc0912a6e044426280c727f654544334865abba2194199833f065e035c2c68ad3158a0e5c75b8ac7075a3ac275bc7432bae21e42f080c7098a045275ac50d2a6d21969b1886499cf229c67388b09b774b2462d486588fa219406b81cd247a0ed41cb80911b76109c0e58141027e3adc21884331d663ad428684069d6f3ae475b87152a6d48f6432847d112a0d24048813f02720904a49828304fa416433d94c7046546e67da95d4a34b052c21481a5296521969b18864a217442c8d785a72aa12196aee9587072e3ed486d83bd158e4b941c18ab10e62531a3f9c8650fe522de45b8c9497e7150c91e9108979b) (q (ReplayFast.packedGroup 6 0x28c444781cd0bae0a2c10487690d8e222c8f08c5f0b964bfc62a488b872e16240d285c52826127c2798c5c8ed328c44478397039a175c14582090d8e1dd43c38731036a162498f812b028204e44428769212623d42f0837f06f6336c26b82cb11e233223b4c8670ed2032ca8a47698e861bcc433886910d641348729515202a218483f8791018e0334064875b0b6616943b486d70c7e1b8c0e8888b02a223c4664899b133a14cc29b80330f41223e91188498516315a192c6cb228d0a2e2eb81cd076e07e414586f3111e0c9442481f9159920a646284e9074343ec2f04325a4461d0c2eb81f9076e073414586f3111e07f42c4814b244225143cb8b29064a20a41d39177249a0cbc5e9806f235647bc3e591190cba439443585dd0bc21694262878b0dae1c72192c1fd0516175c0fc83b7039a1bcc447894514720a2c0fc89450f2e16242eb83b7039a1bcc44787432446052c9108b2907424cacab78731064a2ef2594ccb3141b06d43ba9330928b07f414587970d8e43843ba87890e62052c910922318aa28cc0a587430b122514192c341064a46aa4a2c14b244249345db49378cfe116247cc13d028a07bc50648f188da4cd2429c5d322e9212614587ad8f2e1b1c8708763a26e1e22361c46d29b91ade2e9846d09e650347fe86c30d6e3462145c1f905162b54145954703f20a2c0fe814b0e86488452087ad18e61dd41d081b506fa0a7c14e837b05ce0ba4a2f814b076e16242eb953113161d8c64684e923e20fb42f08bc5065e219c43582411886214c826919d10c21cc439f920b0eb6434c64f865d0e9e1bbc20f865a8f5b052c9108c730f5a557c65292fd17891eb67f7858904821dd41d081b506f6517c0a58ca513163f7c43591191b064c7a323c46d09de52e21f6c4e900e24892145c64705160fb236dc0cd255d0fb62c484ed0bc221b444c886b10c2219c87281f92baa23cc47887430db655d456381b507421dd41bd837d05d20b9ca92829d053e2ac41f68acb0cce1d6caa7870487db4cf443789351c7e07bc11983cb06160fb236dc7430b1213b42f0886d113221ac43081f915a2172c97f8ac72a4a1eb45588acb0cce1b6a3d6c1b507421dd41bd82e705d20df40fc8fef11e6549498d8ab1153e19a436dc75b1f321eb45664647851607e40fe89e887db35d4841428b829607f42c4828b07da180c2768fd510ce21ac4308833223223e40a585890e86488c91086a918aa257c62c838b036a1dd44a2864687db07f4145860302963f544338743244648843548c5518be0e2c0da877507da191e804837b16520722301d22314610a2e2c4814b05161b6c2768fd510d62184419911911f246ac0fe8849074206d42eb8d810c0614846428bbb2a4a0d1460486470d563db2301c74307420d649f881b502963a0c49b87750c060df41bd832f053a0a7c17482e712693a0e3a18345267a0e840da877510de549432382330f0e528c9924d8187420d649f88589029613b47ea886b10c220cc88c88f9235606d43a1894512ea2eec3ba834518860df41bd829d053e0ba417388530e7e094c200814520c125160da852702964cf42ca93e9220e0fcc095813d0e6205cc3ad80670cba117c2b78e3f08e251d247cc071249e4a8c0b94603836a1dd44378a47263e180c3c3489581421a24a36485385d2214c88446db851607f44248743074206d40a5858911aa23643ba837d06f60ba41739525053e0a7444a8a391d0623e41e5886b10c224d451b866723e21d6c50587310db524d6437933d04a5225617382e911b223542c48763146e199c45b84e723e20f644358a0b065e21844198c430eb647dc3988853828a43f41ff8ef28ec721bc99e8763065e094a424c14b1b020e9c91088530e86052c2c48d8124423f544359119235621b444c8861074e13b44b28969176e31ac1a282411092555c636893518d24cf444a875b0cba48ac033808302e6406c984489592d225943988757112a3e6460249359faa21ac88c85891d6e44a244ac241267a417409e8a0d03de03aca8648539faa21ac88c883310c213b42c491ab176e0d14120832310a6493c63493e90ff6441a429c731220e31a48bd95628ec74fa4883860382564ef21ecc5890cce22dc273886b259a4302145c14b0b120a2c0da83a10c0613b47ea886b10da21844199119113246ac3ba8fef06fa0dec17482e707b2214c39887ad0ec62f02429d24f13022f0498d8c8887b3052c276874307da0f64919882182564c7a1eccfd510ce148c2c4885307b2172c3ba886b223246ac436889910e61f0c434883b0e621cd439987870d4a07e47f784ed074206d41db85892a4a191c4a28bbd126a3e6405d9317112a554a1f6cfd510da2264435883310c221a480a886709da16243d6924f0eb6197c33183ec8f5b3fbc3ba81b50e621e1c35288208ec706d41d087750db71e1c323c77506fa3c3cadb8a468c070a2c1d081b503fa1dd47f7837d06f60ba41738603147a16247ef88d910d61d0c430875b0ec6199c505931b146d180e1d0877503f23fbc0fe87310f0e28f40da877506fa0deca2f8fdf10d621b43a191191132549450e864714723c3c52384e10c524c943018a0a8c8f2364174814b0b123fb4127931f0256360c0498a0a8517052c0fe85891b0213b47ea886710d221ac826901510c220cc145924f0e86) (ReplayFast.packedGroup 6 0x1dd43c387311a3224342ee8fdf0bc216943c688c110c21d6c32e8a3d080213a4644490d8d8e1dd43c38731072e1d0c2c4886710d24394a8a90150f22031c36b88f1263e04ac9bd8cae9137282c0668bbe880306d43ba945f0a0a418c98f8189113643221ffc76907ea05740fb88ff07fe1002484c4ed0bc110066e683e32ab61cc40a085970b12242420085e1116e13a45204401872e1d0c2c4886710d6413487288611066100483f875d0b660cbc0e8819f14821564033936092133ab42c489090bc228dc2768c8c92133ab40a0886721ca52f498f8c688803139c96c43ff87ea07dc47f87692ab61cf46e683e307ba18dc3988ead0282165c0ae85890e860e5c48485dd0bc2169c2d284c50f1a2304462886121761d740e9833d018e0ffc26784e914762354236940d24de23c21ffcdcd08020f74aad86371d5a05042cb852712e62eec1ff8cd50ba611b4a06901b250d24261cb87430b12219c435904d21ca5454430883320fe1e44063875d0b661b5c19781d111e2067c2ac806707fe10dc26784e914750ffe64380cd146d0fd647f828b0bae073410483f50f3a0ffc4848589121a2adc7ef88b716492ade1cb874310ce21a443590e5202a218483f94bd0f221d9436b8ab715ea1b7427a8aee956f16242eb8a17178a199c592490d872e1d0c2c4890d0bba3f7c2f085a70b4a2c9458584d50f1a2c6c462846d24ba42ec941490d872e1d0c2c4886710d24394a8a9015297a1e44063890d142e2bac57a900b2721285e98f911502561cc49bd490d964a2c2c36e900b163524267da88fe87ff0a2c2eb83f50f3a149c0e685d70516082447f87690b123ed43a18397142e17742f085a70b4a13143c688c52176074c0638909116e133c487890d163e174c882846d27be0ffc20084bd2036107c943490991fe0e5c3a1858905161da40e685d70412285c2ee85a50f1a230443085a71fe6178486d8fb512122adc3238ad509aa2b3a55bcb0f15d613549628b091f9e2ada50bc3971f6a16242eb886710d64134872886120fe52f42d9876503a2285c52fcbc50cce2b5250bcac7121344546ba87310a0e54f450b43f5839a175c145820911fe1da457e8a5f22921b1c2de85b708da143425185890bba16942d38fdf28a63ed43a1839712122c6c7f9907f288e05244628b0b21760fd40e980c7267e1144a0384430e32467c2bd4afd839a175c14582090a1a23fc433886b10c2452436385c321ca16243c387310e860e5c3c8875b0dae197438c4a5f839a175c14582090a1a29768a486c70b8a296e47a81c891ff162447f85e11fbe0a2c57e81f714b61b1c52f8ead1a11296e26284a3093e11b452d8a5d07e6296426b8d0494bb30dc52e4afd91fe0a2c2eb81cd0412336457e85890bc23f7c68f88b709aa341c8938d1695fb0a2c47f8cd90bae1e742c485e1098a1da46ba8afd116e2c0a6bac1b51ae92bf666c858911fe17841458d810c8e2bf426a8b029aeb07240a2813d11ea149c3ba911528be1cf429f853d093a496c2db83e1004607bc7f6874f084615ea66cc1cd0bae0a2c104858911fe17847ef8d7495fb2bf40a58cd89b032be40a595509aeb131436391490b8a072447a8c7c9a1329742768d1e94bf297c52c84ed1a1130de26b8d1697c71284251846d0a3d296e27484cf14b525b60ae834928c523fe1458a530eea25b421388ff10d621843b4828b0b12175c61b879d222a1e1439886d317c60d2498f8189157e56f261bc77512da109c47f81f710d24054433919d0516162436387870e624c7c0958141027e30dc9bd84a11ffa297468b846525c1346630086130e81335603f8ae097c72f8cadf4a5f89d2139c52f496d92da0a2c529c86721ca294a664c6c7232d126e3638505093532de295874094a755d4633496d836a1dd4a2f828b0ed2219c87288ff14a621ac43085890bae4c7c0c4813f027206344b681b50eea517c36387870e6231dc83185051c7e118432e95be92db1e7488a8e1b12d9294e6e683f3219655d466a48ff839a175c145820910d6218443390e50ed21624aba88ff084e319c98f877514a6143436384a3258e1e1a529cbc50cce320247fc86721ca55d43a1886b0bae294c3ce88ff18ce32ce0da8775222a386ca2f896da3ea1d0247fd11910c2162447f8cb3025646bc448896d12e249fc63b4cb3a7d24c7c66a4a5390d240542c4850d0d8e452425185c307c6294c3c387310a6631f2529c50d0d8e128c1f98a53188723d498f4bd3810240725e2c7430f3a40ca27ac0e509ea2ca623684be94a7219c8268cd525422be24cec6d30f0d266e7f18ac88ed3488c3b449458b120ccc1c9815522260f0247ac4a3093e14fc95447698ed207dc562828b1f6a315a424c14b27551da6518899b039a175c14582090ed2212409581410382318c2768c5f0da64c4491985c32a9921264cd86d3109207342eb828b04121da42c481c926664c7c2e293290e62127c1f184c50bc221a4435901518c6251429988f525ca32da4cdca3110921da42c4899b18c6072427681b50bc221cc40e94c693371da442481cd0bae0a2c10485890256050463184ed0bc221cc40e8c0314a61dd42eb8c5f24661cc43ce8782928b3734aad93e907c61cc496c8c588f8f1f1c41245338b9614ca447c46d1b12130a445c24325a91da6911888f0ed207dc7da8ac48ed3)))) (q (q (ReplayFast.packedGroup 6 0x2b3229bc253072e20843a1829f0742162429b81f70c061ad43d485cd2b02177497f88bb10d221ac6348c6f0b66405441987688f5331aca1687a88d6b05045774603a44605240ae95728a6f3ed4ac18828853f0e8414585d70eea0a7c4448253072e436c1e085890742094c14f81f70a6e432c35a85cd0bba219c826839721ca41fc2d981d102921d0c3c886d72a2a031c8c28869202a488c3ba832f067a226c04b867f203a04ac3018a15142e4dec29a873107c61e1c389845c8c07180c0668c5c9043162467346c1867a316c4548bbc853f1dd41d0828b0bae21bc4108253039a175c1458209128a14dc1d08513036a1dd4a2f85891f6a1d0c1cb829f0b9a177443390e52a2a1e4406386d7105a475c8dc865d11e61b0438c486f8a6e21bc12983a1053e16242e685dd10d6218443390e5128a06d43ba945f0e860e5ca8a8791018e1b5c41691b90eba1cc47a489ea905b24d44164829867e2b3229bc253074214dc0fb882890431e7488a87850c622082414c1b523c2291c4148a538b1217342ee8873103a0e5c1e048298b1217342ee886b106621a480a883b10ce439419e83332b021d0c1cb951520fe1e4406385b30b5e1b5c8918829142a4aac5f48bba942b0e5c87287430f221b5ca8a80c717d22852414d5810b9a16243018c5918be0f944144a47836a478435ac6b5072e23c686d83c08d6b0cf41998c5b19262ef43a183971fbe43d4433453784a60e8414585890bae14dc35a88f10f3a4454398829f0b9a17744358861264523c61d082530a6e1ad414f88f10b1217342ee886b10c2219c0da877528be3ed43a1839719b654543ae80c70e6223cc3c386c18d8227ae1d692e721a51ad62c4833f2a7a2b441cb8acd09b61d0c2e58fdf07ca492445d886b0eae16cc419956c8a6f175c145877504a6162429b85cd0bba21ac43086b50f3a44543989323067e297ca9e46b584a614dc478877517d616242e685dd10d6218443390e5039a175c1458209036a517c1d08743072e54543c880c70dae24d43ae8731222a1e1c7a481c90d6a1c4c0a28113081243f42b1856506022c2c30b80570492384249acbe9022d23c68dc82528a6f0e84129829f9f6a2b32129c3a10516094c2c4853718f1094e14f83a10516175c3ba825311131e7488a87850c62432c410c7410e4e43dc762425385160a7c12983a121962bd42ce81b50eea517c1d6837b06fa0b9c174829d0faa4c7c0c4813f1c7e53ac38a8713154e117a129c775053e07dc1d0828b0b12432c63c85cd0bba219c434886b209a439441d901510661d0c129907f0b6607442ac8a3509c6208453287310f0e1a9436491a125b5208663b8bcd18f9094e14583a1053e432c0fb8c790e862bd42c485cd0bba21ac43081b50eea517c0e6838b06f60df417382e90faa20843ae87610e6219743c386c90d6a1b043848c07053a22246d288f1263e51340c5947904a523c600480110c2e1d3c127865b05ba107c07a488986924c9455f931e90430a2c1d0829f219607dc63c85890b9a17744358833104231dc63e8a3511122ee2410c32f05160a7c57a931f031204fca928abc853f0e841458589053e2bf429bc5cd14a6177214fc5d705160e8414f879d0a6e0e2c55b83ad15b514de88a87750f0a18c40da8a46853f0a2c5648ab711e207342eb828b0412144c1d0858914de22441ab88210eea06d41c5837b0a6e0b9c1be814b28be162414f8fcb10d6218488c8179235e019c09589eb20ba197439895be853f1dd40da838b06f60ba4173837d28be26d414e829f126914de2c485371f9621ac88c8b1e94df06d43ba838b06fa0dec47881cd0bae0a2c104851328be0e842c4930f012a19fc53782e705d227ac57c882190423b1a57cc32f186e18ec14249eb8a4e4cf42ca84610ade40ec71f48f185160e844788afd0b9a4bfc63348f185160e843ba89eb0b12175c91894610bc221ac43088f118ed27ae14589eb15922ade892814b0b121d0c3548ebe94df162429b8fcb10d644645e249eb85160e842c489eb11222f7c2e685dd10d6446458f8ac893d707342eb828b04120e842c489eb15f62b6c57c85cd199527ae1458775074216245378fcb10d644645e28c89163e162419789eb18ee2adc63e4c898eea06d41c5837b05d2517c5f58b1f186f0e2c197897121a60904373874f0cea4a3c2bb832a978b225c58fc821235d29be1d0828b18f120a621b80f909191ea62c48ceb14de34a441494bc819f033c37087a88eb31d64aa7848a96171e1c5f586b50e121c3c6d04b038ca21d4206cc4fb01b12ade2e685d709b649241f287310f061e1c3ce87131ec519e633c8ab695fb335c57d4af5a446315a577d55b229e421a55bc6730c2d23fe199839307811da689192aa8a6f488c65e45299936135465244018a524cb21ffc2ab1e4d0fd62e58fdf10d24054410853687430ffc1fa81f711fe1da423d828b0bae10043ce8cb3072e16242eb94ff0742172c7ef92ff10ce21ac51990e52a2a2184066907f018e571c3b28c6911e3199c5e243a18b1231bc51e957509da0e84462440191fe0ffc1fa81f7080223c2486c189050523c63a1858911e2219c7ef85e118de28f427484d710f23224ae98c9a91e30e5c3a1858921ca545483f94bd0f22031c2d98a330dae504c4788c6c880323fc1fa81f707fe1b1c1cb87430b12) (ReplayFast.packedGroup 6 0x36262c485e09b07467487281dc9b03164419f875c9aeb07e41a3916883c306bc0f04d559aaa38d415890fe9aab0acc15a8e2a9a973b9c70c82b721fd34f685492f4907b0edc41e8fd89a671d2c1814d298eea1e12692c1af03d2071a68fc6e70e2d04ce91481329a2733443c24d0b8b9a138c2ef4d098b9a4b4a683c4e9247134161db808499d7443c1a841dd895e12b42ab927a81c7038c0ee47938f261e3446088c510aa42ec2d681d68f2716cc2d5904703ad12c643390e5297a21ac3a1814f072a0b920e9c1d503a615642ad85b10b6612c48a58792935f219c4d74ce78402475266fc1ed1fb9336e006800905e6181c12a4cd9857255da66ac3e51d3533360d5838f03a532261cb8c888687094c666834303f2310c7ef8cd4999b0d0c0fc886707ea094c66b8cde996706ac3b591cd0bc13226872904d191126be0ea81d30aa2344a2aec7db0aba211c2a684ae93570d0c0fc83f504a632cc4d58253068607e41fa8cb3073a06ac68d876b21de32f42e588671a96310c66d49ab873a26ac4d74cb399be33d461bc39709ae29fe36089af90ce30da4d5d04d2595226e0b58342911f450ca24486fa22e0d420eec1f303b912e62e284b88a6715fc299485b8e9a4aea406c5892b35201e2c094ca8f5b167442d47a9842a364a34ec3390d391c0e26c87028f430ce49dc479f89a64f8a372d3e522690e962c383a48d0b0fcc99e93e90b2a496c095813d1c7e4e9c0b946478aae1e4a1d2c4e9019a0e921c2c0c929850d0e2eb80f707ea094c323834310ce3f7c67d9377073a29fc61b91c71a950d0e32381cd0bae03dc10483b707ea094c82687ad06860e1465995d3111d0e1612983f5039a175c07b8209076e191c3d68343233a413457b8cfb19d633640a5858b0b9621a4236900b09de405406392f726250d0e826889b19ae03dc2eb937914fe21ac88c8af7135626bc67d8d010d0a1b940a583ed115201b409687a90192032c3d0879f100e20341a1838504ae19ac05086891be1191e1fa82530f5a33344338c4319ce191c6758cb30fbe231c6828b21165a0e7406684d70dba21ba682c58b1faa178426b8d5099d72bdc7ea8d0099cf34f47ea8b1099674b2c6594cd99a0233d427686da999b333466bc1ab21ca41343b59486999b094c1fa8c748f5b07342eb80f70f5a0822659d2a11641226e58892a119d1223e0d5839d03a51b9657b86850296162c0b9468599d201c457b43f584a61a140fb83f5148514de1cb86dd16990fd634281f90a6e0fd43ba81b50bae335c2e9885328f2149c35b8cb28a6f0fd429b868503f2094c0da877528be175c1cb8ccd0ba6214ca3c852b0d6e1e743c286ef1fd91ade236877528be1ada1fac68503f2094c44781b50eea517c2eb89bb07ea11b4429852719661ade36384f30dca1adc3c386372369223e34281f904a6223a444c1551111223e3ba81b519820fd493a885310ce149c7ef8d208a6f226c3ba868503f206d412985d7111e335c42985370a4e32ce3ce8cb299af1a141298cd71fbe310c1cb8cd899b73ab46994cd784a632844338397195d223e3ba81b5072e33342e9885319ae223a666cccd10ce3f7c6218cd9986e34cc7568d4a986f033426b8c370bc2169c2d1854d03a64a24ad54ccd995e49d4666489b8d0a07e4129889a99af294ca27837a91371dd40da85d707ea214c29b92790a4e1e746858d210b0e226a1facd1b019a135c66b886707ea41348ce92af1a49335e7ef93fb19ab34847568d0a87eb1dd436387870e62432c690857f07e92bf693a8afc874b10441d24ccb8d96128265ec39721d932be26b86c09913074c0ea85b32019310e27493fa986f135c2ef86c110cd2f7e3658505093d2f3636593c6978b1bbc2614b4da09a43943c787910b66521258fc397102a206c88990e521f64e348064b0b857e41dc15d4afd90ce177a57cc0210022051a57ac1232b612bbe88e8fd495b709141414abda23605ca553d37d157e1e1a53fcfdf0bc235542768a7e94df3b6c1e58eec94bf286c0388bf094a714b429582f2942f00e49b6486f8f1e1e442d9855b0aae2d32342c25315ae1a1450b85d710de0edc12988a90f3a319488a931f075a54949be8e4b1f4a30541588ef88d0b0e5c43742738c5e09cc3424a478f22155ca5b4a17839a175c43783b70412143412987750d8e4c7c62187870256329c50ac7311109225e3e59119209a21ac44b49358f9605e219ac06f0669247e87d90bb112f433c2d391ea90df21bc44b48a98b16052c1cf874b235244942d38ff2912f094c44b8ad691373f7c80b8a16912f07342eb820904a606d43ba858b02964f4c6568a4309da3f54433886b10da41348ce911911321b6c6509261208a550a444c74b1fe521be12981fd190520b696b88c480db01b40978172866b0cd40bc47a9829621ac88c8867209a4ad2372c7790dca14da360d19d209a033435ac1d503a6156490446038296075229bc5d308da13cc6c4923a8743225c564429faa4e4c7a129c29f04a60e841cb90db0a6e1ad40fb83c124460e5c3a18589067a180c36085cd0bba4bfc4338a3318aa25a44b28bb721ca545404b88a90f22031c06686d729de31b48648419123d1b0691186c118d6050497f87698b96324a29bc253072e20843a1829f0742162429b875d0e621ad40fb955b14a61ea235acfb52b06)) (q (ReplayFast.packedGroup 6 0x330e0a58591067e199c275807123f240ca172c74505c9263e3648d289307080c042498180e20cfc275866707822064419911912ff3a0c819469d829e1a721ddc567077510ee1cb8b4c82e7540420340c983f6330a036c585029601c40368105087605cc06480cb0cca43e20eec7df118e1f6c42380cd0dba077235ac8430fae1ad24bdc54f02f125ce19f952092cb1e5c9dd495f80e2134c08048d5a47e15ea2d7c1f701ad03860f3815920560354924813f027203844c389832581168e3b5878e837343cc98140e192f6168c2d784c509ae06e4070895f28e22362070c1e702b240ac07088d492bf47d492445afa492050409c813f03ce056481585af249204e409f81e702b240ac90c930310ce43941c592950762257c4b291d112d125962e5857f12e64b043b5896492f7492409c813f24ba079c0ac897b2055168e9248139027e49740f381592056168c4bdc97d12f64b022d1c4cf2492050409c813f03ce056481585a3260616be4c0897f2581168e90c81e702b240ac924813f0272031c433919d2822168c2d784cf0b0e0e2c4b9d29526d6257a0dcc97512e6079c26b81b9146d25de2c487430b5e168c45d44ad82b2079c1ddc0e1205503be2e590ee81d33ad41e040d583ce330c0ac902b24320eec07480d5095a13c416980ef193512b60f381af21ad035607483bb0b3605640f39541130225fc06a40e9877603a40f38cc302b240ac063921907164a5c41894d329c632946498f1119350eee0f383bb106212b44bb8f22895b079c0ac859b0776534c2569297040a03a481580c724320e2c4c789891e2225ea791c1e702b208142cd84ad131f079c0ac902b252a039c07690c929c912b62ea929508d10eee92e80e90b06079c2cd92190716056481582050bde0b4c0778c87193e31ec333929507623174636833327f103be2cd81e70bde08140748743198613140ac902b018e486407788c11186231c4018847103a12b436e84af0ab210441d88c7718d20e2c94a82cb18b229f479182ff06c20eea256c59b03ce17bc0ac902b035e26244c580e701da432487540ef8e860e2c83f87910ed61b741d88c7281d3079c66184c50b36056481580c724320e2c2f78cad01d220c4a698c991942119c36e8fed095a1d2c4238c65118643443c7876b18e903a62cd81e70bde32b44c78993198613140ac902b018e48641c58c8f01aa13c465086dd082212bc42388c30f1e1e443b5874b18ea434463240d583ce330c2cd80d50bde0564815851b01de03a48649248a4bb079c0ac80f3205549260f393cca4731b4c694523383761722918d19502e148ae1f18436a4531e642f841f583ea44f2912c4d324ad05b6932812b02e205cc3ab816ca4171cfc884520984a602128fbc07126b547d60ac8863027e04e496051ef84a648d28f1c0e106d1473690a81a0837306bc0dc81c29083362c4209500a0cf15d422d50518da64afa438d52d0941111e2bd844703410c8e10c8215064502a61b087230152419c39b45f58fd61fdc82885f510e1218e0f3902a8cdf08ec431866ea3730e5c0a5949ea3431d0c3c8519f8e863afa80cc2530061025e04b901881df056c0775197a3ba177283ed0550d3641f415051918a3a441c28f517b89b246421c0c219042e0e028bacb5b07ca2d828b6c52b05e9456e02b9436a29f320c63c914b80622d628a4d15b2a0d451e70980f91b714516218905aa28719ac53551358cd6323a895c0ab035e03d2894c215042e0b627c2c66906823e120cbc59b04064f620c2c197030a15ea893d19d21ca425c88ec5570f15446e27085dea22f0eac1e951138f364d1a887c3ab03d60f3287fc0f308f1285e0dd90fe92db09049928a17050512ce0ae896d268201fc17a86070a561cb42bd85c90966109287fc3b1201143d60f691d4a1e7360c43350ef8b124504a5e4b1f902a2c7c87990e521db153c8b650e182ca337a866c39121b64b127fec3b31ff943060ad8081203142d60a7833902e9421e3a1833f219932ce659906399ae219a758c17d023e051a754c8ad17e5342626493fd1a12219a1dcceb129520ee4754506187460a8236ac2a30da91eae391811d0f5538761ad94ed18cd095636584a280c3420412a80610af5385e009800b01310aa61548e1d056e0ab470b5047831e064c0e2445588aa1a22110c02b044201da81dc33126c940ce2c791449a6b141c99e93e907e6496c09e8d352a4d407607b807123c5405e1d593a890cb142c43281c70396171401f849c90cb4e8c432500b83d240aa7fec16501e63fce0d781e49b7b11ec29783e513de36f27f7c79526a53e463a58f909fdb132ca6b4fdd84b63c327cccdf308623eaa7a4c41b08bd3c4626594d89de71b746c147b58b9a3afa110c7b504413b1e3a193b49d7f162485a47fd8fde41d4317845e8bef138c05d8d0b05c74d24081423d8fd61ff411e85f705c50a2614487f90471007600f801d002607f43724961a0ee0afc115495f92c2257c9604e45ab4a39143368c8c9d6f3de437c8f72990b56046428a3894ef165c0a1953e85e31c9c17844f388da13cc53b4d8b83ee362a642c4e309d23212111c7e3044535566aa82cb0575355601e907705960afa6a5cd551a953a0e2a88559087535b698c82a082db163c2ac816d087535ae6b58d6d0b91386e2ea94729b4304fca0b4d93abae) (q (ReplayFast.packedGroup 6 0x4bcc93a90dd036a30c23d8c0d5084e31043d88c070f3222d462683e513de3af23d8cc4101aa1e4c561858f18460554aee8c5307260cc493a92a70f96311c0bc84ff01ca42da3c9d5dd18a6308c3c980d48f3f577406a85d70b1a02143cc820521f222d49d6879f02aa1d143d88ac11576561c55c47b18e8a0ce48f88eaf18922ec23cfc03118311e4e102859b282a301c2f68c41072e13fc9538c468cc3053c3a283332276229c872919d0b1a0e545a288cf299a1b5c5a5840f0cc112ce872919d2bba2d445a980d50b3617b446784ff1695035e02880d70b3617bc1028c0701aa12cc51789f9143e1d0c3cf8a2c8967166c2f684c50bde081460385d709662d0c6318c230fe200c460d84f1183112ce2cd85ef040a301c06a842709662d4c69e858d06660e5481c44b38b3617b42f78205180e03541cb84b325e64d8c61844b382aa175c2c687450f6212cc2788c45082203343c947b18e8a1e7e199913b206a23fa06bc0510f7a1ec45618a89156649843cf879901ae301a3cfc5d7158600c455c874501aa16342f884f126c62aec55a879f25611ec63de80d5084e163c038886316a62d0c0a79259214e1d143d88d3d0f2a3fbc6b788571695218e3de8ea701aa1e643ca8863180d1ef606a85d7145e27e44f387bd143e163419c894d0be21e643ca8c07145a10a41cb86671281253651783390e8a03542848a231459218e4318c631986308a431c14b24ea0cc4431494b90de20f475748cf8822134436e915124d91846079924a80db01c433384eb227622bc4589031214a25fa028c051156218444678955180e01b46828c1480db18444aa8c07072e233c4a780d50b1e01b45178a2d0cce10a419f89418b6646b2036c955180e252c30888cf129e03540369053292a4a1c278894c80db0e5c0a5936312821daca9d92a12442335c2ab87470e921f7c4ab895b18a6313441787bf0f96231c275806d0db21e3a4aac94b119e0354213861100a21e641d393ad26c6493475c901d2b69252e2eb894b0c21253e3ca8ea6929b49ec623494b982a00c460548cf8c2208044678c069283525461848cfa92a3052308c61103da2d02308d295168101460fd929516820144308468b84b23cfa308c1fb0b3617bc0fd80d5084e2ecc06494bf0d163a7a1e8c3110af501460fd815d0b3617441a4819d034204fc09c807f00a21dd4a3c83ad032f40fc90940518b3607ec0ae8349034201fc0ce813f032e17bc06a80c90ba2175c028874f184e0f44278894b20362574018894c87a344ac4a0901b12b2109c30883d112aa253c46786f12939309e0fd81c692972564018894a8967314c0188c3e80a305741a4819d0272068402884b2968f17a47ac4b458e860cfcadd91a0948f07fc0424a23a4ea529a468c43b21b123362cd879b19cd218e3e59032900b05544028d3290070e543c8d2750662461a349ccd723cd154e26c87f083bb43948ce86dd09b2291a0eac0c722f1035e199916e81ab075406b81dd180e4d8ca6994af280a20c406a80c9098a154c61f8a250fe230f22a9c0c9098a175c0188c530bae154c3f88c4683bb4d8c06484c529a652bc41885d70f22200c41f8b410d2607749658c27006230c2349c6931879200e2eb87bd110227e23f8c39703a51ef65128031145d1e462eb940518a630fc018888116a11a4e2eb8c47110200c45a540d581aa2d022a9ca25144228bc513803107223c444fc80c70a6f05644314303a9aa154c45f40d783aa035c1028c0681af07542cd80d70bde30e206bc1d501ae03545a340d7876e075406484c51876175c06b8031072e288c61984f1186a074e36e81dd019a074a0f0c0f306d107566048ab1250620c42cc927f180e175ca5794d30bda0754620833f2a424d8c61341d5980e0754623833f2a424d8c61441d5980e131406981d503c21d0c3a5869283ab052c066839703ba07520f0c303102a1b7429b88c3108e4efc06381e107820cfc198869396a64a5461141e187160e440f045378f161e443b5839526c6305c94a8b4486071b748ce90e50a6e360c8939097018e1dac2ab8791071607860f093631689034e5128a27145e00c43a186dd13f2034c8728d830f22031c1c581e081a71d0c603833f114e224ca898d8101a61dac9b18a2081a7198c32f86dd2ba227e43a1846711a22334936929f1182230c2ac84151006211c9df80c7205607840b2838b143e0c0c17f872301a61a9c3f6823a81a71b74233942b0fda1fc442e87bd01a61a4a943c33f18294a0e94b8c12a4a71cd43999252a4ff30242cc913ca37310448dc527b819a134c208814b253640ca937d0ad26d934f65a88b530cce2d1a657d0711a7926be1bf87270fa90e9606683a5195e26ba38ec71f263a1c728edc07523b5499601b8146866b053c19a415f83d60eac0af52619566055454451f98c0e1a1a6fec3e51bf947d60339518a1f3081c9d848578822215a879c59721f9421635290d0806700cc842508f85461a7a1f8c2a3007208aa09bc3f1006614c409b4eb5872e2cba748d08f285119be321866e9d1700ec97c4e879d6a0a9a530c48301fe2982153c2a71d0e0ac474842a785560a9c7454eb585463ad455f81ca9f9b18d47e6955c8f8f3a3c70982ab1d2d04de3e38136a1d7109c04d50d19d6a384a7f6c72d05e93c8e29880330f553ad675082af1d1d) (ReplayFast.packedGroup 6 0x267a1b4c0cd03f20d64309802105ea39541ad8e58867b056446683dd1b9a07840d581cd12fa007c00c839d067a03d418d9469019a0e743b588cd03f20f746e681ab06b2183c00f89d706d2273c43182a112a61b1c8428e5a86d3033423384cd29c21ad219ec159119a0f746e681e128a65224406898706d255d487385a88637238ca1d8a3c83e71e5c0f5911683c3246c41f8159a92e25c44be81e102b20334aec8ccc82b305640f99295123507ce0f9949712e207b40fd897311d507ce24d898683c3056424d833d292e07cc4b8897d0c1e18243cf831b0be224b447181e90de21e740f045f1a94244cc465431b87ba0f7c01885f10b32528447088310a0607ec22d91f51191056624d833d292e07cc4b8897d02b20c6c01885f129424bcc46d45f191c61fc44e7431b819a33348268815071e00c496288ff0635056624d949703e625c40088021003e00642f8891d133e16640ac897311ed17c619e898b12e207cca4b833d093617c4199866112f917c62f8892d2942232a3cfc8e52942276a2f8cd2511b116a69fe93031399126ea4b8971067a25f424d8d9309ae1354472449b92fa25c40f994970fe216a219ec97d12e207cca4b849b03e617c4a4b81f312e250147f38939067a54820acc5d502b211a22f8c9870a1f52bc287449b87ba0f842f88d9309ae132424d88e08ccf165487e45f1a8a616a62c495d721aa25e2287c3dd00220f7c00c859910ae143c4a043a587ba0f849e1431b87ba0f844cc93c3128507ce4b8897d03e60e942f8831b13be27242c385a9116d0c6e4b881f3074a199c18d4703925a00c44e7466792fa17c42c484d52bae17822f8c9c713c2276c2678d9286370e940f9831b138a183c30489db12fa1bc43ce86dd1f8d16a643390e50f61142628f921c874b0e94257ce1b03da4e021d2c5d703e625c44be83a5125e2784a5e8031118a274485d92a1121e505496588e4874b25c44be83a5139224cc20884d10f621b7446188c5108e42ec25788b9254203344ea8911282a23a21d2c60f03e61824378831b12e225f41d2892509a2199ca5e86dd2a1e230c7e089291132142c38188ca874b25c430781f30c121bc418d897d074a16343338a470a120cfc81345098cce25f400f801901ea142473b88c88a13199c0fd86dd1d850e962eb8031137a52f446188c5108e42ec9508903282a032446f84c50db507ce4b883a512ea4e843ca83dd07c207cc284849c83e725f40f994bf0822175c46489071222134c23394bd0062230c475884703da43d42558567018e40aa0f9c97d03e616a419f879f098e17c23cfc8e124f624a22f8c5d70be200c446545f1882220b448d45a9882227544748933098e20b20f9c58f12fa07b494a90f50be222d42b384c52056031c2d489d511d207cc4ec45a98b1e10444a584ab0b52119c3cf494b908e230ca5e43a592ea261c4a5897d0b0e4354433919d2956031c87285cd12e20e944a6894f23a226824a7d2ff1266059480543bd87060ef21d2c987129625f44b8858721aa219c8ce94ab21ca253406388e9074a474490889a0929b161caeb90d4929751bc4bc42558a1a09521d2c9df1266272426b838f0749250604c845a926f53049be94a48e07199c381486387ba0f84665485787ba0f7c2cc850f126d20b60d5814b2a451fc61ee83e1291d0aa6a3f82a88fb720b48e8454b8b9a119c26b81ab019a1ad4687854b10b11ef60088021003e006463188db123a136453f479f8f3e2662323c7df118e1f6c42386dd073a191c25747b187221e423cfc14f25da47423c8c76b0dba1e3a35cc33b2a5d07ce03881f2880317440da840087571dd41d543bb836a0ed21d5c5d5037610021b4c4c528e226fa178c58723d10b8e17185da83471b1435c40338c3610c401941618e4e0bc482c81610042068a0fac4650dae55920f9c41107ca119cacf91c1095507c63b5907f21ce078a0f0c6dd1d91038e36e912681af014460840d589aa1b740dc405181ae1e4402891cb182603540f983bb224103560f9874b01aa038c8e581f50f32301c0f8839503c107c619991e327660e2c0f841f583e60eec8ea41f18b1a44ec33388a7235a4674872876b119e30a20f0cc53188e4a9c62040d38cce46b2028c0d70f2201440f680e101aa1e64603879501a607840f88a2f145a0e545a286d70dba33cc51341e18f6203544f38ac3158216341ca866722f60782069c799180e1ec406a87950bae034c5618ac1157216341ca8667254e07868d68abb0ed603cc1b48ab481a7301c3d8858f03e228bc5168a25072a199c26e91ad01a61dac0f08a2083e34d8c3cf405180a2035c0f88c0703ea159c1d58cde8f27053c3c941f183da07c23cfc79f0e961ec40a7903300da1f2ca6d8c2e8f3f1ec4561814f072a1e7a3d8c33106662b0a0f8c8b503e2252a3c8c0511805035e06b82011682035c02881fb0f22301a172c2e510311e463c88c028f3f0f048ca90328f230e4c3c88ab08f2701c42c7833102f352ec0bc4661872a07748c344b38672053c3a283952a424dc206bc05101aa035caee879316a62d0c5a8858d0e8a1e7c5a487b10f32301c199866122762a2425988a68f630354a0f85f1151213fc0a7958716951e7eaee8b5116a603549d694150f322a243308c068f2703543cf8c2302aa1e4c561858f0f624eb43cc8c070662)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f7272bc3f3094539568f288b29c4b131c92b45478a4e22ac2a34e2182864442622c39518890e060dd83b107024b0a706c4c927824adc2ef4e0589aa32426d6c4bd02b1361e0ac93c89b07171ca134d7d87220e5c5c24d6f8b3a44c26b3c6c9278d1a4e1cb86928f5f1b7c37087ae8343056c03c81a09ac72de41f28b7a9a7b45d45ae4b9589e248ea335c66b08791afe36886be942b0f945ca471f825628521d5c6c50cf61c7a028c3ab00a1041603884d3020934d62af885291230e543c947d191221f4498b43038ed60c0a699c15b0341343e25d8cf98b8617141bd4ce799ae2e92665c55b10f1330e3cc9306988f16246234a2994522422659ccd710ce24242a8854f243d095612a87ef2b7132be261815898a714149204c4d89aa360a624cf5707963a5a623d0e91211291e1db8a46988b437c19890b086df09746e54321919e0dba18fc31f064232ba3c8c39d0f2124e685689392b325572181c30908ce0c0a177c5d505e60bbc529872d2465310610b8ed1057624f23a9c68b0ea600e483b4c3f89b64fea61ec3b10dda4faa61dc58b232d30e608b8fd8925f045c56b892f190530d67128f549867165c0c78ea8985f2f0c5dd84db17791d463928750984f17fc8fc4c23aaee4db43c44c1b8ac6159432d4c199c1a36bc0b78e2898271dd41bf43ff9eae0ffc71d4c119e3e38cc1558f4e97a73d2c71782ab1e352ece3cb81fd1d4d2d4e37382d696a30f7c1f084bb02b12d2e79c8e29056e3d025a4ce390f092d167028b7307362e025a1c0b1038d24962e78924963f07c45714ac38e36192438f4ac18ee21cf43c14abb90424c8a373c6ed02b21b9a55cc5c3281a4792559cd871ac60aac6be4aad953e2f0c5978ab7178d185630a874d155a008a175c2eb06592ab6175872e951300e4abb4a7f8b2e29ee34f926f21f929869c28686945f486c1504a2d836a0df2513c0711669289627693271fa9288e45a94bf028d287e2e393c494330ddc848837c93f31714a6849eb94322ab24f3c15b17a5099679f82651dc915062e6854093c313146c449db872a4daa4ecd4a5208233e24ebc4b70a35275630f82691f9127462fd942e939f1b4c4a749cd861e15ea4e5c4d51d8127269bb93890afe161459549c794d23b024a5c94b0d110d9e7d283671f0d271610a821705ad0d9e1b38f2e9383092419549bf883606121a2c3451f8926f627f8b5e9017202c43949a18a5a45b24cfd49902b1266e27891fc93330ec4961498b889a49421aac2f906a925fe162828292fb09fc3458bb092bb149c2b4855f269a308401d8460844b1894112495b8a56149c9b949578212569a4aac5c10a4e14b401c81470312071a118c2770461254eae481c8929f00ec9a646718c3e09743218670929b109c050494b8c5a116a4a1c18f24c925062e081c88fe7157c74242af8fe61b8a156c941055e38841568e2a855f0adc1578f18928338d479082ab1ea124e683495c921f924be19d8bc69253149c2e449258b02455a48ec4df2acd243e2168a60920f16f425d47f9a03232aa146c69105190dc634880a7051b50a43fc828c86df0dc41b749038e9a422247fd4fb1c5d23de09592c887df10c41f748e5872e2c7a471c38f196523862c491d687db163c1f648df8b2242d246dc6231e450a2e2c7828a911701fc44547f18fe234d242bc52d10ad0c063bb8300905b059c41644b98b7a12e2467c0b329cd1d668f6815887b7173c3ac40cf8dbe033a025c3db0095232e89489ea9193163492742dba2520b6a461d1b713351ade4e586b68db7136436d47cd8b061f3245cc58b26cd22de0048f2a912313949a848638b16442a42dc1551f21215e2b694f2908f161c45b48458b1646ba180c74d0601045e08b8890905b020ca77480d872e27023dec24f06551ec63bb885a8f3f09dcacc42639de2098c76647538ea63fec78187538ea637541318f3e8ea7098412f8dde8d171d4c3458edb04c23b923a9cecb1e06099c784468b84ba1a2a35ac4c914f508ae116822b0bfa002c150466184fa09fc04786808c1f15b42e445f19d463a8437a8e9e8937127c28f83f7094110962138424880317fc8c5428b89a64a720acc1590eea100414543ab8eea22ca145c28b02b20eaca4b849b02b20eaca4b850f84a64d8a24dc0110c0251e401889cf10c61b1c4a982331b290a2e145936302b10a2e28781590eea0a2c20089da8517183c30486f1051605644be86dd09365174a3c450f8756094ca4b428b8756525c14585f10c1e1824378850f0402276a287c1590a1e25f22f8c60f0c12056437883ab039a525c4be801f00321e64a3c828b03fa276c07a8d6711c516a62cc8ce68abb211446088ce8757246c1d581588a1f1b7424d41d389b2074a24dcdad28f10da61338dc2867b187492a415982b225a218dc5150191073e0a580cd09ae15740e7415982b2525a184c76b250107861cd88ba82b30cf4184831b03c205643cb803106d2004400c850f0402444c89f809b137a241c93588e086d3261c19ec30903c2056412987971d4d0c26184831b03c225f419e83692afe242a1b4c4d520c6362219ed57f121d0c260ac83091a3208043cc938286370564878833d07ba37340f081cd02b225f400f801901ea0da4102831b019a0d1c0fc83dd1b9a395c68c8e5d0ea621e21b4c20525e6073446d83690f7a) (ReplayFast.packedGroup 6 0x437698f8b0b007a0aea86cc14b217943560378100a19f2b945fb50bd8b9a138ca4150bb95ca2c5a85bce9f07963de2858c1b5216139167228bc7226a32b255ec58b02962af486748358cda20d285ac6950de142c63ba934ea14f177443390a719ae49d465d50a7970a42145ba50a589da2e6a84bc0d5174540e6078866a97cf57245f3819887d30fa439a8532911719fc22f466b8842222a223c0730cd51006344840110be111a7d3d53922853c6637a8f6e9aab35540884a2592524f5250cc06f14490a5e14b8a189c8f41a478c42e389c60b8a6d6ca5723a2292a071c4cb01c5349e266903893170e3c962400184ba000214cc299131520f66d693ee874320f41d044c79a4e131a706c52d1f4d00960128e468807059c8d242718e7e100a062c2710189232e65788ca85b732bc16d4345874e0d1230ac5cd1c19184e30986148ea7095c3a9509181e6056496047798ef24c2a844ced1183e352a16ad22f0482489c16a4403880615221dfc397077d23961cb88e4a10b45048e85079a5e6334a373c6e70e310efe1df88e5902a239482690e50b4e169485e50738682463a833c1a51fad022e10b8c4b08c5010e045804281a301c406842e38b9a02ec17148c989d601c443088332232034446450638922320a82dc5fb2731415e7b98f69090638ea81cc0cd0d821efc81c4ccb819a332ca4f50398176040a492c73112493f661cb89fa901b50c44064fad8e8601b204dc031190501562c988ad00aa026a7a4c29329ed06760ae83490339015602a805920591e460d58790979f28e401889fa87430e847ec4b3397ca02145994b6b8062324a4ebc9d70be124d60a5953b00de335c2a7893495d32ccc1ce8bce8c8f03fc71e41d78356191c0eb480d901a2daa548cae9073a2a42616cfad15392dde3b5839b1859034e2c680d281b303647a4437986f24a825b5cb7716d53eb61ce8af69bdf406451c49cd862227326f6cdb91d3610c474f4d3ba97a454c6c04d2d8e623602681c0ff1c0d2a066818a9080eb01d40378073162101d6535807513e927c64f889e293ab297c55747e9805209a421987e913a91a1e2138686862b37b46f7431386260c521f7c6b5150100ae01583ee898f34b469d8d45098e35327d3c1b10b912f865f0907c9bdf3eb46f784311f4d34ae8f2872f1fd5349e6938d2aa06b00e483a43bb835e0eea6d6c3df07c236b2628c01318a112d625a88ce92a3071c9b18950a06340c40e54e15854e3852818c1c9035e082222bc45723791ace76e8dd704d23d3a357c6af0be61aca7d4ccab06722b4a290c4270a4137c602a88a497cf00e4acc4077809201da552ca1317ce01c45524ded9be23ea42198dec9be310ac2168df082c308640b04fc58aca419a78fc0a501f23f120cacf1f1c55060e0ca81830af51fae10987ea91ab175446a502ba47e07920e7caaf039e2fea17bc3750e5a0bda062c03928b50136052804c8183010425040038182000c062501d81ea3f248394077804a01da2d4d4bf0b5202827e4c05b01e92a2627c81590cf121fe213851a8813109c204487d858a0f3a157c645055e50a2026c02501f2013205fc2a31512389a026c04d2b5202fa3f5c6390dcd1f8e0c78e108ce300a482b89d48477112c83440018c3e190c338887d10fe1fac3f1823b00023f2218ac3150af51ad635a8a729f8f02947e3500b89063fee98a80c49f8f03ec7e34fef854655da7f3c193031e072a7e3c42b0906187482d4fc58c3212248a24e47814a03e405e42b5856a391a742ce8516cd3f06316904103913ebea9e8c8e97ff2ffc5494f99884e146220bc095261e19fc20b4d2f9f323eba695cd2b1a5e137469f4bffabbe2c42513ca27152601cc5434a2780de289a5facbf517fd3e96662803119a53e6e4f9807316193e465418ec9806229c23eec1ab0fb928565ce8a151751358e6b18b7e9a072bec0188b0493e327d401889f0824f049c2e44cdd88ce340a507ccdd141e0e445bc8ec913fd283e5078a9099bb0e5c507839d15d12e3e66e8b8f07222e0a66ec397073a33727c3ca7507ca29aa421c1ab25dd1ffe58a8a9900622caa337c6190cdd12a623386dd099612a23c8c76b0ffe22fc3c844a990b2210c45f911d0951340e42c87d71086340a5eec2a3055a352c55387751c711ef63a787bc91130e7c4444a5988ca4baa507cbdd141e01d452c4bdd80e201bc5ee430389960c0a766d0211d990c9e3a682e9064d3d5614a82c093831d3c4e04f4983de55e2797c74506661d82795c3b51f353c8e3648ffe9e431d9c83c4f1f9bae03e473149998376266278cd2f9058524360c5890c989b1b746264f118666311a778c6bd1fd64c047a4409798d2025c5db4ee5848a2d4a3acc59307ba05643ac90fd0f02470a766d34b06f90b960a782e49d9301c40398aa0900b0e7c4024ec38d9644da75ccb5127d93abe1db892e9883084c6204c3d81e630f2710c79707a50fbe30e83ee93ab00a44ea44b98b2e38820b6c5b7097103462c6816c819f034406748f9864623e2223c59d088d36f62138dbc919313ac46446478ed6191a248c16b092116be1db85ae9d53451c7294e85867e2a2a72ec74f1cb939de71f84609cbb15d43a692709cb70ccc5aa49378d3e24da1c0d23f07010de61bc87909cb3174c3a791a69c4b119c7124caf87be0f8465747dd871e)) (q (ReplayFast.packedGroup 6 0x6c487391df0d9e3e8c15d81910f320f1c55481a502562ecc692832f076e0d4c0eb858b01264f9401b81110232031c07282c7098a11542ed886b223221141818ba9212e2eba181c4550696433c5988b3706062ce21a5cdc9233d024e35281c7036216ec0958d25065e051c1368bed2792013c088811505b6019c26286d70696024c867874306be2cf43da8b3686bf4e5c1ec8bd08697162c1a59397167a2e745d786fd1dea4ff21a5cb8519e2173455e426d80320f740ac866701ca1f8c08840938b161a940e381b10b7604ac6928bed2792013c08a82db098a1b5c3a1809304da1dac59e911284db211452887cf0cd2526a0ebc1c70b8216ec8ef82bb050e1a9476b950b1a4a0d7c5f6826d27ca00dc0888119018e03941638a9f0a2e13144e48dc928da11140a4834b153a30b45968af703ae2c821a5cac7204e2792136c35f036216ec0d281ef028e406c9e4804f049a044408a82db0a8e0cb426286d70afa0b7c1b590bb04da0d2a1b5cc2d16322bdc3b5836b10164ff2136c74304d9024e677883501263afc2e68b7a86bf5234475434ba9922a848138a8684db42ec33490f50df906460fe83471b4206440c084692291073e03481cf07520d4c44081ce83eb1c942bd41cf80d207d41a5826d039e2d8c1a581f504da073c4b287970d921e24761832f16ce1cc41af858b0eca1d0c3ae8ecf11621b5c87d89e10e350d7e54e8a9513c61d0c27185cd14c909b63cb8201116a55ec43741cf83ea25943cb86c90f123b0c1a590e704da55ec1e281cf06be3e446388cab22222f0a1afc6c90f120afc10b8ec30e621dc43b9876529160cbc5798b2b13e62c54485839d03560d7c39f91e51586347c58a8aab0cba2a2422b8fc1161a3e6c2c68df91aba37d43af848508fe16d21afcaf30356242c36487890e822c8c2fd8c1d0a46173c38e8717098a1bb466e8b1c839f07d413687970d921e2415f957b042e2594761834b21ce0cbc0e7873f04a60d7c0a5849b0a964a8482688671fa232622a5ccf1217a2f6a24dcfcf14ad0d7e3b2912706be24445578c2d13ea2c640d58ab909f2479427185cd162201d437491230b0e3fa438b929310d5073e0fa87970d921e2415f821712ca3b0c3b887650696439c19793731a321d042fd8c1d074e1c7438b8e21098a1b5c37682c904a6073ca36806706be052c90084558b9a1da21afd127185a2c844fa854b163109b61a5835283eb01a40fa41e1952a17340f0421b8da621c40e381cb0a7e477a0fac34b09361f4c0fa8201245a44f491487990b3211542d49199167a086c5138e02843727dc5048a03147a53e450041f58fa6126c1a5832f126a07d45d68bab15322e6459d87430cd2164403784e50ec246cc45786a50fea09b410d82c283eb0cbc24d87d3126a0d2c8738b2f065e0edc4f58b85173a2ebc54e8fdb0ed613842e690bd0b16286443385550ab6312406390e501c622ec1af878b174607d440949eb93d6297e5728b9a93d713b43348dbf13cb2a542e6919e926b28144fb8a09140e280c3a193368fa7126c1a590e7065e27943e98201245a44f491487990afa166422a85a9126a298c4f58a7314be2aba4f5cbfd13d62fda539d57f2992409a531d199065e43e45319111162e2c9458780730cda37f249ac32f126a2a845ec8bdb1f5a2f4249acbef106a42da3e9c9e509360d2c87387d314e62fd41a589e521ce126c3e98a73065e2ddc49a8b2a96ef0d2c4f290e709361f4c8948a7389360cbc1db8a7316ee32cc6004b77865e0edc5398cb3219d29ce5398cb3165a43646a44a7399662946abf90ba8fa70cbc1db8b81176e294468087d315ed29466778743222d126e5548201093527961a590e7065e2ddc2eb8201245a44f49148799155215f42cc84550b52466452889e51b7a3b240188a729d9327947d3902693cb2794abf8a1a9b7b2a1403a8dbc94a3295c0188a5096ef0d2c873832f076e126c7498a331f9e2ddc764957f13c93f3ea2a8a749d9316245314e939d922a0a5bbcae514e5126e3698aa907964f147e7910b0b86126a554c6d3038e44d40e54399a7ba3a4a1a5c1f906961e5c36489651c42522c3c482bf0ee2435c16691610e810d2e10283470696439c19783b7226e450c1cc8a2996c62aa4655439994521d0c88e8399176a445c5184a2996ce32b46598a4287331d0c2c4911d07322ddc5974399873228a45208a391f4b13848984b739f4a2dca764cec91409450e5c08b5718ea488c62a514199f615fc2e590a6a26f07e41a581c70da6505c89ad5cb23bd44c62e692fa9fef55840fe818f1aa9073e12981cf14352a360a591ab1fee07420f0c589152a2a343a184e303c144a688887fe979f2f3c52150a582824cf4852512795ee094c547433594aa32e493b833497df33ec03a8bee970333fc8938b808fa7052c2c5806f0fa63f52893c03119d944765728c969b7f3f5488b886b0ab6563a677cae519dd297e52f8dbe9b7b28f453a8a6b1f4e37f25f7cce91b7a33c24f5c9eb1b7a2fba852c7ad20353e2627190a48ebf1d0c3af483584ae20d2798cf311f11445e2c4866923a62422404c80906d5444e9f98760a2234a840a595909f0b1d0c7c24e47807e391a885c7892b320b0a87cc0751b7d43d68d887609fbb37947ee8eeca1e312641614297837e006c14b4bf597ea2cea873c29100d2) (q (ReplayFast.packedGroup 6 0x38746e94445888a3cd470e8f5a888b09a476f8e1d1db110f60a18597263e42b40059088880323945b343c5970e094c68a439b8b7647821b5c2ab1cf614c478d42d5811e0b521a2c58909aa31348974337856e3dfa049c59701250c8e317904a854f1a247228c2f1f8504561538e0f1c29024e0a19000811f023c5d98323022a023c04981fd1a4a0f342428a288647023c049820720d9045608a808f0126552208ac08f1a4a0c8c1a1808f012655242eb8323068a023c049918103fa5584692955527ca007409e8ed70716086ca93811502224f84262807d1c8a2ab419b83c4868b0c8c0478093230207f4ab095552a16071c76b92030362008c01b803d022251446aa434396ce31944548ad68683245c48d80228647023c0fe81c703623b5ca858093230236848a442879f52318210dc0e51b0d07861ee910502b105de36993c5143e072494887890ee23b4c84e408f81260784661817703d6023c655808f16ce024c0f083a7064605dc0fc90b1260a023c1db821b050e0d0c63a92ff196617346a442878296162c52b8a8525fe335c7e785cb0f96219c51e88470bc229ac2628684843727d45968cb315ed05869808285116e4aca047c08f16c605dc0f081f92162023c1d38093260a05847fa82df2b0a1ffc57986d30ed655d40d5839d057e22fc143880882c3565c0b0821b2afe33f210dc3412b2e05847c2957f17ad0586579839d1e75023e0bb825303c2024c9828b6506d6078410d8241073616240bb8253074e42c40499305121213b4433886b21ca20cc5ab891b0ed60c249368b5f0dae48bc16b80eb01e210045ae808f167e2d6c038846922ea10f2047c29504820e9c0498ff506463fc40b084450f0e2fb415c83452966023c30944458ee247943a7834486d70dac0bb440186461b4c93c82c317c6089c44f88f920bd086e1cd817703f2094c04981e1260a0edc545821b14be1b4c16187ef2652254c828421b8e861624484886b10c2086c597439b82ee0d7e12989fa868327cc502957f14a90c0e2cb87ef215a56648794235a15a0b0a0f0c17703d6078411a8b5483c305dc1008177046a4fdc0bb81eb06060784858823516c6024c1db834106be45dc3cb86c907161e2441091c886bf4f2c52f8b8317261e8444185cb174d0d067ea886721ca42fa181c177046a07ac4fd41e182ee0c0c8588235068207ac54c8a8f0b120e6c0f891d10ed6172c46281e1152e43ec3698c4312122a4c0e78a9a868307ac4f14235860605dc1af8235216208040e68cb9068255fc571423586be07341818177216208d41008340866b4bcc57b423582ee08040e68b450802564c2c88235151a06ac19a423586721d140aa809322fe4bcc4028861223208d45eb4401a5e629521afc1cd060605dc129835f14962b9c2c5889b198e173485890a686bf05dc18181cd21624bcc4549126860707e40bb41918b4a22220bbc093215e05dc0c8835f16c5086e2c89072832306440bb809322b2473c1af947d06062ebc4998b75170a168410d4303812645640bb8191239e0d7ca3e83cd090a3e241c58303080217345ae44018e86162497d8b69151e0ce474a4303812645643a185891f12100497d830316d11006ab48454878b1d0c2c48ebf0b4a46b210dc4ed12623f549818a9d1752086c222419182ee024c0c8835f215e28120c8c177012645648e7835f28fa0f3424289fd1412281c4ff838b14061d142c48fa482ef024c8e78093215e0f140c88cd302ee4bcc67f43c583220f1404991590802318c659947d197510061e28191039a49d497988671a1605dc8a0821b19e1064604990af039a126c0c88b730da6086c9b1938103961e1c4388ccf197204ac39883e30b0655d442685388323024c8ac849b18c60f14a8584ed0b121784433904d233a439465986db032205dc4cb8995196a2b642e983cd090a0e2ca8a8b4d20fe031c36b85b32aca07442e28149038a1004864866b179106463a181912a95126e0499223006205dc1e6848525e633b21e2c3c501264564520809309362a0c52588e711d222a44fa947d079a36b424288c514ea43ec27085d9260629ac1e38a3c89370734049874328fa0f342428e930b12488c5228a490b9a44b2242c6d3038e4e040e58787259e21c416182bf258e1134225897f2b910f163cc83c48803095c3348d6908023a7a23fd04f0c050dae0fc836a88d32d6c4648b6488c700c456f41918716064219ec33d086d115e097812d0f45111686b90a514990f1e85290d6878b024c1ea4341868233fa1a5c34b03910dae1298a8a86bf024c887434b8d964b3a1a0d07917590cde1a0833715890c0e9118b5685db210ca2442db810655f214bc297204206f4011837b05da3b32136c07f1a65075e0eb85770842118a0ebd00f0986171481541cf8a0a395a0c8c093079905dea3e809380d2073c0fe809307a63fdc1d383528127073cab080930f02572a049c799078e073c0fe8aa9038e06c42dd956102563b5ca858bb31a4a439c19791df0d9e3e8c15d819101262e045fa87ff0ed60d4c0eb93e504da2fb49e4804f02220b6c2a380670dae15f465587430f16230443091190ec205dc59e41d7828e272401b81110232031c07282c7098a37240eb8bad1aa6353c6ab87911a8d075e3a18761204e229c5d58ef31741024e0e7956103fa542c76b81c70b76) (ReplayFast.packedGroup 6 0xab60f084af130d07860f082ad11b107864c982fb03c243bc2e6897885f70ab41db899f132623749048d2512410ab64cf896913260ab439882fb067e16248fd42fb841a0f746e688f2855b08341ee8dcd11e608341ee85490256199c4c9833f12ea310c03891dc841b0ab410685d70616267c0ac82fb1376268c3a180312a7626d448084f101910bee156820d0bae267c0ac82fb136200c44d2949509e2032447e42fb855a08342eb8cd7102a262c00e83a513260afe0188978855b0bec0088021003e00641a0420d8616267c17d820d1266248c495892101de24b2106c30b133e08344db89a3285a26e2106c30b133e0e5c156820d074a007415f89a906fb0e0c34942bf933e238c4b4420d85f6083415f42ad82b20f841ef84c516a24dd4376879d1ec1083622a830b133e4bfc4d189a7041a234443386d7055a3222185c99f003e0044047801d0c0208cc84442fb9c36455466881e715f10b560d781ed038d0b063c08210857f1c0c4ef42ad818e32ba10dc2cf04230ab415f801c841b11542ef419d85820aa400e415f8436044206bc1f727ca2102068c1b507ea071a061c20d04220bea00ec15f01a2030c60780d7182a488c601801d180e23941cb8fb523762ac45d885970282067200ec0d702be30549118c030e86007450e80d10186303c6ba8ab1029655fc602923502560b548b588b907da1cc4605910718110b560af8c1501ae488c60180c3181e35d45588ab70716034419783cc81a30344222401d81a22d0406b82d5003a558216ad209182900760618c0f02822ac400e81fd180e057c1cb812b01ae4a1c431401d8186303c0a08ab102be007406b8ab71829057e0688b40803b03445a0838b02be0c2c0618c0f02820e5c1ce839f180e4d8c55a8c17029625240618c0f003a1b9416a95cf176230c49af8c2482bf034410c82171226057c1ce838b07010c2e068837d07160c2c10c821712260e741c0c377128d0df60618c0f027a05140af821a8617030c6078145027a086a0afc0c3181e050406880d711de244c55b895881a3349406881af0186303c55881e721ad034606880c3181e24f40f581af202e05640af40d181ae162c0618c0f180e30543a1830b07020e2c1c88395144225244a38c1702ca3ff47f98c2901da039c26b85e110d6218441991191b020344398837c87033054603833f11e2035a1bed5c518490c2e3ba903f133e06bc0618c0f07620df414e931f028a04f41c041b98b163114258938c81ab1624a4840c381864d8c06a40c38186079c222414d875a1ef486940c39562030c06b83a9180e300c2bf85cb0bba21cc40e83950651030e06180d581ae15fc2e585dd10ce43941d48c07180a52f460a40c3888a07a47fe80d5156245e406380d70afe172c2ee88730f8621ac88c883310ce46741d48c07181a302449f893b143a257c71284cf08225044038846b086e0f9c94380c3206630ec3dd814d08ad03565588c0d084e45e406380d701aa135c50e40d58752301c06b80d50afe172c2ee88730f8621ac43081b90dbe1b8449f893b182a28743a195131b020c2c12b9252888b035c5a0825318290ea629783b728ce0ea406b85cb25fe4d8c60243a9888a0ea45a044459806035c2bf85cb235220fc5a0443d8dde2e521cdd35503910db635487cb10910d1e22a92fe86530cc41e0430d83f61902185cc4f17610c16188830b06ed018e0318312854f085c9a5428986fa0c14609427191ea4b3c0e440939d6e3e02048c74f0c0e18140ae85970a4e024c53f8271049e0cac1948091270a25f4768836d145d02463a7815d0a4e165c127832b1cb217446bb944d176225f413e86750cee0244515851f1b520e9c3ce4271849e0d240498a7f0b2e09c414482a7061a50e4a1a818f08a6150a186c09314fe0d241868270854f29fc153830da89a2ec2153d439286a30cc3638688851316ec6ca8bb1208e50e2138c349012629fc3a7860b0c12003c0ae85970a4e4e142bd842304e2352c5d8946d031e417a138c00f01260d24293859702ba4e143a7857b0846556c3c08a7f0c16182482f818f28da389c5d840938e9e181c2fd815d0b2e149c04982711ffe15143c38f450b7242a419483491f460b0a138c271011e024c2dc878528ba15bc303939d060619d43f5928e84e3165c293815d0e9e003c2bd84230c1618240a0905e846b050c7b58f750dee3dda0a1c1430df61be47bd41439e323db2049c5970a4e057472c874f0c7a003c36486d301260c0c78783490492050c1948781046a48349c28bf305062434048851b138d08d612b82a305f216ec6b28d7f1af2029c14483590ff60722101c74f23e5024e36982bb0126050e36986c9011e05742cb85270a8a43cc723920d0b7251743c14093801e1dfc1cd85970a4e057472c88cf0e9e182c304920d0af617245f98423016245ca007c15d0b2e050c25c90c3012642b42a28349061a09c4007939d046a1e042f582a6801f0c340a185450e7a0044007859704063fac11a42038a4e165c0ae90ad061a29dc86184b91cb24e7428b82030a3509c6293859702ba003c0088093215a050c13883490a8a1cf41cd830d068e430c53088ad28d90d1e85486171fd63d52186c14304e2430c293815d0b2e024c1a4839b14c2151439e90ad115a49248f09049087a2ec498f83470d6651b418684451bb2)))) (q (q (ReplayFast.packedGroup 6 0x2f8245fc2a3284122ee151895091730a8c84f44178546105a459c2a314fd22b615189369153360c00e46058c0a0072453cf230039226e6b3801c8bb7176c00e4883931e00722ecc5d900390eae1d5801c91034f1400e487b8546308a12ac255003921be4e7801c909b0a8c83e48498546307a0d1c1a30039210e15190aa90830a8c7e6483fa0a2007241ad2390039202e151906090130a8c4b64805854638e2279c4f300391feea40801c8feb2c2c00e47eb85462a9a3f1c2a326d91f765e6801c8fa70a8c91e47cfa55a00723e5c8b300391ef61518abe8f6b0a8c76245398a7200723d4d0f700391e8e15195088f430a8ca2247918f5200723b4c2a31b491d96151937c8ebf4e7400e47598546415238ed00900390f9e1f3801c8d7b1af400e4227844e0072119c2a304650ae615c801c852b0a5400e42938526007214dc29b003908b6151822c845f0a8c11746cb8d960072150c2a305410b0e161801c8da31b4400e46cf8d9e0072114c22900391b16362801c85770aec00e4703933a0072369c6d300391bbe0b2920c8dd33b4c39f94a48dcb549400e46e19ada0b5a27ac4cd2211129e476801c88af285c00e439b87061f7212cc3ad032e0eb4533424d87060f0a0c1c22b011e00740c18d4b1da21a6c4a8883f04021b6a0c1c08f003a08ac7688d4b0d36060c1d38259056235c4620944b049a18a4383839b1ada41f4327846a8737023c00e8259056208ac6b88ed11a96060c1268629188206d422b824f1d961c1c465829d0eea389c370879710a6428a126c08f003a08ac713822b011e007412c82b11d1208ac047801d1a961df412c82b11ae23b44a25907d1c46060c34d83cb14de1a2c135824d1b861b240da839a8307023c00e8259056208ac6b88d4b1da2512c3728e230d7e1e5c3c0877d186a41f41d186e91db60f34345875704d60b1c16490811b86397ca1e80570cae27440c184a717c2026466d8cf8894f3ba408784f51dc61be42538d508dd3023c00e8259056208ac35f83cb1d111b96047801d0456352c37294431c4d1b96047801d04b20ac41158d711a963b44a258ecb0d7e1e5c3be870721461a2483e9279053a0e8c16e86e1811e00746a58ed10d36254441f81fd14de508c12f8dc284b308ac76e808f003a1b846a582ad18923ce413382591c46510c78246e1811e00741158e270456023c00e8d4b1da21a6c3cc8951107e1b6e5e18bc704a62cba364c08f03fa254235fc08f003a08ac71346b5811e08044a8422b811e21ec115416f8d263064155816e8d6737cc6e882ab1b651a7e60f8b4882df3c5c0b78e7a8d2736bc1558dce8457023c6d2869304560842349c08f1b4a3ffa1b5cf2529e20dac47f40d78d420f82008c01101ad0536008814c853f004414f40db8022036a1e3c011078d058600881608d0b00444c242a780220a9a14bc011052d19e6008910083af00440eb408b8022022a06cc01101b119ae0088d2a8c2f004446a4609802240aa302c0111de118060088e5c8bb7004472a45d980221afa2dac011157116a600889988b4b004448141a38022068a2d0c01123b1160e00891cc8ab7004491f4555802257120cbc011032d152e00886788a8f00448da454580224d62027c011009d14e60088bec8a2f004490a44cd8022549a25cc011185507be00881ee895f0044a0041bd802206f224dc0110dc91216008930088d700448f244698022432222bc01121a51156008905e888b004480d43ef802240821f3c0111fd50f8600886168047004401143df80221434293940a840f072c55f869f10e10456103886522be1744047801d227a1e642af92850396071c2e3911f29164df483e811487bb00445ea43a99eea3d3c15b8e32874b2e940188d52873f08ac01042ad811e0ab2148c291003906de0db91792125045e08b8eaf17c9049e4d08126856b0ad477b8e1f056e3c0215ac39f056a3ec21cfc2b3056239421cec2c702210c2e1ce830b073e133426b8d44873f0fbc1ceca79073a135426c8a70873b29e453684ed1a7d0c2e6a686b509c6350215ec6c900390aa62c483971575083615e801c840b1dd481f41e183c20e745b241e1855232a41028ad5297e07ec0f04205840a0c2c6404205855232a41008205041a2b52102c2a9040a32a21cec2a905aa32a20f0c2a919521e641548ca9041a32b456a89830062166c5208c9719ca327c06692b903c10e06198885a8617525465642fba00e007215fc81922322054872904d23d643b48d742a985522d9415f8d2514810afe65682a916ca0bec64082bf15aa162c2eb833f03721e746318ffd193e135c6c985e118e621ac430926326450bee154883f16c90afe0708b6505530afc639876b03560aa46408cbd25fe219c2e685cb192e329417d8ad51f6a32b217dc0111312362c7568a4118863232154c2a918c60afc639839d195a497c55b88c515aa43ec6ba9492857f143c65642a9a44632b2106ccad2afe07869b18c7282b3004410b8c4a80433694108401f992232840188b5e803300440e381cb027e406a008c601002207840478233003200844cf801f28ae0074154820d07ba180400881e1011e08cc00c8021133e007ca2b801d02b2174c1f082bf0f021df42a489290382045215fc01103c2023c3008233055b389c00e41e192e207844c9820d055a261c3ac82bf1235) (ReplayFast.packedGroup 6 0x52fc99085d7233201d45b58b2680eb4c843ca94bf00e601d43dc8acc80eb175c9908795297e01d40aa802900e60e5c0508257159a17ac262914d297e1bcc2e885d70062173c1f28b211b4e3ecc20886c108ce527c18f882f1072122c0a98f130cde10d20aac46315cd02868a694bf264215f42a8854d0a9e17ac90f84fd02aa02842c68581044752fc593805115ed05568a685910b1e161467480511a7101d63ca80750afa17ac27e82f9072e01cc8a682d5297e0edc990815500a20d441d08f2a82ab15340aa8397100602842c08c93293e2c6a050cb07293e2c2203ac15500ea45fc42788610f2a453416a94bf2642175c4018bff082202840188f2f162619745a740a1a29a175c99094bf05aa2ffc590833516324cbc88a8925164d01d605085ad0b562222039c795229a44fc51b879500e6453489f82d5264201d451e86e913b21cc45218f5f13f50146990932f0a4e17440289477263e233c38d40758f2a44fc990807507ca28e203ac795227e4534990852f233201d475e8def148501d63ca807481431d2c42a917e80e744fc16a94bf2642175c4f840298f2a44fca5f802913d200a43ca94bf153e00a43ca914d297e02840398aca81431e54a5f914d227e02846f2402985aa00a45978795227e52fc8a6802900ea02843d94075a27e0b544fd40298f2a44fc0148a0b072e1e548a6913f067601d48f581a507824c2415f40758676052c3ec911923b628da014c39700521ddc0668603209a205403a833b078101d601487770f2a453489f82d5297e4c842eb80cd072e088c7fc8bf123722fe2014c795297e453489f80a105aa4c842eb84fd26a649cc3d78075114a088c70094950052137c5fc48a58f2a1eca03ac0a1147a229450d8f87233201d46ff48a5a312406450947af8f2a13f493994bf229a44fc05082d526421ebc5018a01147a27dc8cc91fe8f5f1e5427e85eb0ac60004a5f914d227e028416a8a270dda12ec2e186b30f951dde3ca94bf229a44fc0508a3b0f662efa161cd4b0585068e3bb82410f5e2d4c0d18229033911de1f7847707c122367af89f116264a94576486589fa1bb499d47b380de37923d7c6070bf63b9239ac03d1fde128a299c3f30a664fa238dc2110f7a3b42371c6cb09451b160ff88648d1f1b2c161421f84ba087a300c45d08b201649aa45f39c52398407d8f3c8a8f014c0ac4355844e0b0a157c25f1bba1ecc6da400189fa1bb400087952675097e3d7873484b749a40e4423f953e2f1c5de8491165d088e5138aa500622752000c0010c0100a659a8bf1292a2a8a000c23f00021b1427e82cb015a085c2a386ed01e2039438d8001114a129411180291bc20acc6eb42239ea60acc7bd402984b600a43799429055e1fb42f98222847f1bb407880e50e36000445286c509fa032425286f31b863ba402486451dda1e6c3878ee70d1a1b8c157888d04ae097c3478edb06aa08fa452c4fd019202b44738d4b036a1c3c0e495a124d1151e34d88490e1e18a40da92730a8e170c67c90430f051b16000871b058e1b147848ecb1e0a0acc785870f1e191b1632e86018f2a2d3a2edce131d2e0ac47444001852203cc00082cb011e203427e80c907420d4479d4001842e1bb400086c509fa0a5430085ff0bb50bae056821702b207bc17546c5883e045a300c1a307c219ec38c41178cea4a3a000c291011e1c6c07982c70596039407880ad0dda13f410b88a505861b1430089090002068c20f865b0e1e17ac1ab9064800313f43628601011e00042bb91708003023c376890b09fa1b2c37984bb0b8a07249aa84cd2ad649146138b4f28da0d5c08b8901141e3cfc6ee8dc51bd2372c2158000921713f4047835720ca17b2484c4fd01912296047829101e6203438d82cb01ca1bb427e88a512070af438c48a58586023c365870f2b421b1427e9273069e10142f5859b1872028471e8de7114a3e52480d5331c7a379c452c90f1f251c6e27e86ed015a229438d88ff90920ae2452c4fd0dda0b2c3ca85eb0eea4cbc3c18563242e343a38dc7950e35204e36984a281af192406b409f884e027a0c7c34f06a2063c14046ef8baa1bba0bfce1102fe22923d9c0fb1b5d1ebe07e87b28e6b340c734473384ca09a476d4533a4b613320cdc5610ae6066a255c10d0411070e0d7853703ce03b407381c2874b13940f041ad874a324a097c76b188904b684784a0800f219c872830903c2135c3b58869202a46742e585230b1225ac4b786c7086e31dc664850507c6127c29a853308ca04bc09687330e6a204c25587af035a001a21bc86b1066219c8ce8071244a104452c8436838711a40e1488f8b16223a094c129004523f6653942d18e910562078130800f105400348f9898a54da19cc33916cd23ce7ec8a3491df1dd4516421d805208723d9ce6901f238c203bc7b300ed06ee0dd83b1276d23b63828ef50bc1140632d83e0816b0a4c05a43df8a0211b4a6283de91d734d467243dd8da6266a0d0c1a107b91b862588fde85470a8c370439f85460e7a34fc2a30d3d00861518020840f0a8c103401d9e920072474cdab0039239e15190888d0b1a1400e42a7854e007246ec2a314f505de0bb801c91b32f7c00e4297852e00721a5c34b0039235686e801c91a343c400e48c99aaa0072047c08f00390c96192801c8cd719ac00e48c18546)) (q (ReplayFast.packedGroup 6 0x13e47fe8c8b11223182045c00100e632ac0a680e115a60cfc51f952118e20ec447781af0eea1754252808b192a233c05d8d610b91022e0008073195605340708ad3067e548463883b111de06ec3ba85910e8628fc363918322aa1cc40db8d81206e031c07681db115e0e543e08c61020a0b9c645808b0a0a464a0a6c001195601cc51f8c4116c628a4180839704061b1c64e8ad3019a4ae4a8a8c71102a06d47ff91bb0fba1cc45e189c3065e545c404815d0cf6053212ac0010602038412a8ad2860300045b18a2909e60df463881b50d6d09560008cab067e562c0008073040630f45b1420382d632ac3a183b7039a54ec10489ec81a3233c9f3819c80e701cc98f82031a4a2d9c0008cab04aa2b5c03980d119323f2c4338c89018e0e5c892891f118a1e3c36b8343112e04ac4228be91d5d080e12a8073036a080c1808a471a6e2b4a180cd250779080e12a8073036a34941db8c410b1248245458e850e86080c5b0852706022d6c28987f10b2a4cf45ae85cd0bba21ac258886116aa36043b087310cba417433387b1025604f41fc8c3b00ce118473b856f083611da180cd25076e482412a8e8504062d845458073064a12c41808b54864b31046c48c3f099e2d741ef8b5e860334941db920904062d843a18255151616240398c4106020c941cd8d810ec21cc432e866d222a3ffc5978709251e16821cdcd25076e482445890fb1b1221dc2678b5e864b34941db920904062d8403983010eea2fac2938255151616240da8c410ac615dc2b7843928ee2cbc1928fff0e624c8c45890fb1b12028426293850dcd0c962b785770ac60c042938c410d8e0af42d088dd270a107c32c827f119e0a22101c2551a4a0edc9048a8b0e8616240398c410a5e172c7ef86e110d221ac5aa883b10c236043b087310cba1dd488a8fff0f62460c38486a50b422d7410185690ade106c20f94771a7a4f6c94c431b8396210c2ed425580e606d40fb81c680e734946208255063600440398b6711fa32aa039cd2504aa3104039831b29da07dc008839b1a0a2d8c5b085cb11f2035212acd2500020e6c12a8ad316c655fc655425587363494a76825515160c945b085cb088d0c96692876b16ce07c48438d930b9a0e0c2628b5d0d960c9452d425587360edc90492ff11c6173426288fd14ba3262039cd25076e0eac03982551516482456b425580e60edc620801103ee095404288fc80e70eac0398d2515a62d8c2d78caa80e703dc039425587560e6c6928c41165e2a2c00094ed00222d8c5b0843504aa20ac0e58b5d11ee2d6a21acb6711f6497a1dec00116c50eae0b5839b1a4a0eac1c193a1077a3abc85943bd965e2d8ca7683bc875734941d58255274228a21d5c255086a05ac1cd8d25076e175c231838f0296225c9048aad0756323a231cb2f16ba2d6c2a08b66886b52bc1cd8d25086a2d8c59794ed077a09545ae85cd088f43bc5b343bd86761dac1c183bd210e100221ad4af1882028c8268867086a09543f886b917863f7c5e044358146413443383b7086a48247e58c98886b52bc6928a2887570cec8ed439b876e34945ab800118e2482463a425b80a6096a1bdc58b0b122b5a19ac33121d10c863988ffe863f173488d42bfa4620f02159c14b072e0f048b28815103216cc872911912f61e32144c77505110a962758446848f25840a9422383f6006206dc1e901b5087e620846a841b00d491b40d7842e035a00ec0eb00390556405808e82a73b4415d40a1875a57341f7837b0ef20ba41f04075888a071a02cc2190e4e0f8202ac4450b910146367866a808b023c454402998422844161400180ea1e548a682d516b601d43ca94bf05aa2a2c03a80730f2a453489f82d5297e4c842e8807100a201548cc80290f961e0c398804500b2357c35994770002233a02cc1b504b6480c98f404581423da2014c795229a4c84014807300e2014402a919900ea224489f82d5297e1dd402282bd00b237cc6ff83831ac5016615e8c5110920ffa022c7730eea1dc42e385c30b7e466403894bf0ba21e2439880a11f5637fc75e8fbf04b6005c022824700b23c4c02981530bca22ac3a783e1183a18e47de8efd0566087a0a9cfb9097a134c26f8b96814328546b187431a7501568a694bf227e2b043748c4101421d3c02a8de481431684235878480a31e54039807511220b54a5f83b716ea0cfc050805106a2203479540a180e64c843ca82d500ea22445b6914d23322dc41f28f6880eb054c050807500e60e5c3ca914d264217440aa9495041a365c7b0832107fd083667a8d2719e1055644182bd0f121cc47af8cf519e246e4674415380ea0e5c01487950ed655fc66b92a1102a1f7c96288c70f960af43c787710ee61b5c38b8c1d0cea3f92050c075029601cc0148795229a4c842eb84fd00024cbc8cc8153073602843ba81b5222a0dfc90b82a482a713f43e583ab041a084c2da40a1814233a40188ce0814301c40508cf1123a33ea050c14b072e1aa4978407580e61e548a682d5297e4c842eb80a100ea13f4000932f2332054c58c874302aa2bb443c80c710c905563ba81b5135e44520a9c03109be559c59340a1a642175c5ff407580e60e5c3ca914d227e0b54a5f93210bae01d429786e900a2276439880a1111a2c62050d4bf0bae00c459082230822332a03ac795229a) (q (ReplayFast.packedGroup 6 0xa60608397011600a40638c8910ce025ca9481e2812f022c0608029018e32244338c431a1630dc64c8ca10d86323a014c0c10116239461b8029012e262c1cb81b918ea0eb407783f5193202ec71640978372022c03986e5194231d42799029190a238a014c08b018223941cb81b90de6094c8dd80ef00520af41cb82f9077e394c74c8ea10196025c3f682371d1a090418b82c507322eda04bc80f10ea0e1c35784e311c500a604581b901820e5c1298c3711ca46ec0778fb513160f045db8c6d158e0cbc6b7924b02ba45a404b802918d6335463740ef875a3a62060c0c1011603bc0a68b5d1a1621cc40e810329da4b145ab410381de0edc039808b018205345ae84e30176342c43987c3020e019c2fb80c70372175c6208775075a4d8c98f8a2d041204fc0be8139053a040c01194fd16b5053606083b700e6022c2eb86c7238e2d7c26b8b671b262d5c7ff9363263e1cc4104812b028222145b0410381de03040dc808b188621cc3e1810723ee46fc0338a8b165e0d2412087d281df03040dc808b0dca2d9ca768b5703e2364c2e684e909ae2d740778b5a8183080c081832f035e03840dc808b1d5e053443987c301823ebc33f81a309ae090414190b9241d068e0d18ca08183022c03980e10206080c0a688730f8621ac419886721ca46747578257065e06e40b281af0de6310421384e9049a07540dd833f075e45e49db8327159e2704063825b05ce1684712941110521194a5980c10b510936213837b07221daca5e878d0f1e26444c68ca1208a155c3a387490dbe0cf417842039ffa06e20ddc0e10376075656b8c7503aa341a0ddc33f158d05361bd85e109ae05340d1c33f159d05361bd94251941040e0dc8ffd01c2022c1bd81b9035e483c07380ed018e1bcc6208103020a0534685886710d646748728861034631d46368967158e258c3a187610eba389430a88510c7e1cc463486df0ab2155485e925318dd068e2e684e3072252f497d8ca10aae21420a6c1b902060414070808b06f606bc90780ed018e06ec433886b21ca44640a683910ed652f48068ce315ad05360458c6d18d62b1c26b86cb086e0532082c3b31882129c14881a3020905360a68c6882070384045837b037206bc90780ed018e0b8c0dd8873103a093408141bb9882310c7ef85e1098a135c6488c9b0a66321a081c1b9035e483c063808b01c20dec17180e70206326463a86c717ba4c7a081c3c30e8606e40d7920f018e022c070837b05c6040c6368c6b158e135c36385e110d621cc43087c30eba341c3988c69230614144514103837206bc90780c7011603841bd82e301ce03b41d98c410ef24edc477877505d20b3c14f87d50206131427484d71922321c363854b0e31040e3ba85e110d621cc43087c30eba040c39882b11ffe4c7c38987eb1dc506e61db808b037206ec1018c650e86162412a838b072e0e445aa8c550baa03840d783a10602317426b85e110d621843ae8731276e23bc3ba8fff2306294c46788c08603080c12a839716aa038456283b707420e2c0dd808b200603cc62c8ff302920fb212ac20318ca06e40dd83b70116436c1e091bb258a0e845da8c5501c206d45aa8c3704a631740e290d71ade1adc0958c5f1b7629f2101c1b90116080c1ca825521b6100212ac3b7072a0f049628333074231d45b393392196329a101c3b7011603841d0837b039f0e541e088151036439487d938d21bd06ee04580731462290c1ca833311e106e60dc832506fa01cc04581bb06020534101832916b906e615e808b00e60df4070837b0bc206ec180886721ca06e4192814d19d60edc1d0839504aa3e5a0dcc0e1076206e48e88c74837347440dc8ac6829b022c27986cb0d1e14141a586e3039e2364108812b007a0f8c3f7952d2486314c4d58eb1029a2d821bec1bb064a022c0398c41098a0df45218395128a1624199882111c227ec8db865d20060af4398871914761e1c37584c90b8611ac3e78a3886fb022c27184d701de3264648922320062d72077c08b09e61b2c3ee8ca1039e31b40778c9a8377022c0398a310376138c26b8c5b09e63172192c37d064a06ea1bec08b00e61314642834b0dc61b2c34788f5113d0c9619283b700e6022c18082bd06fa1f7434783ab01c20e6c1da832f06660ee44d58b6687570edc2eb837b20621784095886710d6439488c903b23a22b1a1cdc0e1073605040e589ab16ce364c5ab439b913e20fc4388731265226ac0e48b6116ce04ac8be437d80e6022c15e83250bae146412a8f6c864b022c03984f3190a0c941808a30864b022c03984f3190a06ec045807309e60c9432e837d190a0ca60458d0b10e620742e6839504061f6c194889b16ae0384563437d9932316c1ca833311c10c963768325098a240a192c2bd011613cc0dd8255072a080c1928b670b12364c199882126462d5c39888a6864b0edc07083a119d63d02180ca43128a362425889fb01c227a212ac39504060954070845706f61784433887321ca20748e88329158d09561ca874b16ce396c5ae8919122a162447085cd13b63c849c54203a4462bf42e68c988377022c6328d9318aa229c22b87a916aa4d5c8f741b7829e0fb20a6c2cf059a3fca082c29111a9022e0008cab029a0384569833f0116115cac5408b800205340708ad300e628fc0458c9d04aa) (ReplayFast.packedGroup 6 0x28d4208828b00e2163c0669267025620cc91594c08137175c04d4261861a2b242c98ce520c631e212dc5fd0541095633c8eb8849b1dd44024233878a3442115c3bb0391080e694869e83e33ffc3b2931e83c709841358dc08373375c7158f511e9e398c78f8f4a83073b6c8c68f0282c335846c282b11ae104060b08527020218ec65b41618202423c2938a110b7e1c0a080c5c10392084c2df852b0a4e15a42af803d12aa117c3fe862f04661d043028786816735ec6b082ab1b09021600d86bb011e5134473815303e606cc23888bb03f20ab43be950480d321343be8e26803707c4034801b28360f3c042800b19b1006e0478e2700d2023c0f8869b02021b5445d86290c62078c3da944d03e607040fc86c9042e1df41e4801b05424edc09180b3050a22dc0b092688167023c71181d5030606e45e3401b8016006c0598929028d04063cb82ac80d301a4115808f1c4e023c115810083e7334498f81c90b8221320f8c1f1011e1e041ff41f1811e1c6c04781cb03e2023c0a9884114220dac64981cb03fa28f405d94170c6a08cc5688039183107c61e583fe83c7023c61a8e230eae389c1e581d59c523ce41588eda837706ec0e886f91ea60ac477441d19e9a0ac477141bb9c6e1be471841b984ce38620dbc4cb192905d61358368824314b4090907a82bb072c9c087650f0d055621080f1097905360a684d109ce32720a6cc8b09aa321a098c03d0395041e40285c8820b072c0e38103806e1112045c30b1ad501ce31a803d045d00a66f082b71b5d001e00380730051021634d81548053040c0148007011e0ffc003808f010a1ef404583c90395022e0428007011e040c0458768820700a40a94085810a00a4003808f033a0084045c06922ed02160148007011e02141e490d0810b001c01483ff011d00a6003808b00d200a404780851086505a080c3cb0bb5033e5e18b2f176a488c5e3408b800e00a40fc9158810b00a4003808f03f2176a014c007010a03dc045806900520b0c34d9177058a055413e827f0cfe3142014c007011e00a466c87bd00164c7c4244029819e0214003808b00d20404014808f1696040c14382530685040e5aa83391515040604783cd05960e8c754803916861e8a045c00704561e5c04280f7019e00a404785db0586283442480ad1c2e0abc04583530db621f434540ed9eae0cdc71d40cf83e6001a04bc02102a5022e38882c28053001c01487970d7d00a600380692609001e014808b18f20214641800716b2025c63392b9018e03349258c7a812f00a40458c79264231fc64180070a1e2d62003c0070052022c63c932118fe320c2c486c7010a18440708c7b09ae1784433886b21ca218404b8c5723a2230c1908c66812f06bc2ea87430b121b1c90780e70422025c7ff873126461d6c197892f0cba202204bc8050eb20a845129182800f00a46418743011631e49908c7f0b121b1c0428c410fba13cc633821118f61dac14984d70bc2219c8728cd723a21e2c5ac8c57035e038490781c91592031c07684cd000e31f2045c0290116320c8a5802905aa31fa045c0850052342c43390e5012e2d640678c5701164744633408b81c204041d0808a82030ec40d7877908f606bc2ea877511de4edc9b488cf05dd033e014809716b2038456481af010a342c43987c310d220ec433919d0b9a138c23d8ffd0766483c63d80c701ce38940988c77081e033c0828779017611e4080901121aa1dd403383e317721fcc44540cf8052025c5ac81af241e031c04280e11ffa31ec30a86d71a16219c8ce81310826155c2ac840f1c4a039c1d9816515921754435911908f631040678bb90482045c64182d7119e040c2b585c908d62014114875e820700a463b858b010a342c435911910c221a441d85cd09c625bc4b586f321060cac63e832f14ca1d840ba92530a621a3406040cf810a00a48d58c82812f17340148c8325fe094caf0408b80522b240428ffd2006315c0db8c76810b025c0458029019e320c0428d2516b1033e04b808b005207fc0f48c7f16b2094c64140c18992481204bcbb30117022c4fd802903e628d2045c029146a1e5c0458a390d8e1d8c9e9408b811628fc2e68029146a1e5c52192ff04a64ebc519408b805228d4039c79b119a08041ea83d3074e33aa014c08b00e600a446988d7076e025c07089fb11e6290c2c4874304a6030451c85cd03c64bfc4338869146641348728c89087640540da92350f1a031c36b90d7025616cc3b38a3d0a6a4b240e883e907d628dc0a89185019e28ea060c08b00e600a404b80e113f606e452182530d8e03041979169147a172c97f8a33246a1c7c7ff40c184a63a94154409780e600a404589e914860cfc0608a390d8e025c51990ef1b26459c2e584c5070628f447a834a812f00a403980c114721b1c4f48a43067e1d0c04b808b0b1606e462083af22f223bc7ff80ad0e621d7445890fb1fbe28f4077c0ed053d0306014807313d20304521833f0e86025c0d7808b0b1606e462085cd03c643bc433886b1466467443083af22f223bc9db8d810ec2031c17487310cba3ffc3898709058e168461e874f0cb6105451d40c1805201cc4f4808b14861d0c19f80c1147217340f190ef10d628cc4308d2d2229030601480731486438c0bb94591465025e014807313d2022c4fd8fb51485))))) (q (q (q (ReplayFast.packedGroup 6 0x3d346eb842d1e950aae2188e42854700e4161429f8526054a145c1af0c1104a6222812881cf039c14990128473006c63f420183fe057a0fec41f087907e600d834c83730adc161851320d23d5c38a8259021e04340dc417d82b641c20a2c1af039103ae07580cd1c4d03ae3b280eb0fc6002c083931f0d3d041e00d879c81d70b041ff408f82fa0722042cc410026002c9b78454803703ac00d814506560a2c1008085036a4eda00dc1070036023c07586bb0d6a054a047c085011e07ae0da81c905ce4452083c08f056a03ae1558085011e06d40f8808f0f7a0722042c085051607e4569828b03d602146558c712afe2d8a042c085011e0ffc042808f0d3e002c43d8e26810b03ac04282c281d70a2c0f581fd03f20cac11c808f073e07ec190829f04a636245ab88670ed643949d2830924da2d545af86d7245e09047fa85d301d60a8c42b810705ad0a7e14f8a4286733db47a682b71c610cde3c3876503910cae1e4828a86533ad45744327a94a1e72192ca351486018c0f689e9292a27ea190c1fb09da27a44fd8a33063755fc5214317800e1a0a186c6f903f50c0621392c685e7266c967902485d3370c1588dae85cf1d943c08e2684eb31041f042678ad6099a135cb7919d23ed457542638df607ea083c1070c1a412211cc3cb0515078e29392d12346066c2cb85170af5068e0f181a283cb1ccc13541a39b8e068c1b78dc4834709a4131419384ea40d2036c06d1ef104b62ea81af0c1e0792051c7590259026e0c9835080db3dfc37a8f80803f44cc1db806308f6175c00f803115163a1404d806d179d026e2c8874303f6001c23d94af03fe2cfc5ad809b0ec213744f7917510c23aec2ae89bc803f07ec1db847b0bae44cc0318ad716ce0e5c0518bcf295e07fc647809b09ba329c4f783e51d663aec1d684ff18ea0de400f40a3a2660edc0318ad703f611ec051806d84460eb40fd80a308f603dc03682f2814744cc0b58e8501460eb41cb8f61075a1394372946b26c5028e19f83b700c60e848998e8518ea0e4456b898d132207ec27283b707420be47578257039a028c66b953b03461f7c3df88930e921d1c12088c70b461b5c36c828704721fb4353885d0e0a19743329005191d0a1e7838f0d0bd23a3211fc8291931088e15580630bae088c1e08815050e335c11f428796ce54845ab423f958e525463a406da1c2175c47781b50ef24edc17482e70dca0a7411f8bcf26c607ec1db806300da0e5c1e08815102e413441d828715ae32648f586ab09ca02ec2d3930c850f40643548acc80db07ec5b38b5d0e861aac036423f83fe0a1a036c06315162d9c2c88b5d03f63104272806d23662d6c33484b9047d0bce0fd90e10bae2f3c2e8801f0dba154c5b38b5d08ce54845ab88ef036a1dd446786e512521f442e78b60834707ec742855303450606372818085e3159497142e3858622b40ff82e285df0aac03142e38556018c09882ada6fe072a155c2010515041e3ac810685531cf439f83e0853f2d9c6598c748517023c3e3808f04b2176c0e39363036623fa12ccea11d2e0adc70941bb942220c444f4145819a054c047814506ea2014396921a828b051404782c30516422a0a2c2c3011e0a2c14f81450f32006c0e381fd03d6023c0b0944d0392021442988bd26de480c0a380f5006e0abc51f83f513f50516161801b011e149c883815305160aa42a490fd024605142b085650ace071c1e5877d109a096417985ff0c0e1e5c34081bb03f50aa6047828b0036149c24b944d0efa17220a6c14d03f506ee00d808f02c251347118853204a22f40dd429f85860a7c0fc81c6853f023c0a9828b8b8e16ec2e0837310990a1e82481c6850b00e47f7427d85261332133c5690a5614020f1cdc704ce078a136c58b15dd09ae6f5941d1b89064657e85a70321098600390a0846b1ffc58c82531529017e057805f0c2507ee00381e083eb1c6411a81e0834307bc19641818f524d5c98f417f91021b4c94840c98c4a189c7dd406383f6068403181c7271e06c47f38c41027e057a031c1fb038e018c0fd85c7036a06cc0e587eb11cd018e0d0859b03f617bc06485d12a16018c0fa8261027e04e40c08c41004605fc0e385c107a20eea0fac831038e1b4c43881cb23be0b0c29f889e80c703240fd806303ea2344369887083eb09ac90c85d704461dd417d406384d63104186921903f6542c2cd85ef019204c4130826d08d205fc03181fb0262068483b936306922032031c0c90b3607ec2f781a102720c344a181310462284422f8181243207842e881f51ffe1e1c40685bf00c6275c96a41f58ba24dcc4ad81f484db20c4369889f10e109ae0fd8e98844753b48a741a1988252fc0d0878103f6166c11182c304da2f9a0d0c22304c204fc2cd81fb0026160c03381a1218209b48ad80c90bde3e0c095830d03c2071c18d91df0da61d4c5e38bbb1782537c5de426183f6072a0e8c213042e06720bfc015084238fc28d411583a238c206dc6792b1a008a04dc5930a4e31042e88115274640bc18693e501b6126c1c4801301364d8c1da826111ce005416193e102be14e40bf4261a7c224e204dcc410936005408a809b27ca0c341dc835700f6057a066c7810585026e04d82d516b1026e04d826118f5026e1868ac90296414c2628593013631e4418912118ee) (ReplayFast.packedGroup 6 0xad434b846b00c619cc36a40218642008415a8062804306540a98021094a0c8420a88b9026e04640ca8f4d0226054c31a80b31566310498786d50d324b7c2e48f5703b21e0402a803d06d655740ff85290359129609b80dd0225105618a83218642065609b869b032a001c20a8315022618cc05686d51092125c6c284ac882f1df44604415800e3d5c083869b0bd222ea0cac137032a044c7ab869b0e2218a436a850b020d0ee624b84ac832b04dc0ca811903fe10520cac1370d36043445d41379eae006c1dc84a50956105c24a849908f636140ca84b101d612d455987c71e4a1df445e81d9041207040b58f4b026e39f225ac69b015a12b415044b1898a547a256d47701de5132255c01b07723d5c12c85e9032a0844056800701d6129e1268786894b006c0ca84a5042202b412682c30772129c2fe860d04060cdc3c3815d03b217a410488b30e81129e00d8195094a084405682c303e20a82252c01b1b0a06541dc84a502a6513434d80ad096a51dc15044a59b0a006c31a84a71566129436a84ab0f0241bc00d8e2b01763a1c42081c114220dac64944ab894e0ffa252c4a50771129e00d83b91e1e12963898f56882f12643888713082d12462828062888f568403144178a0a34bc03143cf9bae111c7a743738d1a186440f87ed10ea1ab2184c113064a18cc4ae8709015a2124072824d0f02233c1849041263d0c260898325015a212434d8c4105e20c241f0872f082e08b41b983c3a89a17221dccdd71e9a03fc71542999bb238b407c8e6484b70b2c0a94201a7a2006a039c1cb00e604c40e385c72b9241dc3c34111820e3f72066c111078501ce0e380730ebe03340d1c1071d4d03360e3807304b60b0c0d186cf038e072c01b82c303620bbc1568a230b26414c36980cd053243f20d1c1c700e606d412d815303660bbc16a81cb04020e7424884a5023252bc28a83570d120ee40d183ce894b006c7548e9901ea001ca6988950651124646482cb07850e761ce82c707873aa400d42019882071c03981b10012080412d85c1036a0b540d982ef0036054c2e88ea905963a6407882c3188211dc80e8599078636e223bc5392729096e0e581312b9241d409882ef0c7652941564073836a06cc0e588e7026201cc117825b04210976321825d27ad11961e9822288c73d3437b8f52888f10c47a5431588ba0c54031436d8a26018a0ddd05303750c6e408820c8447175c11183d480370c6c9b1801b14850d7ea26901c81df1dd43f5931e8037006c1af81e713d20db419f80ef088e1cc451f8a391d8e07ea223c31b087b104c88a40ef86361dd407791152306041a077c9e9087a0db419f8591063606d43988a3f000e2aec083838b072a4edc51880ef242e389a21ec31b082620d221dc2a127aa1e1a047c15b088a023c0e3431b948628cc21d836d219a10ec18d836d087a104c0bb443da1de173451c443b863628fa21cc6d305850c6e21c8a3305de0c6c4f44439887207b44fd4439887244cc4fd443985de27a41b68a43067e533c8aa834319d63aaa21bd53500c510d6041806288331064031435f86be28fa20ac0070821104e00381068823041c7ab440f8b32018a200c4d5189a219c7e943f9859e054a1fac5270b7a1704080921d038e17a4086850887db166422c43eb84f607e2192c21b0e31006e00d8324864f006c193409b8036026a1f4c01b2bb50f7e00d8bca8457006c11543d58036453a119c01b04650f4e00d892e831f006c0c743d1803612aa1e7c01b16650f3600d8a908653006c19443a180360e821e5c01b15010eee00d83ba8793006c81843c580362e3a1e1c01b141d0efe00d945c877b006c248434f80360d3a104c01b04110ede00d8d0c876b006c63c43b380362e1a1d7c01b1a290eae00d8d10874f006c4d943a38036346a1cfc01b1a2d0e6e00d8b888733006c65f439780362bfa1c4c01b1a390e0600d8d2086fb006c57d437b80362c121bac01b16010dbe00d8c6686af006c1ab436d803628d21b4c01b15910d4e00d8c8286a3006c5c8434d80362e321a4c01b17150d1600d8b588687006c1da433d8036330219dc01b1a450cd63ca87848657423c1614321a11e054a184cc1b21190b9e2938101113d0b065a38e9885674b7c031426b85be0e02102c3351fa507a61c7888e833b1a940ce41cf859e49f47a64063991e006c0f48c8b0582073c102806305ce2bac13584b305650b9e00d81e91916018c173820483d308142eb81e8858308140f4801b00c6073c91a812b040a0c841848c8f05822d6a190c1cf22a90c265498205000e07840da8775039e175c5ff86c511d627a42a98c8685674a54658406f867601bc159426b840a2de4a4a8aea839f323c00d826b040a073c0318b5b040a5254565426b840a07b40f44205803631da0f4cc8f039f073c0f485af095a2d6a0f4c01b03d207ec379879d19162d6c1298ea683d3073c0fd801b03ce14dc379879d01e61bcc6458c870a3e272a0e7c01b05ce322c0f481cf04124d8c13541cf83d20b9c64581af03f6073c5758a4f1faa12cc4338cb1241e3ff40638204839f073c8bc80c71a620d1464341cf8b120c2456e8333039d0c262c4833f039e31620f4c01b191648241738b5b03d2328a173c973159508166268c8681df06d43ba85d5125245e4057820501dd0b061cb836c856b)) (q (ReplayFast.packedGroup 6 0xfa2015c0210f42232c1f583a103a900a614280218042001c08080210586054c34d800700521b543148633011251340b0802b0efa17a49b1884c805300841618153289a05840348021058600a404bc495012d01de2f485da805300840a980070052041c03b402980420b0c05184970112054c001801b055e02b447380290d9a1a6ca268161000e07ac45d82d50bce3f241af8fc505c1028e01081530006006c15780ad11ce025e0b084ac8053008416186cd02a651340b08c4108da00a427881fd093a11ac1dc884c805311b40108153289a0584161841700ed008601480a3012e174c015877d00421fac0f940218052025c23685d300561df470682130006006c01082af093a010433c4021812e00ac3be80290166214c0d7846d095a008434987810d761a9400384c509e213bc1398063064e2f4c0f08207086210bc0e0870511da0dac4498ce719ed025e01580070006006c05d80eb012d028e10881f1014503ae01580eb0efa1dec10880ad094d03ae05d802b000e03ac0a6819481d705743c385e901d50536001912b00123fba05dc029017600ac014814d032b1fac0e4414d8efa228a098cdb91d3a03fc70940bb8b8a423c24e40298052001c787802b017605342f487c68177000c00d8029000e3c3c55980b30c6a1b5483787c700561e0484781c110820dac64980bb074a38c2014c0070042000c00d8211005204c405682cf049a065419c80ff1c6a38dc37b81f1066e06bc16583c51c590656015814d0bd209620a6c413005504c6001801b055e001c0158097832a3aa203bc0070006006c0758e6f0f0602b4126402b87fe000c00d8e6f015a080c0f588488007001c03b809702620ad401586290d36000c36a407780ee04c60d6813080ef04c40fb82b5005618a43d08277000600848478f0f0daa2acc1ff80b30d3241bc3c084ad038221041b5807681131174031832508ba018c0448ddb08660532044c42b08623772015c2b5026200ac0a98e230d3602240318e27032e043c389802104e603bc21882e884e718cc24c86d4832f0ad40158153289a05841958e270efa213404480631c46045421580ef032e044c16380e507720c2426341978056388c0448063022a10ac07782b502a651340b08e270efa21341dc8e8a81df3d2c1398e2e81a300dc162805720d6048c0cb40898056058415a8153289a389c3be884d0112141c14e84fb01a251da044c0890056054c15a944d02c2389c3be884d053a117408980e50772034425640898056054c15a944d02c2389c3be884d053a31040988109011201f40de85c901de06b60ff8101820e389a077c6c720520342015c2b50c6a03bc20880ef056a00ac1ff82b70a0e144c787402b81de00ac28983b680570ad43c08021065603bc080863502620adc28384fb1e1e1b545598c110d263c9483781a5211e057c5e98d2503820dac01588251142324c30d873b0e7240643aa85250e4206b46848b9e856f03bc22e83e3056d0cae0ff8130864b3dac6ef842d1ec903be15a8325050a0ad40018c111e1e1a94a8180ee864b0ad40018063064a10ac218832b075237743498f0f0e2637921d4c28505690cae15a828500410c9615a8285056f0ad4001908f17a63c3c07787131ed103be15a869b022602b407782a0856b04c415a8063064a0b0c1d4908f082a0ada192c2b500c604c40ff82c301da423c3d0832b06721c5408342b5826207fc07682b50a26041a15ac2c302be0ad43d081f10422044c056824d08750ad609881ff056a0b0c2898325022602541f84415885610c419c810f005200820afc59511b904c662085db00e6071c09881b10a8a057a208c095117d0f3e24c934c876f423c22e41b7876e07ec13281b6876f099464e439783c20e0e27284d91a862c4c5cb9495076d0ade15b8f4a8657008415b842d00510ade71782b71ecd0c8e27b806286430b047b04315852a054a171c10701250ac620e882d25aa33aa155cbf5166e094c5fc427385623b82132c1fb09c238120f2c59d00c505d60f2817504ca377a116c64d0c9213020ecc1b506fd05be2e59246809b3d0c7148dd51e060134730407782de0e5c1c18af08007000c03b850d0d8a041a03bc07702ed01b603681fa80eb084c0988074837300242fd842320ea100c1258ceb050501de36280030a1a03b407587bd2ae1000e0018077102505367b184311ed501de00187350f4d000e00386c5020e01dc0768f7303721fbc089807725ba084416382570d8a11ec07b814d084e38ec6f280031e1901de36980411fdd000e03b80028373084c01c81b90a8a41dc10981b90a8a27e20dcc0390426071c0e4810f03723364251849f0fde11c404a807b099a227a0dcc21103921ef436941958bd2041a09bc45f00c5008609b80211ea2375c0ca81d900c608b4076827326ba06e438a82ab1c8109ce1398021056b041c076427380420b8c09b422d83b2018c0ca82b483b30084161819504e60c5431781d90cfe08b216cd2170f0d0766010813704e6044c1088f51059e118c0f04195865600860ca815300420b64a3282d900c607641e742d9804209ce09b851304e507660108711026e0764139c511082107660108195026e076408687c683b30654010871102a609cc19182d8804306540a9908f004206540a987bd0f4d008620a819502a618d462083210042) (q (ReplayFast.packedGroup 6 0x420c027830f02ca542c1e895a280bf000c35e85950426423423082db011611ac1f382a90ade017c02a402b80ee2844020863b0fde08c4834859505ce084c010802b0142026c84690c705b611ac02a88cf042102863c4948b203e072204dc07f020e41a421f807f00ee01b4675863b0fde084c289870d022e11ac3c3901f079100ae0208077142208c403690690b2a00842b785b90b7611843c38785203e0efc0e285130055023e1f3878680ff01dc16a832f044501de508807f20d201dc3f7863b0426000c33b873d07c20f9c14a821080ff01dc11d863b20d228441098021000655743f7867f0cee1a1423583bf0f0e022c08381bb00fe0704494407f80061af4057847901e202bc2aa40778c762844109800300ee1a140108adb0fdd01de01080770fde1e04141807f0422020e163808a80ff01dc80f906900da01fc2f481ca80ff041c28983c880ef084c31d804120d201b4010807705e201fc3c3846b0cae0a0c83a407f8426000c15e8539020e17a41d08e9480ef2844020863b2aba084c8348021000601fc15e877d077e023c21f9083023e01dc2f48083019901de0108041142241a431d955d00fe1df400182bd077e01dc047c0030b2a084c846846100a210740918023036624a4057808b855e0216089801a80ef000c15e8a11008255741099069087e420c08f80770107016c041802280ef2844834843f2106000c15c82bd0082084c0368021019a02140108a1120d21654903955d00da084c00181c112521fbc9f38283002601dc18e824900a102168c8820929ee156a03fd55d04261e1c2dc846b0836420c08f841b2106165484684130bd2033402d808a80db008402082e7142241a431d807f010a557439e83030b2a084c047819f13ce15cc0ab80230422000c81e829b0ef6087c24282830caa01b2047c07f011e025e2dd81c8811f0084109804105ce2844834830300fe5574042808f04221cf42ca8ae101361a8458180968137008402082e7142241a403f955d010a023c3cf81f500da17a42094097937e0aa2047ca1120d2084c1e3408b842205640664085aaba1cf4181821300061af43bf83e7090a106c042819b0f5a04ec9688199019a008c13780ab2962196a042d55d0e7a084c00183e708360c0c35e84850f020ae42ca8213000636647938e3b014e021404790a8810b36646f2825705063c340c2828d0ca23e02041c4af015e01a203fc141142101a63c183bf12510086010803b02e60204034818902723104a85802280d3008401d8173010200a66208454804300a401082c280533a2c221844d0076000c4a786bd00423cb462080690f020aa403f802907423d1a014d273188216542938003057a14e43778029012a03641e981b71f4100a69398c410a4e0214104802880ff1e0493980030d7a310415485950a4e0d5c67580950dde0824753406980d201fc04a835680ff31040018ceb0a720af40429083053e07ba034c06900fe006c0fd83a101063cf42728acd193212cc62d408380060d4c1da84e51f3a3bbc7c68f9f0c3619a43f2407f8b2a0e8403e80032212310429382bd099a3d1c3be83bf207a0aea03bd1091a4a4e6a034c0030d9e16548848c410a4e14e4034809501b20f4ca5780770d0a3e843778265145101de620800300fa025429382bd0efa0efc266903d048d01a662080030a72165429382bd010a37c4841816503de022c939877d207a054a010cf2d0076000c109863b05ce284483494190a5e110c01082bd057201a400d80c50fea064c12b808300ee02141d08539210605940f7808b24e61df43c0805500fe11d41cb80031e3a3dac7838e691ee2186c3ab85f50f91022e104849a810b17442db85b90b76174c015808a80ef000c15e80770ba2174c1858d9e80ef006c2f9821300ee420c03fc455093613340ed80af041201543be927280ef006c00185f3057a165410985790a72111422a84cd015e0154811877d0ca249cc25d830b1f4101a60018021057241a401d8095048d00ae2ea85d1041100a66f8849a804308448348a110076084c00187ef010609f422a4003805208441618021000601a40158787049a31440af8084805701a40148211058607c43ac802b02ba00843d082a303a2000c3bd87650c720f2422a822f066a17a42f382db0672127c0aa8a6880d300a4161815d00420a8c0e8818919a211543c3807f0c7208ba015c0ed0053008405f802900561a6c15080b10eb200843be828502c20f0a014c02902a500ae01082850eea00ac0b0944d02a6388c34d8069022a001c03b80970daa18cc31880ef294a10ac031915d119e51da04bc07700d204540a9869b0056388ca2681610eea008400186cd03e622ec25681eb036a03442f3849701de10ac031860107da09fc20d80a1013501de003810080d301a43898e2680d3054c14e944d18820084001809700d2147403b83b101e60a2c01b81f280ef054c34d944d0042000c0f988bb03120822034c77502a61a6c04b86d50c6201dc3c1402b804218a43d08161289a054c34d802b0e221b5424a947700421e840a9944d02c201a2015c00700421e840a9869b0c521b54a26800303e622ec0c4802b11ce496c2298c50805700843d081530d3622eca2681f3038200dc0c486290daa05843ba81eb10a605ec01087a102a60a74001802b2516255c02980f505aa) (ReplayFast.packedGroup 6 0x17438a828319d6084460d8c4108d6159c2b28561065a08140cf87870e7a0aa415386a3024d081605982d883e7178c45a859b0559069e2f18ea682f736e40f1805d00ea3a8c0488003057203467478e8d06e2384a03ac1e300e603e406684b701a21c2c7538075034e05ec20781bd04dd05ee3858695096e05ec3788653026d069e24c802a80eb03341698e990e16000c11384b7188209dc0d685d10bc601d49b1915507ea11dc84c40d18436033202ec0cd00e6078c06882c70c6a1f1c1138e971d1e033402e8c4105a209141208e99052e069a0f1c0cd02a60b1c066815301220b3c7518e8d1d12176c6dc8e91012208720ecc4ed1929074e04a801a834f0d740004179805a42520a4c40f0bd904c60ec8361000103e6098801a81a30e74108409184ae01ca037c249069500760ff8090801f082420c8957013212f42de8df080030dbc0a48c71034e0b544d68c71001e05e400081e1170a35f40e9806f01f233d45ed8cbb040e33c4272806f00060904143951f003a01c423f80cb070e4af411b401d8006007410385d1081e0c8c20c85eb1b1e3d64031831926ea03bc06885c308e60f842d2872f0af61e041aa81ee834f003ca4a81a716ad018e0c9802100c5069e0a482d518e105e60018c7503fe072ca9681f30256071c0d28091047600040f0800f067e1d0c214913b16f621843e6855d16fe2df411f90528293003c0a4823b18ea3ed45ab416f845e05dc1248106829331d40078fb516ae003c19f81fb188e0e2c00781af039204ac13681491fe6031c079840118d902462078204801f2b1c00782ef18e1003e5638091001d02766f8857b013a044a048c2a318820a84095818902de542c635846925920202007cac70bae0dbc0bc8c55034e0a6c007950b188231bc9f281e2801f079c158955b0282165c905800f01222b8462090750552000c18a42b199f6094c5bf42a3834e190463742a18396069e0f381a6803331040fb82a100f20062150c1f7039604fc62081c7088a07dc100429b838e0bbc63881cb025622143988044816302c42bd41a9803a008a0bcc1790352310411d8c7103ee00445ab8393128a33ec83381c683fb3c440fd41a982f231c417c81fb01c250c47888c7482df22140b7873107c607f20bccac702f231c20d3cc7504a62d5a0bcc00702f105c640c9119261205c207cc33107260f041728cff07260cc41e08815209a180c06588010186206488c881710760b949e781a9034e16c42d381a50f26073417c9309235e0afc2c2806b01fa03e414d8cf100ee0d0c724429b891e123431083d7104d091e20c84c0840b01fc2f641f3848e414c2f6849f093a103c368803f033105e61468179066207cc1028393128a218c09581c9034a3f5c67d420584762d5a0f9c1e1051a08ec0bc833103e608145bd822f02760f645c242058b16500c4358b850e8a44e4059869c83e707840bc858b06620e4c4a28863025607240d28fe1209a219ca0188470166150c0aa8cf082f3162c1c68331029e05e403381e1051a07cc11d8205098a135404280e516bd08161c6820483e70e34198910d03d204ac262808501ca07242e281f304c90a560728084851b053c0f0833104da04ac2eb816b051a04640e5428d83c20cc40a7826d02560512144c0f3241d0a1603194e902e509f620c84bc81ef03dc875409d81ee027213bc0f710fd09ce07b8f9884e303dc29041ad81ee06b204cc0f7013109be07b851c81eb03dc07a420981ee253208cc0f70411006e08c801a827704ec00d41398272006a126c36d0035025604a801a80fb01f400d42498a1a006a123c50b003508fe27f801a821b043400d410b8216006a087c10f0035021e043801a81cb039400d41f783ee006a0ffc1ff003501ee03d801a81bb037400d40df81be006a03cc07900350426084801a8477349400d41e38282078a118c23f076901460018050845f06f4138416f8afe05ba060c5cd018105de00181768447000c34240458006011210fc0030871032630f80c882ff000c0bf420780060f72101c003102507f6001883e83e706f424f41f1800621ba0f5c0030f510756001871c83a3000c22b41c5837a1e120dfc00311d106f600186d28377000c15e41b780061b3a04ec427013906b6213851e833f109c2cf419b884e10120ccc4270815065e2138406832b109c344406388c2018a0c9c45900c505ce22d806282c30fec031415f89f2018a0aec44b00c5055e226806282ab0fcc031414d87ee018a09dc50700c504e627d8062822f113c03141138886018a080c44100c503ee21f8062812b025403140ef8cee018a075c67300c503661fe806281a319f403140c588a6018a05fc44900c502ee228806280fb01f403140818102018a046c08d00c502ce2ca80628163107403140af8836018a055c74d05d50046008801a8147107c5e240a180061b9204dc29106fd023e00186b080ff018c288801a80ef140c031406d80da36c407d8db680db03f407f8e0a80d339c472480f91bed017e001846b011d00ae0208077142201b4834821319d600ac0278305051216ec0df81bd03de3e3a027c003052100ae03b806d19d62844020863b0fde09bc118906905ce084c010807f0056017c21f804f203e0f2422a81cb021a0ac2027c00305720af467582132aba013c2db85b90b7601a2027c0030a72)))) (q (q (ReplayFast.packedGroup 6 0x57c19481071ec1033e07981a2817f063407c815702ba00ac05f828105922344032813b01f6001c13784c30b86069c31986370f0d02fe07c80650056234409d817d031a0a4405f83cf058502fe07d815701b200fc1618e6f034e3344389826f09860b3409680ce80cb03e40aa813b000e09bc01580bf02ae05740be818d05260a440b08163042e03ec0cf828101b600540e48679203e01920cfc0f902aa04ec003826f0056055c0ae817d031a0a4c148816102c6085c07d82c7058a130c0eb85c502cf47840cf4163842e0b2416682cf05020a2c067c3290531019688484cd00ca058c0b380ce834f17149c981c88347001c137419f8232071a0c6c02b02a5062e1ca83de82fb03e40ae8157005651b401580f9017e03ec12b815702ba356c0ba817d06260d3a0becd911ae209a46ac413b827603e40ab802b02fa05fe1ce815282fb00ac07c815702ba04ec0bdc28100e504ee07c824d020e00ac07c80bf02ae03ec0ae813b02ee08ec0bd93952b660ca40ba8d5b28da365c189417b805603e40ab815d0272043409d823b05861a940a984c507c605ec162946d050203020bbd19b263d03e60bb80f9005623441618153188218cc34d8409033600fc0e581c9021a1714003943301460aa402240c197ea0aac2e685df10d220ec060848b12ee2fea0bdcef91c9639cc7db8dfb014a19c206dc5c50362036a0bbc00701f200ac468827081f305bc3198499081200fc0cd859327ca17a40ff931f221200ec00684c5005605dc000951d04b6416407c41778bd239ba034c069039505be01582c282cb0134204415b89ca076200ac015027a115209bc07b003504d624f85c90e52176207bc5d501ed00ae026802a81ef174408c40e780ae0262027c04f0aee15b407381350af2159c10b82c3007a04da073c135042e039c02781630aee486411d80f302b603dc73787090e26130207bc03701ee057c41e415b809e039c09a80f3042e0b5411d808f020e389c7378293006e156a09ac0e7009e3104a04855b007a054a073c0e7009a013c0b185770ace48640d7823b05aa054c01e800704de04d40ed81c6826b054c045809901ee09e403140e7809e04d402688cf009e059408f85790aee15b42b381af047617542e482f701ce085c0ad8f5681cf085c16a804d119e013c2bc85770ada159c0738037026f185c001829281cf08ec157827304de1c4c38a82c3026e00f484780e70c2d056e7378f371ec200dc1ad8617053a00020a3c04f026b076c8aa4127809a284208ecde70c8e3e52027c007009e337c08340ed919e4f9c1084041800e0104137404f835e3fcc076800b001a049c08e804f024e06bc7f980ed00160034477811d8baa051c7ab811d026a172417a860d21fd051e7f68f57026b03e4000412781da00fc0bf411d8002268408e40ed9fe6051c000812701da04d41bb40ed852203b43de8e26828f3d5c7b0812706b63cdc09ac1232121049e10c82172b9a00041b3812706ba0d6c79441278432085cae680011e620d9a08ecd9b06b6368a07ccf6106b63cda048c40f0b260662026c007008301040de8177093e080c96792a903920c04026840f020d01360de8041093e4aa411782030c6e1d04392952d259e072401f8eb120b60c042de8177077e15ec080804d05e607d2026c10702ed01060d1821f0c72049c02684930082024407c8077027605540d385d5035e4e7c2e440f98122087c0268041034618e40de83010332072c68985e902f605ba013c027023a04d411e87c48123087c0268041034618e46208091027600440cc40918346087c31c804d0082024406bc1e50b2e0662048cc41043e01343f782ef0082049c0d1863901ae025c22a809102aa40e40f9409183321d04392809081af087c02682ef034618e429f83010922041c0e2404d843e049c0d18639037a310425094b525d205fc43885b708da57242f4804d03ee37340c6818908d2062c06b87250e81035e0be809105061c540d6404d82fe06f443885e9296a068c026853d033e03e2026c21f037a52d40d184a108de11b42db887125d2049c0ad847b03a20814087810d0c72013408f813d20b6078a026d5c904ae00f431c8c41028e008c154873d0496108c0dc84030f3e035c1d0804c840b07440de817f10e217a4250846d03e7001c0d641e398820aa413a92030e4a10942bd41d182fe06f443885e901f107169cf81c4834f046415641a3837a1e248ef81a30bd2071a0d1c1bd08261e220bdc1c9039606bc2f4811882b706f41084127837a16f417384a081f31244083409b83aa026c1d6935681a347441cc40b585220002058c5ed1d3a13ac20740ad8a5a16f42e080b5004502460ad80b080eb0744000406d8276006a034c03f055901760368068809305ec07c8db900ba01d475180491d423a3412c86f31d4e1c541b98e9e811f000c15c4049834636e403a8ea300ba078c001804905720342024c1e3012201cc001822704523a9c0f0812700ea3a8c02e8db901f213140668c41042217c40568d691d1a384ca9581a700921914346802b1d361224310808f08fa221a0d3c5d119e601dc76a864d0c96185c84c80f481a31f1c04880d0824f03e40d381a303c601cc0bd8259044e08a407c8ea70e2a049c0f28597033237b2093c17b019a0844165807301f201d40bd81e304b208a411381f31d4e) (q (ReplayFast.packedGroup 6 0x1b49c280a1281e01da056c2ef0c0e14ac05683a119d603e439580a081f307ec05584eb081e0bbc0f685d100a215ec09281691be242646ea80ff01fa382207bc1fb009a056a07ac1fb009a131427684eb09ca052464a401b988201cc0e581c7003604dc08140ef83a601ca076c0ed06990326064944081db01341d58031067503ae1a8833b009a0734a2a823281cf0b3c04540bb8176001a06fc40f0325037637990b480771bcc01d40db8de609ba04dc6f30519000604d800081b310f400040d78de60c9a062c181000103061ac9394817f0d641e640bb8de61e92059c6f3129502b63d8800081573ffc00040a183d6000204fc0a10001027617d8000812f4d8c0004093a46a0002048d115000101de0ea800080df1dd4000406d836a0002034c6f3020d01961d6800080c30d641a1405d84f20b0a02dcdb51cce10c4735405780f60412024c40f02e500ee3258682804f108406f84bc8043046474e401583123a72006d31f0001001e005802b001a0054003803b00ba51b2003c00b002a003412b80650056001c30380210cb2195c127802700ae01240ba81f9030a05fa024c02b001a00540038021049e015c12882570016019402480bb01ae027a02bc257069e0bf2024c00b002a01940068257000e181c0158021049e009c32b82510cb2182c2bd81530f22047c22a4027805614b43c881528043002c015946d03ea06f4010400780160054006825700ca00ac18a8007286a51b43458027009207e406b818700ae310413340578af6027408994ad08120394594404980560054006800728da002c032831504ea14ac0a9804905ba014c055404980560054006868b28da50d400581f500ca1b4c20684090166044c4e6402780ca0d3c188874d138a0f82003c00b001a095c032802b062a08541f080070e9a5674a1e808a800f00ac005800d002a001c01381e100ca0c5410a83e10a5607d412b80490122018404986d308d61e04010872f060e05d2024c2e303c1009e0f085d105c5005600682570016019418b80270016019402484091e5a0052024c00d04ae00ac024868f03290126015800d04ae002c03280490d1e1a0a024c0c5002b00ac00a800d0c9e03ac0884027802a0034005802b007601741618fdd0e1e041a00ac02b087200ac00680151e5a193c12b82ef07a60d5c0c14015801a095c0058065062d003602b807705ae002c00681f5138a00ac18a806504ce02b414987fb05ba00540248329000e0784049802700e6041c0ff80210f02556c1ab83d30239012602b807705ae002c00681f500ca271416e829300560c54133801500e602b4013819b081a002400381e10126041c20781ff00c6106407a402780161b4c0fa4015801600ac13f82811fce00ec0298547088a115400a812300d2063cab581a1021203dc24b874f0269003601583150016019402b807705ae271416e87fb052602b402480dd00b60b0c006803f099a55ac2348159280e06640368eb10a5a048c08b8101034215ec9ca8ceb07423672006c02b00ae01dc4e282dd0ff602b402480dd01ca0b0c35281cb03fe042422a80970c0e01bc0778675020e00349ca8f60801b002c740800d015a015c03b87fb00ca00ac17c82f5043e066c514852f04ca377478a80271f1501be0ff83e3065201bc0a680eb01820aac5fa84e103c101be0ff819500de030415584db17e9025e005806500ee271402b82dd0092037422a81cb03fe00ac05680e50586002c04b814d0376041c51482651ee5025e0038ed480b70b0c2b285790ae2192c2d2885f0ea21ca439584f500b6072c003812903fe07dc67586610db5016e01f956b02420562024c0ad00ae01dc16b829305ba2714005806500560c5405f809702020364293804902aa058400a802304aa016c07680db0ae2192c2d280e72046070488440db80b6149c81690990b76059a06cc10100560b0c06c821f2ad50366005806500560b0c7be84bb01ea0024369840c812f00ac16180ad00ae01dc16b829305ba002c032809703360364365864d1da9025e005806500ae01dc16e82d7052602b405f802b138a0c5406d8097221207242e280e701ea12ec32682a881cf149c02d9099270a16943a840db807e0592024c49b00a6012205fc563022e036429d80bf039503660cd81992476002407a40bf8b26165c08c40ad80ae01dc16e8147028901de03b8083804200ac10f40778056054c00582cb0115015e015800b00ba015c162815280bb00ec041815280af01dc10a800b0056054c163805d08aa015c045405d8056054c16382c30016019414f8215017e091412184cd004611140568469033255ac034811f092e036402e80f7022602ec09a857a81b3025404240bf8056054c16382c300160a7c10a8073017e021402b84cd03e102fe02e818901cd01de1c5807700ff06bc027c04f039101de03b824f048a062c5da4077842a002c032802b00ee09049ca829102a501de1c5832907de0bea032c6330c5a07d2005c16f017e0f3c005806505aa03e403f8323001203d403b956b039617a40ab8e6e817f019416a80f900ee02fc0ae81570056058406c80db031a085c1498015004656b423240db81f2019403b817681b317a40a980cf873a05ea05fc2ef00cb05f409d80f902ba055c015818d05260a4403288d1017e0b1c140816f079e002406782cb01ea) (ReplayFast.packedGroup 6 0xc02e8091009e0114026823b00d303ac076825306890176026841280b701d408c404f809a05ac022811900ea013c005876b009a05ac0228119035e036c19d85cd0b164ff48428867067a038c14483a2809f002c026816b008a046403a80db0472002c3a18591035e173497d838b009d013602281ed00b50116005804d008a45540e38097039601a40d2876b0256148c2e7815d00f20d441d1805d100e335c425407980160134022915500d2173c29181c7034a025c3b5815d039604ac1de839b00ba03dc09b807100e708fc74e406980160e041de834880bb0c8c0a440458472002c07a816b009a27249fe8869202a17348aa81c7012e072c02292ff02561cc49c3834880af000406c404d809a3104a859155270254b40e581bf099a015c02dc5d702c1015e00580db08263b04111804101e2028a026cc412a16072c266804d00f601ca026d50b1882072c10084cc802301e4100400b8226017411d800b020e002c008810505de02b419f805d003a03141c880478ed6034a005c011008e024c177810305de03fc3a1805d03fe031443c80c700160332023c14b008e4884034404780220174062809f014209ac07d4011802203e47da806880230174023811100220402023c52f008e059407c401198820042023c06d0bae01740e381f702c5002e0ff800a806703840ad402d807e0132012c3230565002e02b8072800b000c04780af0cba0014771800b1dc200b46e18431027204ec012810d011e0b1c0bd40258006002c7708dc31dda1e047758e191ae235cc72f80cd004a1eec41180331cf23d743be8eec805b001404780af1dc6043c7444005800a02bc718802d1b5e043c709402d800600140578e31001638bc21882690442011c703810d1c250016001865d005a001404480e7000d001600180df000600b400580a500b60014733810d1d35016e047865d04d251b41638db4800b0294002865d000600b400580cf0862016c0868db8819f000c04782211b6a0434067402d800600b405780fd000a029412e81170216037208bce69058e3c1a07ec00301bf187ca1f40dd821e394a057c0af01ba000c04780df010638bc770800f0c3e510473381091d35037e06e8003011e0c34262800f01ce38dc7748de30ce200143f440dd815e098c0b78f66815f098c26280af02860b3c7368fc71c6902be215861d061a000c06f8e370006023c30e842b01ba0f8c262865d015d037e0078483005e3fea06ece3b1dda00b4007900a815f02bc06f8412815f02bc20c80dc818b07fc04b40c3881e0c8c20c806280d7026c062807480971d1440c88610252205440080c32232205c80a883b001e053c2c888df02e247147f182ff11b601ac08b811d0e461eac02583da818b03141999520818b031417789dd0385031616a812f1655026e02e809b0b9a003c3ed8074813701740af8867209a175c001841301fa07f404d8091818a024207ec00307160e3404ec06f0139026e8818b6680bb017407e809b001e06441ca81fd020d026e03a838d013607f4070810281fb024c07e805d05de0b5405684b3020d03f6177805d29ea200c081405d80ba03f408082ef012503f607e805d0202027c070814d01f1037606e81fa8137026c0fd40b1816207ea026c04d032d018e026806282cf01341424165809a0d1a06bc0d703f5058e026823482c301341ea415f863e07ea0aec4a903f5050e0a181fa82b701345144159854a07ea0abc37903f5038e07181fa82ab01341e540d381a607ea0a6ccb303f5051e0ee81fa828b26040fd413b809a233a09bd4df03f504d69fa81fa825b0134a584129a27607ea092c04d272504869a181fa823f013480f411d8cc607ea08bc65f03f5044e02683b4822301346494107809a2e72082c04d1731040e0268b188203013456640ff809a241207ec04d18b503ee0268cc481ef13740fd40f589c207ea06dc4e503f502ee37e81fa81671c040fd40ad809a2a52049c04d1929017602e8069809a326202ec05d05aa02b4026806880bb013402e816b001e024c6628cc70166162c2f0811927fe2db2049c1fb009a036c05d859102d6003c07a811901ee17844359119012603e60268b5c81270cfca3d88450256024a07bc04d173251ec04f40f5809a07ec7fe80da817701340078d4701763ff45ce40bb83d2027a059c04d03f63314663833f188e02ae1c5807e80bb003c74e805d0156013464c80ad92e6027a055c04d198e07b4034d49516d901760fd800f00d23dca007c003009a07ec07a84eb09ca03dc0f682ef015a106400783a7120a249ca4a89d2801f01340fd84c509d603dc207806301ea003c05985eb01561e0402e40b3898a0abc0fd84eb098a03dc024802b01ea07b417780ad01660fe415940b383f6013427584c501ee01240b68006801f01340fd84c509d6103c03181ed05de02b42e8800f009202cc05d400f83f613ac262800f007200dc01dcf7d05660fe413e400f83f613ac262800f12ae00ec13e862b0c524aa2056c04d070607ea055c04d03f6131427580f7081e018c32e84e505de03d40f684d9015602b407d839101f2031c13e824725521b5c35286ff0b4503ee026837d076655fc1d740f9809a08c4026952122c62e72056c04d192102ae02681fb098a13ac207806305de07b42e880ab036e02b402f864901f216f4159838281f3))) (q (ReplayFast.packedGroup 6 0xe2c003881502e201c4002800f0006000400b80190716001c036817100e2001440a800d00de002c1c5814700ca2dba007c147174500360018001002e01b400c838b001e00840068007102a05c43608071000a328200bc003002e006603480090006003c190400d802200c4001c001001a000c00c801b00561dac0138cd28037000400180190056000c017800d18c90066008805b012d000e001800d047600641dd822b00c201bc02b40198006027411d8413001a03047b0400d8046056c000800d013e00b400d401182d60006000801100322a2a00bc01f00c1004616a80230476006403a8025002e01fc1c58011163e2b9a012c01915a5008e8998ffd082608ec020823b001e3dca00cc00100320bbc01940198032027c070800d003700945b34019803203840178b548003006c01a8003004601bc0368000804700340114035803607340ad401b8bae006c1778035013e028457382df0742216a002c323000900d600f82ef25e62b12018c01f0741004603580108017012c005402f81360042016c1e9002100ae4b98010803f004400f800a80533a140084027988a0042012cd930021008e471801080430ef4005401b8062002a00bc5cd0015005619f8010802703dc005400d81ea002a004c3910021001e1e08010800b002c00380db1ee6001416a8412800b002c00a80210832001c06d8023088e00140068f7d004a09f49ba81cf05810016002800700420054011840f0832174c01380090026005c00d84370092059c08f862d0a4e00a40f793451cb2017a014c01115162d9c2598b548037001c00a8023004205242078419086a014c03980630042006c13e4027801600440038021002a008c207841901b60014061802702e600dc04c827b1d0a546a013c007002a008c01080c30006009c01f813d188206a2011c05d0015005600580210832001c06d81e5004605cc00a8021083207940118173011a02040144023804600840f2841900c6009e09380210c5a049401d402380420504015803a8043002c003802101c2036c0028023005637345b083e51ec5008e005800700420384177800516c61734090886d113221ac4198587000605ac06d80271b9a2d841f292c91df639340ac812b02f22cbc7be81c90236010c01181b308420d02013c021004e05040164027801600440028007004203841778b630b9a048443588330b0e0f8c0ac8b2f010621b444c8f7d0046158c570809b16a9008e005800701b612ec25e86d7059e06740594021800e00140108023000a001c01080270016004456980db00fe0e2c0748ffd0741009e003800500423ff40038005004202ac00880070f26051463240218016036c010800b0022007c00580111d0a036c6758f3c804707b4058401b845a1c1c13092a8800f008c00d80068047310400d80ef052a006c04a803900fa042422a827d2b9241dc954401b801603dc7b9841303fe006a002c027006a00bc027802301ca002c16181b701ee054c0028003010a020c0228eff1c9e032473a40238016004401382c3006a054c002802f009e01543be80f700061a9462080e5010a019c043807b08aa008c36b80bb1126227482688371d06431405a40238ba600f481e84c10aea008c091841f00a1015600580f71ee5013e00580f705861e047b9402f804e00d4003c01d000e104c82b800a800f054c0018083000e0212013c02b006a00bc7be802719a2250462085d300aa00e414a4045845a1a1a017c00b006a00bc02280ee805f002c01a81ff005e03d43fc402f805e3dca01ec569120d00be00585d3006a07dc0e09019009e002c04780031ec63d346c78d8d1c623c7401784870902029c3be8781017a1edc3fb803d1ede04b47348f631ee2188c78e8f4d01ae016201ec691213601dc14740358016036c01a803d0056013e0278e30807b0044005803501b6023c0158f4d1b1a3d8c7188f1d07ae02dc05c84870902083c01e8e7f1efa00341c781ab06ca01dc42c82ed018e032c3eb827d218a0f940a8813280ef00440d58ccd06ca4bba01ec00b0022036c01a8635042601dc01e85c308d601bc20f838f26ea3d6201ec03d011e084c03c81230cf101e600580db1e3a3d340988f3280ef002c06d8003011e3c740158f631e9a3a740e68e690116062408c90191ee61e047b894a50c4601660548af51e6500d601a800b01b604540a980831bba097c003c2cf000d00d600580db1ec60b0c0a9800b0022036c7718035022a3d3402c8f59071e3dcc3c08f711022089202cc00b01b604547718f4d0636004400580db022a38c424084870d363b8c01a820b0c4e0f5c6c68f4d0356096c1068e690fc21f9c1c288a102a243143eb904d10b2219c1b1876d0ede048479985f9006218f439b8f710c620162039c247097e08240c48f7c80d301b403b405d81b60082027c00b2a223db2026c1ff00e5011607b8e9c8023013c00882ef03ce01a40264011808a0da4320801100ba0bbc11c800b0022036c026814d00f24c0c43390e5068a01340d7853703be03cc068405d85de01341c4814d00f20d2492e839e8023542c0e381cb0362017409f8c410022008a02ec00b0476013402280bf00ba0dd42e680f501aa0dea03cc00b0b9a119c09a405d8bae0552027c04506d101360228075009a175c1778154809b01b4037800300030364000800c808b) (q (ReplayFast.packedGroup 1 0x60018001000a031400e8013000e008402681571941001e0008003000a00740628b67002a002402340058022003401480030002003400b806d0032) (ReplayFast.packedGroup 0 0x82d50005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35641 : (runProg 6 (evenMask 217) (s35641,get4 s35641 0) p35641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h26 h63 h64 h70 h78 h87 h88 h90 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s35641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u78 Z819 78),Z4775,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1775,(R Z5412 u124 124),Z1775,Z1775⟩,⟨(R u113 Z2509 113),(R Z6873 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z176,Z3800,Z176,Z176⟩,⟨(R Z1038 u88 88),Z4894,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1950,(R (R Z5613 u26 26) u90 90),Z1950,Z1950⟩,⟨(R Z2675 u124 124),(R (R (R Z7237 u24 24) u64 64) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z375 u16 16),Z4084,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1384,Z5016,Z1384,Z1384⟩,⟨Z2085,(R Z5747 u124 124),Z2085,Z2085⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7485 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z594,(R (R Z4448 u26 26) u90 90),Z594,Z594⟩,⟨Z1518,Z5263,Z1518,Z1518⟩,⟨(R u43 Z2244 43),(R (R Z6454 u24 24) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3195 126),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z906,Z4802,Z906,Z906⟩,⟨(R u107 Z1828 107),Z5450,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R (R (R Z6959 u24 24) u70 70) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z192,Z3847,Z192,Z192⟩,⟨Z1093,Z4941,Z1093,Z1093⟩,⟨(R (R Z1994 u70 70) u110 110),(R (R (R Z5635 u26 26) u90 90) u124 124),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u113 Z2720 113),(R (R (R Z7339 u16 16) u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4212,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,(R Z5039 u124 124),Z1404,Z1404⟩,⟨Z2101,(R Z5776 u124 124),Z2101,Z2101⟩,⟨(R u49 Z2898 49),(R (R Z7574 u24 24) u88 88),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z616,(R Z4504 u124 124),Z616,Z616⟩,⟨Z1599,Z5293,Z1599,Z1599⟩,⟨(R u45 Z2298 45),(R (R Z6600 u64 64) u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,(R Z7758 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z967 87),(R (R Z4834 u26 26) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1866,(R Z5485 u124 124),Z1866,Z1866⟩,⟨(R u49 Z2578 49),(R (R Z7002 u70 70) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3883,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4962,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2047,(R Z5669 u124 124),Z2047,Z2047⟩,⟨(R u126 Z2771 126),(R (R Z7387 u16 16) u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4320 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1433,(R (R Z5209 u26 26) u90 90),Z1433,Z1433⟩,⟨(R Z2202 u110 110),Z5819,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7648 u24 24) u88 88),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u78 Z698 78),Z4601,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5346 u26 26) u90 90),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2324 109),Z6779,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,Z7834,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z998,Z4868,Z998,Z998⟩,⟨Z1888,(R (R Z5593 u26 26) u90 90),Z1888,Z1888⟩,⟨Z2637,(R (R Z7108 u24 24) u88 88),Z2637,Z2637⟩⟩,⟨⟨(R u87 Z334 87),Z4020,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1267,Z4996,Z1267,Z1267⟩,⟨Z2063,Z5717,Z2063,Z2063⟩,⟨(R u63 Z2804 63),(R (R Z7427 u24 24) u88 88),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4424 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1471,(R (R Z5241 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u107 Z2227 107),(R (R (R Z6054 u24 24) u70 70) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3077 u64 64),(R (R (R Z7666 u24 24) u64 64) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z774,(R Z4712 u124 124),Z774,Z774⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5375,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6825 u24 24) u88 88),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z828,(R Z4781 u124 124),Z828,Z828⟩,⟨Z1780,(R (R Z5434 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z6891 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z180,Z3811,Z180,Z180⟩,⟨(R Z1063 u23 23),Z4922,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1962,(R (R Z5619 u26 26) u90 90),Z1962,Z1962⟩,⟨(R Z2679 u124 124),(R (R (R Z7295 u16 16) u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z384,Z4098,Z384,Z384⟩,⟨Z1389,Z5022,Z1389,Z1389⟩,⟨Z2089,Z5757,Z2089,Z2089⟩,⟨Z2868,(R (R Z7507 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z602,(R (R Z4454 u26 26) u90 90),Z602,Z602⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z5270,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u43 Z2248 43),(R (R Z6462 u24 24) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7711 u64 64),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,Z4807,Z922,Z922⟩,⟨Z1847,Z5457,Z1847,Z1847⟩,⟨(R u113 Z2549 113),(R (R (R Z6972 u24 24) u70 70) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3859,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1102,Z4946,Z1102,Z1102⟩,⟨(R Z2017 u47 47),(R (R Z5643 u26 26) u90 90),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2746,(R (R Z7353 u16 16) u94 94),Z2746,Z2746⟩⟩,⟨⟨Z455,Z4224,Z455,Z455⟩,⟨Z1410,Z5047,Z1410,Z1410⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5790,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2930 113),(R Z7587 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u45 Z633 45),Z4536,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1604,(R Z5300 u124 124),Z1604,Z1604⟩,⟨(R u45 Z2306 45),(R Z6672 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R Z7777 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z971,Z4841,Z971,Z971⟩,⟨Z1874,Z5494,Z1874,Z1874⟩,⟨(R u113 Z2602 113),(R Z7010 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z302,Z3976,Z302,Z302⟩,⟨(R u87 Z1187 87),(R (R Z4981 u26 26) u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2051,Z5687,Z2051,Z2051⟩,⟨(R u126 Z2775 126),(R (R Z7396 u16 16) u64 64),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z512,Z4328,Z512,Z512⟩,⟨Z1447,Z5214,Z1447,Z1447⟩,⟨(R Z2206 u110 110),(R Z5832 u124 124),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R (R Z7652 u24 24) u88 88) u94 94),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R Z4612 u124 124),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1661,Z5352,Z1661,Z1661⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z6794 u24 24) u88 88),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3418⟩⟩,⟨⟨⟨Z146,Z3759,Z146,Z146⟩,⟨Z1005,Z4872,Z1005,Z1005⟩,⟨(R u45 Z1898 45),(R (R Z5599 u26 26) u90 90),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2646,(R (R Z7112 u24 24) u88 88),Z2646,Z2646⟩⟩,⟨⟨Z341,(R Z4040 u124 124),Z341,Z341⟩,⟨Z1293,Z5002,Z1293,Z1293⟩,⟨Z2067,(R Z5722 u124 124),Z2067,Z2067⟩,⟨Z2819,(R (R Z7431 u24 24) u88 88),Z2819,Z2819⟩⟩,⟨⟨Z559,(R (R Z4428 u26 26) u90 90),Z559,Z559⟩,⟨Z1483,Z5247,Z1483,Z1483⟩,⟨(R u107 Z2232 107),(R (R (R Z6246 u16 16) u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u78 Z805 78),(R (R Z4738 u26 26) u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1748,Z5383,Z1748,Z1748⟩,⟨Z2481,Z6841,Z2481,Z2481⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4790,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1789 43),(R (R Z5438 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R (R Z6919 u16 16) u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z184,Z3825,Z184,Z184⟩,⟨(R u87 Z1070 87),Z4927,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1969,(R (R Z5625 u26 26) u90 90),Z1969,Z1969⟩,⟨(R u49 Z2694 49),(R (R Z7323 u16 16) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4112 u124 124),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1393,(R Z5026 u124 124),Z1393,Z1393⟩,⟨Z2093,Z5763,Z2093,Z2093⟩,⟨Z2878,Z7546,Z2878,Z2878⟩⟩,⟨⟨Z607,(R (R (R Z4459 u26 26) u90 90) u124 124),Z607,Z607⟩,⟨(R u63 Z1576 63),(R Z5274 u124 124),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u43 Z2252 43),(R (R Z6474 u24 24) u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7740 u64 64) u94 94),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3653,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z933 u90 90),(R (R Z4826 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1853,(R Z5461 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2553 113),(R (R (R Z6976 u24 24) u70 70) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1112,(R (R Z4953 u26 26) u90 90),Z1112,Z1112⟩,⟨(R Z2022 u47 47),Z5654,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2759 u62 62),(R (R Z7362 u16 16) u94 94),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4242 u124 124),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1419,Z5197,Z1419,Z1419⟩,⟨Z2175,Z5798,Z2175,Z2175⟩,⟨Z2946,(R Z7611 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4544 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1612 87),(R (R Z5314 u26 26) u90 90),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2310 45),(R Z6723 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,(R (R Z7793 u64 64) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3712,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z981 87),Z4851,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1878,(R Z5500 u124 124),Z1878,Z1878⟩,⟨(R u113 Z2612 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z318,Z3991,Z318,Z318⟩,⟨(R u87 Z1191 87),(R (R Z4985 u26 26) u90 90),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2055,Z5698,Z2055,Z2055⟩,⟨Z2779,(R (R Z7411 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z525 43),Z4350,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5218,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2214 43),(R Z5847 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7656 u24 24) u88 88) u94 94),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4636,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1674 u94 94),Z5364,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6817 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3437⟩⟩,⟨⟨⟨Z159,Z3763,Z159,Z159⟩,⟨Z1018,Z4878,Z1018,Z1018⟩,⟨(R u109 Z1925 109),(R (R Z5603 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2651,Z7146,Z2651,Z2651⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4070 u26 26) u90 90),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1302 u90 90),Z5006,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2077,(R Z5729 u124 124),Z2077,Z2077⟩,⟨(R Z2834 u127 127),Z7448,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4432 u26 26) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1507,Z5252,Z1507,Z1507⟩,⟨(R u107 Z2236 107),(R (R Z6302 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7676 u24 24) u88 88),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z810,Z4743,Z810,Z810⟩,⟨Z1756,(R Z5387 u124 124),Z1756,Z1756⟩,⟨(R Z2485 u110 110),(R Z6851 u94 94),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4795,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),Z5446,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),(R (R (R Z6934 u24 24) u70 70) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z188,Z3829,Z188,Z188⟩,⟨Z1077,Z4932,Z1077,Z1077⟩,⟨Z1981,(R (R (R Z5629 u26 26) u90 90) u124 124),Z1981,Z1981⟩,⟨(R u113 Z2713 113),(R (R (R Z7335 u16 16) u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z4203 u26 26) u90 90),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1398,(R Z5033 u124 124),Z1398,Z1398⟩,⟨Z2097,Z5770,Z2097,Z2097⟩,⟨(R Z2889 u88 88),(R (R (R Z7569 u24 24) u88 88) u94 94),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z612,Z4484,Z612,Z612⟩,⟨Z1584,Z5287,Z1584,Z1584⟩,⟨(R u107 Z2273 107),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3306 126),Z7746,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z958 u23 23),(R (R Z4830 u26 26) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1861,Z5477,Z1861,Z1861⟩,⟨(R u113 Z2557 113),(R (R (R Z6980 u24 24) u70 70) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z260,Z3875,Z260,Z260⟩,⟨Z1128,Z4958,Z1128,Z1128⟩,⟨Z2038,Z5658,Z2038,Z2038⟩,⟨Z2764,(R (R Z7376 u16 16) u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z486 78),Z4296,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1423,Z5201,Z1423,Z1423⟩,⟨Z2179,(R Z5804 u124 124),Z2179,Z2179⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R (R Z7643 u24 24) u88 88) u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u109 Z659 109),Z4572,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1626,(R (R Z5342 u26 26) u90 90),Z1626,Z1626⟩,⟨(R u109 Z2320 109),(R (R (R Z6767 u16 16) u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,(R Z7822 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z991,Z4859,Z991,Z991⟩,⟨Z1884,(R (R Z5589 u26 26) u90 90),Z1884,Z1884⟩,⟨(R u113 Z2617 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z330,(R (R Z4000 u26 26) u90 90),Z330,Z330⟩,⟨(R (R u87 Z1197 87) u88 88),Z4991,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2059,Z5710,Z2059,Z2059⟩,⟨(R u63 Z2789 63),(R (R Z7423 u24 24) u88 88),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4358 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1466,(R (R Z5237 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u43 Z2223 43),(R (R Z5982 u24 24) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3068,(R (R Z7661 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z752,(R Z4684 u124 124),Z752,Z752⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5369,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z6821 u24 24) u88 88),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3463⟩⟩,⟨⟨⟨Z172,Z3773,Z172,Z172⟩,⟨Z1031,Z4884,Z1031,Z1031⟩,⟨Z1939,(R (R Z5609 u26 26) u90 90),Z1939,Z1939⟩,⟨Z2666,(R (R Z7190 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨Z354,Z4077,Z354,Z354⟩,⟨Z1360,Z5012,Z1360,Z1360⟩,⟨Z2081,Z5739,Z2081,Z2081⟩,⟨Z2846,(R Z7467 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4440 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1514 u94 94),Z5259,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2240 107),(R Z6400 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3151 109),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 Z815 78),Z4769,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1771,(R Z5394 u124 124),Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z6859,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z821,Z4776,Z821,Z821⟩,⟨Z1777,(R (R Z5431 u26 26) u90 90),Z1777,Z1777⟩,⟨(R u113 Z2510 113),(R Z6877 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z177,Z3803,Z177,Z177⟩,⟨(R Z1040 u88 88),(R Z4895 u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1956,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1956,Z1956⟩,⟨(R Z2676 u124 124),(R Z7256 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4088,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1385,Z5017,Z1385,Z1385⟩,⟨Z2086,Z5753,Z2086,Z2086⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7502 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z596,(R (R Z4450 u26 26) u90 90),Z596,Z596⟩,⟨Z1521,Z5264,Z1521,Z1521⟩,⟨(R u43 Z2245 43),(R (R Z6456 u24 24) u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7695,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z907 u26 26),Z4804,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1830 107),(R Z5451 u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),(R (R Z6962 u70 70) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z193,Z3848,Z193,Z193⟩,⟨Z1095,Z4943,Z1095,Z1095⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R Z5638 u26 26) u90 90),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u113 Z2726 113),(R (R (R Z7340 u16 16) u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4216,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,Z5042,Z1407,Z1407⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5780 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),(R (R Z7575 u24 24) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z617,Z4516,Z617,Z617⟩,⟨(R u87 Z1600 87),(R Z5295 u124 124),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2299 45),(R Z6626 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3321,(R Z7765 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3682,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u87 Z968 87),(R (R (R Z4835 u26 26) u90 90) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1867,Z5489,Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R (R Z7004 u70 70) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3884,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R Z4963 u124 124),(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2048,Z5675,Z2048,Z2048⟩,⟨Z2772,(R Z7389 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z500,Z4324,Z500,Z500⟩,⟨(R Z1435 u26 26),Z5210,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R Z2203 u110 110),(R Z5820 u124 124),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R Z7649 u24 24) u88 88),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z4603,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z5347 u26 26) u90 90),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2325 109),(R (R Z6781 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3399,(R Z7836 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z999,Z4869,Z999,Z999⟩,⟨Z1889,(R (R Z5594 u26 26) u90 90),Z1889,Z1889⟩,⟨Z2639,(R (R (R Z7109 u24 24) u88 88) u94 94),Z2639,Z2639⟩⟩,⟨⟨Z335,Z4032,Z335,Z335⟩,⟨(R Z1278 u26 26),Z4997,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2064,Z5719,Z2064,Z2064⟩,⟨(R Z2810 u23 23),(R (R Z7428 u24 24) u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4425 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1473,(R (R Z5242 u26 26) u90 90),Z1473,Z1473⟩,⟨(R u107 Z2228 107),(R (R (R Z6056 u24 24) u70 70) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3078 u64 64),(R (R Z7667 u24 24) u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z775,Z4734,Z775,Z775⟩,⟨Z1731,Z5378,Z1731,Z1731⟩,⟨Z2478,(R (R Z6826 u24 24) u88 88),Z2478,Z2478⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4786 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1781,(R (R Z5435 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u113 Z2514 113),(R Z6893 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z181,Z3820,Z181,Z181⟩,⟨(R Z1064 u23 23),(R (R Z4924 u26 26) u90 90),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1964,(R (R Z5620 u26 26) u90 90),Z1964,Z1964⟩,⟨(R Z2680 u124 124),(R (R Z7298 u16 16) u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z386,Z4104,Z386,Z386⟩,⟨Z1390,Z5023,Z1390,Z1390⟩,⟨Z2090,(R Z5758 u124 124),Z2090,Z2090⟩,⟨Z2869,(R (R Z7508 u24 24) u88 88),Z2869,Z2869⟩⟩,⟨⟨Z603,(R (R Z4456 u26 26) u90 90),Z603,Z603⟩,⟨Z1572,Z5271,Z1572,Z1572⟩,⟨(R u43 Z2249 43),(R (R Z6464 u24 24) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7722 u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z930 u90 90),Z4808,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1849,Z5458,Z1849,Z1849⟩,⟨(R u113 Z2550 113),(R (R (R (R Z6973 u24 24) u70 70) u88 88) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3860,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1103,Z4947,Z1103,Z1103⟩,⟨(R Z2018 u47 47),(R (R (R Z5644 u26 26) u90 90) u124 124),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2750,(R Z7354 u16 16),Z2750,Z2750⟩⟩,⟨⟨Z459,Z4232,Z459,Z459⟩,⟨Z1411,(R Z5048 u124 124),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5791,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7596 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4541 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1606 87),Z5303,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2307 45),(R Z6685 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3326,(R (R Z7781 u64 64) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3707,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z972,(R Z4846 u124 124),Z972,Z972⟩,⟨Z1875,Z5495,Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z305,Z3984,Z305,Z305⟩,⟨(R u87 Z1188 87),(R (R Z4982 u26 26) u90 90),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2052,Z5688,Z2052,Z2052⟩,⟨Z2776,(R (R Z7399 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u43 Z519 43),Z4338,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1456,Z5215,Z1456,Z1456⟩,⟨(R u43 Z2210 43),(R Z5840 u124 124),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R (R Z7653 u24 24) u88 88) u94 94),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z4624,(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨Z1670,Z5353,Z1670,Z1670⟩,⟨(R u45 Z2330 45),Z6796,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3432⟩⟩,⟨⟨⟨Z152,Z3760,Z152,Z152⟩,⟨Z1009,(R Z4873 u124 124),Z1009,Z1009⟩,⟨(R u45 Z1905 45),(R (R Z5600 u26 26) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2647,(R (R Z7113 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u87 Z342 87),Z4056,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1296,Z5003,Z1296,Z1296⟩,⟨Z2068,Z5726,Z2068,Z2068⟩,⟨(R u87 Z2820 87),(R (R Z7432 u24 24) u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z565,(R (R Z4429 u26 26) u90 90),Z565,Z565⟩,⟨Z1492,Z5248,Z1492,Z1492⟩,⟨(R u107 Z2233 107),(R Z6270 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R Z7673 u24 24) u88 88),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u78 Z806 78),Z4740,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1749,Z5384,Z1749,Z1749⟩,⟨(R Z2482 u110 110),Z6843,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4791,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1801 43),(R (R Z5439 u26 26) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2518 113),(R (R (R (R Z6920 u16 16) u24 24) u70 70) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z185,Z3826,Z185,Z185⟩,⟨(R u87 Z1071 87),Z4928,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1970,(R (R Z5626 u26 26) u90 90),Z1970,Z1970⟩,⟨Z2705,(R (R (R Z7332 u16 16) u24 24) u88 88),Z2705,Z2705⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4194,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1394,Z5029,Z1394,Z1394⟩,⟨Z2094,Z5764,Z2094,Z2094⟩,⟨Z2880,(R Z7551 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z608,(R (R (R Z4460 u26 26) u90 90) u124 124),Z608,Z608⟩,⟨Z1578,Z5281,Z1578,Z1578⟩,⟨(R u107 Z2269 107),(R (R Z6476 u24 24) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7741,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z934 u90 90),(R (R Z4827 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1856,Z5473,Z1856,Z1856⟩,⟨(R u113 Z2554 113),(R (R (R Z6977 u24 24) u70 70) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1113,Z4954,Z1113,Z1113⟩,⟨Z2023,Z5655,Z2023,Z2023⟩,⟨(R Z2760 u62 62),(R Z7370 u16 16),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4244 u124 124),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1420,Z5198,Z1420,Z1420⟩,⟨Z2176,(R Z5799 u124 124),Z2176,Z2176⟩,⟨Z2949,(R (R Z7637 u24 24) u88 88),Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4558,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1615 87),(R Z5324 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2311 45),(R (R Z6730 u64 64) u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3352,(R Z7802 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z982,Z4853,Z982,Z982⟩,⟨Z1879,(R Z5503 u124 124),Z1879,Z1879⟩,⟨(R u113 Z2613 113),(R (R (R Z7056 u16 16) u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z3997 u26 26) u90 90),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1194 87),(R (R Z4986 u26 26) u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2056,(R Z5699 u124 124),Z2056,Z2056⟩,⟨(R u126 Z2780 126),(R Z7414 u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u43 Z530 43),Z4352,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5219 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2216 43),(R Z5854 u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3056,(R (R (R Z7657 u24 24) u88 88) u94 94),Z3056,Z3056⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4638 u124 124),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5365,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6818 u24 24) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3439⟩⟩,⟨⟨⟨Z160,Z3764,Z160,Z160⟩,⟨Z1019,Z4879,Z1019,Z1019⟩,⟨(R u109 Z1930 109),(R (R Z5604 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2660,(R Z7151 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4072 u26 26) u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1304 u90 90),Z5007,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2078,Z5732,Z2078,Z2078⟩,⟨Z2840,(R Z7452 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4434 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1509,Z5253,Z1509,Z1509⟩,⟨(R u107 Z2237 107),(R (R Z6304 u24 24) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z812,Z4746,Z812,Z812⟩,⟨Z1768,Z5391,Z1768,Z1768⟩,⟨(R u49 Z2491 49),(R (R Z6855 u64 64) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,(R Z4796 u124 124),Z883,Z883⟩,⟨(R u107 Z1818 107),Z5447,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),(R (R Z6937 u70 70) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z3830,Z189,Z189⟩,⟨Z1078,Z4933,Z1078,Z1078⟩,⟨(R Z1990 u110 110),(R (R Z5632 u26 26) u90 90),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2714 113),(R (R (R Z7336 u16 16) u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,(R (R Z4204 u26 26) u90 90),Z406,Z406⟩,⟨Z1399,Z5036,Z1399,Z1399⟩,⟨Z2098,(R Z5771 u124 124),Z2098,Z2098⟩,⟨(R Z2890 u88 88),(R (R Z7571 u24 24) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z613,Z4485,Z613,Z613⟩,⟨(R u63 Z1585 63),Z5288,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u107 Z2275 107),(R Z6530 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3310,(R Z7747 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z959 u23 23),(R (R Z4831 u26 26) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1862,(R Z5478 u124 124),Z1862,Z1862⟩,⟨(R u113 Z2558 113),(R (R (R (R Z6981 u24 24) u64 64) u70 70) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z263,Z3880,Z263,Z263⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z4959,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z2043,(R Z5660 u124 124),Z2043,Z2043⟩,⟨(R u126 Z2768 126),(R Z7377 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z489,(R (R Z4317 u26 26) u90 90),Z489,Z489⟩,⟨Z1430,Z5203,Z1430,Z1430⟩,⟨Z2196,Z5807,Z2196,Z2196⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z7644 u24 24) u88 88),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4580 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R Z5343 u26 26) u90 90),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u109 Z2321 109),(R Z6771 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,Z7825,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,Z4861,Z992,Z992⟩,⟨Z1885,(R (R Z5590 u26 26) u90 90),Z1885,Z1885⟩,⟨Z2626,(R Z7064 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z331,Z4004,Z331,Z331⟩,⟨(R (R u87 Z1198 87) u88 88),Z4992,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2060,Z5712,Z2060,Z2060⟩,⟨(R u63 Z2792 63),(R (R Z7424 u24 24) u88 88),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4359 u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1467,(R (R Z5238 u26 26) u90 90),Z1467,Z1467⟩,⟨(R u43 Z2224 43),(R (R Z5984 u24 24) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3073 u64 64),(R (R Z7662 u24 24) u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z755,Z4696,Z755,Z755⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5370 u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6822 u24 24) u88 88),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3464⟩⟩,⟨⟨⟨Z173,Z3774,Z173,Z173⟩,⟨Z1035,Z4885,Z1035,Z1035⟩,⟨Z1943,(R (R Z5610 u26 26) u90 90),Z1943,Z1943⟩,⟨Z2667,(R (R Z7215 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨Z357,Z4079,Z357,Z357⟩,⟨Z1381,Z5013,Z1381,Z1381⟩,⟨Z2082,(R Z5740 u124 124),Z2082,Z2082⟩,⟨Z2852,Z7468,Z2852,Z2852⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4442 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1515 u94 94),Z5260,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2241 107),(R (R Z6402 u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3185 126),(R (R Z7682 u24 24) u88 88),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z4771 u26 26) u90 90),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1772,(R Z5400 u124 124),Z1772,Z1772⟩,⟨(R u113 Z2506 113),(R Z6862 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z822,Z4779,Z822,Z822⟩,⟨Z1778,(R (R Z5432 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z6880 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z178,Z3806,Z178,Z178⟩,⟨(R Z1041 u88 88),(R Z4898 u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1960,(R (R Z5617 u26 26) u90 90),Z1960,Z1960⟩,⟨Z2677,(R Z7289 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4090,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1387,(R Z5018 u124 124),Z1387,Z1387⟩,⟨Z2087,Z5754,Z2087,Z2087⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z7503 u24 24) u88 88) u94 94),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z597,(R (R Z4451 u26 26) u90 90),Z597,Z597⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R Z5265 u124 124),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u43 Z2246 43),(R (R (R Z6458 u24 24) u88 88) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7696 u64 64),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z908 u26 26),Z4805,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1833,Z5455,Z1833,Z1833⟩,⟨(R u49 Z2531 49),(R Z6967 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1100,Z4944,Z1100,Z1100⟩,⟨Z1996,(R (R Z5639 u26 26) u90 90),Z1996,Z1996⟩,⟨Z2734,(R (R (R Z7341 u16 16) u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),Z4220,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z5043,Z1408,Z1408⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5783 u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2921 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,Z4524,Z618,Z618⟩,⟨Z1601,Z5298,Z1601,Z1601⟩,⟨(R u45 Z2300 45),(R Z6649 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3322,(R (R Z7775 u64 64) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3683,Z88,Z88⟩,⟨(R u87 Z969 87),Z4838,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1869,Z5490,Z1869,Z1869⟩,⟨(R u49 Z2588 49),(R (R Z7005 u70 70) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3885,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u87 Z1185 87),(R (R Z4979 u26 26) u90 90),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2049,Z5682,Z2049,Z2049⟩,⟨Z2773,(R Z7390 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u78 Z503 78),Z4325,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1444,Z5211,Z1444,Z1444⟩,⟨(R Z2204 u110 110),Z5828,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u43 Z3009 43),(R (R Z7650 u24 24) u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4604,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1657,(R (R Z5348 u26 26) u90 90),Z1657,Z1657⟩,⟨(R u109 Z2326 109),Z6783,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3412,(R Z7839 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3756,Z139,Z139⟩,⟨Z1003,Z4870,Z1003,Z1003⟩,⟨Z1890,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1890,Z1890⟩,⟨Z2640,(R (R Z7110 u24 24) u88 88),Z2640,Z2640⟩⟩,⟨⟨(R u87 Z336 87),Z4036,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1279 u26 26),Z4998,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2065,Z5720,Z2065,Z2065⟩,⟨Z2816,(R (R Z7429 u24 24) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4426 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1475,(R (R Z5243 u26 26) u90 90),Z1475,Z1475⟩,⟨(R u107 Z2229 107),(R (R Z6100 u64 64) u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3105,(R (R Z7668 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z776,Z4735,Z776,Z776⟩,⟨Z1742,(R Z5379 u124 124),Z1742,Z1742⟩,⟨Z2479,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2479,Z2479⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4788,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1782,(R (R Z5436 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R (R (R Z6905 u24 24) u70 70) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z3821,Z182,Z182⟩,⟨(R Z1065 u23 23),Z4925,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1965,(R (R Z5621 u26 26) u90 90),Z1965,Z1965⟩,⟨(R u49 Z2682 49),(R (R (R Z7308 u16 16) u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z388,Z4106,Z388,Z388⟩,⟨Z1391,Z5024,Z1391,Z1391⟩,⟨Z2091,Z5761,Z2091,Z2091⟩,⟨Z2874,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2874,Z2874⟩⟩,⟨⟨Z604,(R (R (R Z4457 u26 26) u90 90) u124 124),Z604,Z604⟩,⟨Z1573,Z5272,Z1573,Z1573⟩,⟨(R u43 Z2250 43),(R (R Z6469 u24 24) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7735 u94 94),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z931 u90 90),Z4809,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1850,Z5459,Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R (R (R Z6974 u24 24) u70 70) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1104,Z4948,Z1104,Z1104⟩,⟨(R Z2020 u47 47),(R (R (R Z5647 u26 26) u90 90) u124 124),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2756 u62 62),(R Z7355 u16 16),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z463,Z4236,Z463,Z463⟩,⟨Z1412,(R Z5051 u124 124),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5792,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2937 113),(R Z7601 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4542 u124 124),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u87 Z1609 87),(R Z5304 u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2308 45),(R Z6708 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3327,(R Z7782 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z979 87),Z4849,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1876,(R Z5496 u124 124),Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R Z7016 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z309,Z3989,Z309,Z309⟩,⟨(R u87 Z1189 87),(R (R Z4983 u26 26) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2053,(R Z5690 u124 124),Z2053,Z2053⟩,⟨(R u126 Z2777 126),Z7401,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u43 Z521 43),Z4340,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1460 u90 90),Z5216,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2212 43),Z5843,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),(R (R (R Z7654 u24 24) u88 88) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z724,Z4628,Z724,Z724⟩,⟨(R (R Z1672 u88 88) u94 94),Z5358,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u45 Z2331 45),Z6801,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3434⟩⟩,⟨⟨⟨Z156,Z3761,Z156,Z156⟩,⟨(R Z1015 u24 24),Z4876,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u109 Z1918 109),(R (R Z5601 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2648,(R (R Z7114 u24 24) u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u87 Z343 87),Z4061,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1299,Z5004,Z1299,Z1299⟩,⟨Z2069,Z5727,Z2069,Z2069⟩,⟨(R u87 Z2823 87),(R (R (R Z7433 u24 24) u64 64) u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z573,(R (R Z4430 u26 26) u90 90),Z573,Z573⟩,⟨Z1503,Z5250,Z1503,Z1503⟩,⟨(R u107 Z2234 107),(R Z6272 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3124 45),(R (R Z7674 u24 24) u88 88),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u78 Z807 78),Z4741,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1754,Z5385,Z1754,Z1754⟩,⟨(R Z2483 u110 110),(R Z6849 u94 94),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4792,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1802 43),(R (R (R Z5440 u26 26) u90 90) u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2519 113),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z186,Z3827,Z186,Z186⟩,⟨(R u87 Z1072 87),Z4929,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1972,(R (R Z5627 u26 26) u90 90),Z1972,Z1972⟩,⟨(R u113 Z2708 113),(R (R (R Z7333 u16 16) u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4201 u26 26) u90 90),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1395,Z5031,Z1395,Z1395⟩,⟨Z2095,(R Z5765 u124 124),Z2095,Z2095⟩,⟨Z2883,(R Z7556 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z609,Z4470,Z609,Z609⟩,⟨(R u63 Z1579 63),(R Z5282 u124 124),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u107 Z2270 107),(R (R Z6480 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3304 126),Z7742,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,(R (R Z4828 u26 26) u90 90),Z936,Z936⟩,⟨Z1858,Z5474,Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R (R (R Z6978 u24 24) u70 70) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3866,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1114,Z4955,Z1114,Z1114⟩,⟨Z2026,Z5656,Z2026,Z2026⟩,⟨(R u126 Z2762 126),(R Z7371 u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4261 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1421,Z5199,Z1421,Z1421⟩,⟨Z2177,Z5802,Z2177,Z2177⟩,⟨Z2960,(R (R Z7638 u24 24) u88 88),Z2960,Z2960⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4560,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1621 u127 127),(R (R Z5340 u26 26) u90 90),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z6736 u24 24) u88 88),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3357,Z7803,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z986,Z4854,Z986,Z986⟩,⟨Z1880,(R (R Z5587 u26 26) u90 90),Z1880,Z1880⟩,⟨(R u113 Z2614 113),(R Z7057 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z328,(R (R Z3998 u26 26) u90 90),Z328,Z328⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z4987 u26 26) u90 90),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2057,Z5708,Z2057,Z2057⟩,⟨Z2783,Z7419,Z2783,Z2783⟩⟩,⟨⟨(R u43 Z531 43),Z4354,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1464 u124 124),(R (R Z5235 u26 26) u90 90),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2218 43),(R Z5857 u124 124),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3066,(R (R (R Z7658 u24 24) u88 88) u94 94),Z3066,Z3066⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4640 u124 124),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R Z1677 u88 88) u94 94),Z5367,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6819 u24 24) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3460⟩⟩,⟨⟨⟨Z161,Z3765,Z161,Z161⟩,⟨Z1029,(R Z4880 u124 124),Z1029,Z1029⟩,⟨(R u109 Z1931 109),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2661,Z7158,Z2661,Z2661⟩⟩,⟨⟨Z348,Z4073,Z348,Z348⟩,⟨(R Z1305 u90 90),Z5008,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2079,(R Z5735 u124 124),Z2079,Z2079⟩,⟨Z2841,(R Z7457 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4436 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1510,(R Z5255 u124 124),Z1510,Z1510⟩,⟨(R u107 Z2238 107),(R Z6348 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7678 u24 24) u88 88),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z813,(R Z4748 u124 124),Z813,Z813⟩,⟨Z1769,Z5392,Z1769,Z1769⟩,⟨(R u49 Z2495 49),Z6856,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z904 u26 26),(R (R Z4800 u26 26) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u107 Z1819 107),Z5448,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R Z6942 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z190,Z3831,Z190,Z190⟩,⟨(R u87 Z1082 87),(R Z4934 u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R (R Z1991 u70 70) u110 110),(R (R Z5633 u26 26) u90 90),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u113 Z2718 113),(R (R (R Z7337 u16 16) u24 24) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4206,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,Z5037,Z1400,Z1400⟩,⟨Z2099,Z5774,Z2099,Z2099⟩,⟨(R Z2891 u88 88),(R (R Z7572 u24 24) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z614,Z4487,Z614,Z614⟩,⟨(R u63 Z1588 63),(R Z5289 u124 124),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u107 Z2277 107),Z6540,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7754,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z960,(R (R Z4832 u26 26) u90 90),Z960,Z960⟩,⟨Z1863,Z5481,Z1863,Z1863⟩,⟨Z2575,(R Z6993 u70 70),Z2575,Z2575⟩⟩,⟨⟨(R Z268 u14 14),Z3881,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4960,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2044,Z5664,Z2044,Z2044⟩,⟨(R u126 Z2769 126),(R (R Z7382 u16 16) u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4318 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1431,Z5204,Z1431,Z1431⟩,⟨Z2197,(R Z5811 u124 124),Z2197,Z2197⟩,⟨(R u126 Z2978 126),(R (R Z7646 u24 24) u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4592,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5344 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2322 109),(R Z6772 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3388,(R Z7826 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,Z4862,Z993,Z993⟩,⟨Z1886,(R (R Z5591 u26 26) u90 90),Z1886,Z1886⟩,⟨Z2628,(R Z7066 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z332 87),Z4008,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4993,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2061,Z5713,Z2061,Z2061⟩,⟨(R u63 Z2795 63),(R (R (R Z7425 u24 24) u88 88) u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4360 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1468,(R (R Z5239 u26 26) u90 90),Z1468,Z1468⟩,⟨(R (R u43 Z2225 43) u47 47),Z5997,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z3075 u64 64),(R (R Z7663 u24 24) u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z772,(R Z4698 u124 124),Z772,Z772⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5373,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6823 u24 24) u88 88),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3465⟩⟩,⟨⟨⟨Z174,Z3793,Z174,Z174⟩,⟨(R Z1036 u88 88),Z4890,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1944,(R (R Z5611 u26 26) u90 90),Z1944,Z1944⟩,⟨Z2670,(R (R (R Z7229 u24 24) u88 88) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z360,Z4080,Z360,Z360⟩,⟨Z1382,Z5014,Z1382,Z1382⟩,⟨Z2083,Z5743,Z2083,Z2083⟩,⟨(R Z2861 u64 64),(R Z7473 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z592,(R (R Z4444 u26 26) u90 90),Z592,Z592⟩,⟨(R Z1516 u94 94),Z5261,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2242,(R (R Z6404 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u126 Z3186 126),(R (R Z7683 u24 24) u88 88),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u78 Z817 78),Z4772,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1773,Z5404,Z1773,Z1773⟩,⟨(R u113 Z2507 113),Z6864,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z823,Z4780,Z823,Z823⟩,⟨Z1779,(R (R Z5433 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R (R (R Z6889 u24 24) u70 70) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z179,Z3810,Z179,Z179⟩,⟨Z1042,Z4921,Z1042,Z1042⟩,⟨Z1961,(R (R Z5618 u26 26) u90 90),Z1961,Z1961⟩,⟨(R Z2678 u124 124),(R Z7294 u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4092,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1388,Z5021,Z1388,Z1388⟩,⟨Z2088,Z5755,Z2088,Z2088⟩,⟨Z2867,(R (R Z7506 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z599,(R (R Z4452 u26 26) u90 90),Z599,Z599⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z5269,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u43 Z2247 43),(R (R (R Z6460 u24 24) u88 88) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R Z7704 u64 64) u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z921,Z4806,Z921,Z921⟩,⟨Z1837,Z5456,Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R (R Z6970 u64 64) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3858,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1101,Z4945,Z1101,Z1101⟩,⟨Z2006,(R (R (R Z5640 u26 26) u90 90) u124 124),Z2006,Z2006⟩,⟨Z2737,(R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z449 65),Z4222,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1409,(R Z5044 u124 124),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5789,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4532,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u87 Z1603 87),Z5299,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2301 45),(R Z6650 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3323,(R Z7776 u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z970,Z4839,Z970,Z970⟩,⟨Z1873,(R Z5491 u124 124),Z1873,Z1873⟩,⟨(R u49 Z2591 49),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨(R u87 Z1186 87),(R (R Z4980 u26 26) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2050,(R Z5684 u124 124),Z2050,Z2050⟩,⟨(R u126 Z2774 126),(R (R Z7391 u16 16) u64 64),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R Z509 u90 90),Z4326,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1445,Z5213,Z1445,Z1445⟩,⟨Z2205,(R Z5829 u124 124),Z2205,Z2205⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z4608,(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨Z1658,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1658,Z1658⟩,⟨(R u109 Z2327 109),Z6788,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3417,(R Z7847 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,⟨Z1004,Z4871,Z1004,Z1004⟩,⟨(R u45 Z1892 45),(R (R Z5598 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2645,(R (R Z7111 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u87 Z340 87),(R Z4038 u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1292,(R Z4999 u124 124),Z1292,Z1292⟩,⟨Z2066,Z5721,Z2066,Z2066⟩,⟨(R u87 Z2817 87),(R (R Z7430 u24 24) u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4427 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1477,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1477,Z1477⟩,⟨(R u107 Z2230 107),Z6160,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R Z7669 u24 24) u88 88),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R u78 Z804 78),Z4736,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1746,Z5382,Z1746,Z1746⟩,⟨Z2480,Z6840,Z2480,Z2480⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3599,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4789,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1784,(R (R Z5437 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R (R Z6917 u16 16) u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z183,Z3823,Z183,Z183⟩,⟨Z1067,Z4926,Z1067,Z1067⟩,⟨Z1967,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1967,Z1967⟩,⟨(R u49 Z2688 49),(R (R (R Z7320 u16 16) u24 24) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z397,Z4108,Z397,Z397⟩,⟨Z1392,Z5025,Z1392,Z1392⟩,⟨Z2092,Z5762,Z2092,Z2092⟩,⟨Z2877,Z7526,Z2877,Z2877⟩⟩,⟨⟨Z605,(R (R (R Z4458 u26 26) u90 90) u124 124),Z605,Z605⟩,⟨Z1575,Z5273,Z1575,Z1575⟩,⟨(R u43 Z2251 43),(R (R Z6470 u24 24) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7739 u94 94),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3652,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z932,(R Z4810 u124 124),Z932,Z932⟩,⟨Z1852,Z5460,Z1852,Z1852⟩,⟨(R u113 Z2552 113),(R (R (R Z6975 u24 24) u70 70) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3862,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1105,(R Z4949 u124 124),Z1105,Z1105⟩,⟨(R Z2021 u47 47),Z5653,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2758 u62 62),(R (R Z7361 u16 16) u64 64),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z474,Z4240,Z474,Z474⟩,⟨Z1413,(R (R Z5195 u26 26) u90 90),Z1413,Z1413⟩,⟨Z2155,Z5797,Z2155,Z2155⟩,⟨Z2942,(R (R Z7604 u64 64) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4543 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1610,(R Z5307 u124 124),Z1610,Z1610⟩,⟨(R u45 Z2309 45),(R (R (R Z6719 u24 24) u70 70) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3328,(R (R Z7790 u64 64) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z980 87),Z4850,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1877,Z5499,Z1877,Z1877⟩,⟨(R u113 Z2605 113),(R Z7022 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z315,Z3990,Z315,Z315⟩,⟨(R u87 Z1190 87),(R (R Z4984 u26 26) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2054,Z5693,Z2054,Z2054⟩,⟨(R u126 Z2778 126),Z7406,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4342,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5217,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2213 43),(R Z5844 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3045 107),(R (R (R Z7655 u24 24) u88 88) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4632,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5363,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u45 Z2334 45),(R (R Z6806 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3436⟩⟩,⟨⟨⟨Z158,Z3762,Z158,Z158⟩,⟨Z1017,Z4877,Z1017,Z1017⟩,⟨(R u109 Z1924 109),(R (R Z5602 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2650,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2650,Z2650⟩⟩,⟨⟨Z344,Z4062,Z344,Z344⟩,⟨(R Z1301 u90 90),Z5005,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2076,Z5728,Z2076,Z2076⟩,⟨(R u87 Z2832 87),Z7447,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z579,(R (R Z4431 u26 26) u90 90),Z579,Z579⟩,⟨Z1506,Z5251,Z1506,Z1506⟩,⟨(R u107 Z2235 107),(R (R Z6289 u16 16) u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3125 45),(R (R Z7675 u24 24) u88 88),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z808,Z4742,Z808,Z808⟩,⟨Z1755,Z5386,Z1755,Z1755⟩,⟨(R Z2484 u110 110),(R Z6850 u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4793,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1807,Z5443,Z1807,Z1807⟩,⟨(R u113 Z2521 113),(R Z6933 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z187,Z3828,Z187,Z187⟩,⟨Z1076,Z4931,Z1076,Z1076⟩,⟨Z1975,(R (R Z5628 u26 26) u90 90),Z1975,Z1975⟩,⟨(R u113 Z2712 113),(R (R (R (R Z7334 u16 16) u24 24) u88 88) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4202 u26 26) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1397,Z5032,Z1397,Z1397⟩,⟨Z2096,Z5768,Z2096,Z2096⟩,⟨(R Z2888 u88 88),(R (R Z7568 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z610,Z4472,Z610,Z610⟩,⟨(R u63 Z1582 63),Z5285,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u107 Z2272 107),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3305 126),Z7744,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z957 u23 23),(R (R Z4829 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1859,Z5476,Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R (R (R Z6979 u24 24) u70 70) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z251,Z3868,Z251,Z251⟩,⟨Z1115,Z4957,Z1115,Z1115⟩,⟨Z2032,Z5657,Z2032,Z2032⟩,⟨Z2763,(R Z7372 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4264 u26 26) u90 90),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1422,Z5200,Z1422,Z1422⟩,⟨Z2178,Z5803,Z2178,Z2178⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R (R Z7642 u24 24) u64 64) u88 88),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u109 Z657 109),Z4568,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1625,(R (R Z5341 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u109 Z2319 109),Z6740,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,(R Z7811 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,(R Z4856 u124 124),Z989,Z989⟩,⟨Z1882,(R (R Z5588 u26 26) u90 90),Z1882,Z1882⟩,⟨(R u113 Z2616 113),(R Z7058 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z3999 u26 26) u90 90),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R (R Z4988 u26 26) u90 90) u124 124),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2058,Z5709,Z2058,Z2058⟩,⟨Z2787,(R Z7422 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z542 107),(R Z4357 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5236 u26 26) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2222 43),(R Z5863 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3067,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R Z750 u47 47),Z4676,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5368,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,(R (R (R Z6820 u24 24) u88 88) u94 94),Z2435,Z2435⟩,Z3462⟩⟩,⟨⟨⟨Z164,Z3767,Z164,Z164⟩,⟨Z1030,Z4883,Z1030,Z1030⟩,⟨(R u109 Z1936 109),(R (R Z5608 u26 26) u90 90),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2664,Z7164,Z2664,Z2664⟩⟩,⟨⟨Z353,Z4076,Z353,Z353⟩,⟨Z1306,(R Z5009 u124 124),Z1306,Z1306⟩,⟨Z2080,Z5738,Z2080,Z2080⟩,⟨Z2843,(R (R Z7460 u64 64) u94 94),Z2843,Z2843⟩⟩,⟨⟨Z589,(R (R Z4438 u26 26) u90 90),Z589,Z589⟩,⟨(R Z1513 u94 94),Z5258,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2239 107),(R (R Z6356 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3150 109),(R (R Z7679 u24 24) u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z814 78),Z4768,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1770,Z5393,Z1770,Z1770⟩,⟨(R u49 Z2496 49),Z6857,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z905 u26 26),Z4801,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u107 Z1827 107),Z5449,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),(R (R Z6945 u64 64) u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z191,Z3842,Z191,Z191⟩,⟨(R u87 Z1083 87),(R (R Z4939 u26 26) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R (R Z1993 u70 70) u110 110),(R (R Z5634 u26 26) u90 90),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u113 Z2719 113),(R (R (R Z7338 u16 16) u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4208,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,Z5038,Z1403,Z1403⟩,⟨Z2100,Z5775,Z2100,Z2100⟩,⟨(R Z2892 u88 88),(R (R Z7573 u24 24) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z615,Z4496,Z615,Z615⟩,⟨(R u63 Z1591 63),Z5292,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R Z2294 u124 124),Z6548,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3317,Z7757,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z962 u23 23),(R (R Z4833 u26 26) u90 90),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1864,Z5484,Z1864,Z1864⟩,⟨(R u49 Z2576 49),(R Z6995 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3882,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),Z4961,(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z2046,Z5665,Z2046,Z2046⟩,⟨Z2770,(R Z7383 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4319 u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1432,(R Z5205 u124 124),Z1432,Z1432⟩,⟨Z2201,Z5818,Z2201,Z2201⟩,⟨(R u126 Z2989 126),(R (R Z7647 u24 24) u88 88),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4596,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z5345 u26 26) u90 90),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2323 109),(R (R Z6778 u16 16) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3392,(R Z7829 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z997,Z4864,Z997,Z997⟩,⟨Z1887,(R (R Z5592 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2633,(R (R Z7070 u24 24) u88 88),Z2633,Z2633⟩⟩,⟨⟨Z333,Z4016,Z333,Z333⟩,⟨Z1254,Z4994,Z1254,Z1254⟩,⟨Z2062,(R Z5714 u124 124),Z2062,Z2062⟩,⟨(R u63 Z2801 63),(R (R Z7426 u24 24) u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4422 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1469,(R (R Z5240 u26 26) u90 90),Z1469,Z1469⟩,⟨(R u107 Z2226 107),(R Z6026 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3076,(R (R Z7665 u24 24) u88 88),Z3076,Z3076⟩⟩,⟨⟨Z773,(R Z4700 u124 124),Z773,Z773⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5374,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6824 u24 24) u88 88),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3467⟩⟩,⟨⟨⟨Z175,Z3794,Z175,Z175⟩,⟨(R Z1037 u88 88),(R Z4891 u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1949,(R (R Z5612 u26 26) u90 90),Z1949,Z1949⟩,⟨Z2673,(R (R Z7232 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨Z366,Z4082,Z366,Z366⟩,⟨Z1383,Z5015,Z1383,Z1383⟩,⟨Z2084,(R Z5744 u124 124),Z2084,Z2084⟩,⟨(R (R Z2862 u24 24) u64 64),Z7474,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z593,(R (R Z4446 u26 26) u90 90),Z593,Z593⟩,⟨(R Z1517 u94 94),Z5262,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2243 43),(R Z6448 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3189 126),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u78 Z818 78),Z4773,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1774,(R Z5409 u124 124),Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R Z6868 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3555⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35641 ok35641)
