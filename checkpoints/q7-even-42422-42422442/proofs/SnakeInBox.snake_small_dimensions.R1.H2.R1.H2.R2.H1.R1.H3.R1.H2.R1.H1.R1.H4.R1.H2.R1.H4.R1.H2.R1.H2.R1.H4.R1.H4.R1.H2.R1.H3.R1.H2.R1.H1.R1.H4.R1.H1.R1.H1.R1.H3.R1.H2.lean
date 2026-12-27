import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s32692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 123708011454623) (lf 6862900447727854010392) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042086981) (lf 9371900862525073948744) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 738678309751390228) (lf 1892547) (lf 1892547))) (node (node (lf 110512261111941) (lf 3178881) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447402121) (lf 102258474057756) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 950357388916310052) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 765703206855852070) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854089) (lf 1008913531129298998) (lf 26939175854089) (lf 26939175854089)) (node (lf 1369129474381381648) (lf 136350046027806) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1008921229322190992) (lf 792721504474628104) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577781943) (lf 8707655926492527198244) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080563219) (lf 1116971880478375952) (lf 2080563219) (lf 2080563219)) (node (lf 33539064487979) (lf 7527136373262611120182) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711884953) (lf 6125057699778824273932) (lf 16711884953) (lf 16711884953)) (node (lf 3252619) (lf 9002812845468741419056) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3293521) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 100065759117336) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 123159127523406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 7674584206371291693076) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403029131) (lf 918841536568459288) (lf 10403029131) (lf 10403029131)) (node (lf 15771984011) (lf 1117002666804314140) (lf 15771984011) (lf 15771984011)) (node (lf 121509793800333) (lf 950357389318963242) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639370194860933196) (lf 801737501433020464) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 88520417992841) (lf 12483584058) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929061901273685835922) (lf 9371864816135868874792) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470204565) (lf 6936723444023752441864) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905708339416) (lf 9002857874867945439268) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 88520954929301) (lf 1116971880478507024) (lf 88520954929301) (lf 88520954929301)) (node (lf 9224218816401005428890) (lf 9371954895824997842998) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826971) (lf 6936741460621285212172) (lf 1826971) (lf 1826971)) (node (lf 3424531) (lf 9002857882564526833714) (lf 3424531) (lf 3424531)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 15503532199) (lf 7822338305145354944536) (lf 15503532199) (lf 15503532199)) (node (lf 99135164195684672269221896) (lf 950373879711924232) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986864231) (lf 9002803822876323872788) (lf 7986864231) (lf 7986864231))) (node (node (lf 81000834017453136196747268) (lf 107215269134364) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59927477755949) (lf 92369580261406) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912858267791) (lf 1098994319367241776) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 1062952876890751036) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638247921714299016) (lf 1008918479804039244) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3691405351) (lf 1008906378532012076) (lf 3691405351) (lf 3691405351)) (node (lf 2023641) (lf 936823494652968968) (lf 2023641) (lf 2023641)) (node (lf 16846266557) (lf 7674692302657953431590) (lf 16846266557) (lf 16846266557))) (node (node (lf 3959676955) (lf 7527136352371890192400) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211743) (lf 7822347331036307374138) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843421) (lf 8707664920497642422284) (lf 1843421) (lf 1843421)) (node (lf 3522847) (lf 8707746011679214305340) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271621) (lf 3244399) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112241161) (lf 819741997224149020) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 950349691261059092) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282128667113555558440) (lf 1098959680723992596) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87420906365063) (lf 1144021518340046878) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040419471) (lf 7527136360068471586846) (lf 16040419471) (lf 16040419471)) (node (lf 53331750395921) (lf 6051162634893771505672) (lf 53331750395921) (lf 53331750395921)) (node (lf 136905641205973) (lf 8560036937906308562980) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5704458261) (lf 684626310076760080) (lf 5704458261) (lf 5704458261)) (node (lf 3691323417) (lf 13825065004) (lf 3691323417) (lf 3691323417)) (node (lf 5973385241) (lf 7674512144379207122956) (lf 5973385241) (lf 5973385241)) (node (lf 69827243729007) (lf 9002812842170206535722) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10551960982613777399830) (lf 139647641436176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 532529) (lf 109964048269376) (lf 532529) (lf 532529)) (node (lf 123709622460577) (lf 765699907113009166) (lf 123709622460577) (lf 123709622460577)) (lf 3178801)))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 123708011454609) (lf 86871619387416) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115941660810297348) (lf 9372062992111659581512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 801728704534691860) (lf 1990851) (lf 1990851))) (node (node (lf 110512261243017) (lf 878304191582781456) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289417) (lf 139646432804892) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114947084) (lf 116009483092004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960491) (lf 882796797167697958) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361882121) (lf 13087719478) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953460881) (lf 11274649640) (lf 12953460881) (lf 12953460881)) (node (lf 679955) (lf 1044923083607834632) (lf 679955) (lf 679955)) (node (lf 991351) (lf 801730897786585124) (lf 991351) (lf 991351))) (node (node (lf 10671562903) (lf 7084261372214724771856) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550665754) (lf 109963377180726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 680011) (lf 6936714439023520940044) (lf 680011) (lf 680011)) (node (lf 3178761) (lf 8560136023695180660784) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 7527109335172172431384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 9371954912317672259668) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 6936723450620822208532) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 13087473688) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131661) (lf 954876376337989660) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 950367284923760682) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 936845490254381104) (lf 15906676941) (lf 15906676941))) (node (node (lf 88520417976457) (lf 1144021520219095098) (lf 88520417976457) (lf 88520417976457)) (node (lf 958515) (lf 116559507521576) (lf 958515) (lf 958515)) (node (lf 9002984002601856041108) (lf 6936741458422261956616) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13946306040905086091322) (lf 8781713118765142343716) (lf 13946306040905086091322) (lf 13946306040905086091322))) (node (node (lf 119307280490633) (lf 7527091316375616405520) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738222026781) (lf 7379562422871689527354) (lf 35738222026781) (lf 35738222026781)) (node (lf 2056395) (lf 8707628891700623392780) (lf 2056395) (lf 2056395)) (node (lf 3522841) (lf 8707908135768241799218) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875298439) (lf 113259898847256) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035271) (lf 1004392886252634124) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 8560090972305744085012) (lf 15638257863) (lf 15638257863))) (node (node (lf 918813498284261508) (lf 116559171977244) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926403915789) (lf 10603560990) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297806) (lf 1062972119552196658) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 936856485370658884) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 1008922877850550356) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 1008908577555300396) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728663) (lf 8781587002582412951560) (lf 1728663) (lf 1728663)) (node (lf 15906611389) (lf 6567833617236861780010) (lf 15906611389) (lf 15906611389))) (node (node (lf 12550627475) (lf 9371810759746200797200) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 116560715481146) (lf 69823216705591) (lf 69823216705591)) (node (lf 794719) (lf 7674692288364302270476) (lf 794719) (lf 794719)) (node (lf 3309861) (lf 8781587031169715273788) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926082057) (lf 3211639) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751766537) (lf 10603446300) (lf 2751766537) (lf 2751766537)) (node (lf 5302231115) (lf 950356288330924052) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 747687708834709540) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113810124972175) (lf 13087604776) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071953479747289230) (lf 109961766567966) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085573325) (lf 8707493781512778776584) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523817079) (lf 6936741473815424745508) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235077) (lf 6715299469142098378768) (lf 117108257235077) (lf 117108257235077)) (node (lf 532505) (lf 14227767340) (lf 532505) (lf 532505)) (node (lf 8120901705) (lf 747685508469276684) (lf 8120901705) (lf 8120901705)) (node (lf 140204511707358) (lf 8560136020396645777450) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 88521357615247) (lf 83565836730392) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953551008) (lf 113262583201856) (lf 12953551008) (lf 12953551008)) (node (lf 1013431976714698912) (lf 6493992582353198022670) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3277113)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 1008911880453079184) (lf 92369177608216) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 112713432342661) (lf 9371900864724097204300) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1062937482922655764) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793297612932) (lf 1008913528579162128) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044931881915957384) (lf 1116992771199516700) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130305886871749) (lf 1062965521542905892) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 792727003643379754) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389073414974177288) (lf 1144021519950659638) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3959873587) (lf 8264979106917989695528) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 6493992579054663139336) (lf 1728659) (lf 1728659)) (node (lf 8121131113) (lf 8781451909986754379812) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282159251) (lf 7822176171160722800656) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648923) (lf 9371864823832450269238) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007643) (lf 8707601870102859120652) (lf 1007643) (lf 1007643)) (node (lf 3178765) (lf 1062946276330946608) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 4630683653) (lf 4630683653)) (node (lf 125355399856260) (lf 9150422813661565763608) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 136354475212896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 765693304674533396) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 92369915805724) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 1117009263874179100) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 1098994318964588586) (lf 1695823) (lf 1695823)) (node (lf 1648378493627318350) (lf 97867272798258) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 114909770817677) (lf 927847087293972544) (lf 114909770817677) (lf 114909770817677)) (node (lf 499733) (lf 9150593959243499175976) (lf 499733) (lf 499733)) (node (lf 680007) (lf 801715504623796232) (lf 680007) (lf 680007)) (node (lf 2056379) (lf 6936741474914936373286) (lf 2056379) (lf 2056379))) (node (node (lf 972861642219094152) (lf 9371765723749927010320) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575901) (lf 9150449853951027707962) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 792710504392294412) (lf 6510321749) (lf 6510321749)) (node (lf 3473693) (lf 9003083062545895768114) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 2751782949) (lf 9371900836136794882072) (lf 2751782949) (lf 2751782949)) (node (lf 114912455598217) (lf 116007872479244) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 846758097967349780) (lf 16040911015) (lf 16040911015))) (node (node (lf 112159850864772) (lf 1597468) (lf 112159850864772) (lf 112159850864772)) (node (lf 11879669927) (lf 7822239229252087496734) (lf 11879669927) (lf 11879669927)) (node (lf 44535523156041) (lf 1044957721713770556) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056519836713138) (lf 1062977066146562152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 1144030866671910996) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 1144019866924613676) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023623) (lf 720657313635139596) (lf 2023623) (lf 2023623)) (node (lf 137454792966332) (lf 7674638261661448142890) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 10478020865789331144716) (lf 9150503874056812068880) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1581121) (lf 9150593969139103825978) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 9002857861673805905932) (lf 1843423) (lf 1843423)) (node (lf 3260711) (lf 8781713131959281877052) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605869319544422404) (lf 3195259) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7046832169) (lf 837761893560287260) (lf 7046832169) (lf 7046832169)) (node (lf 15772262603) (lf 122606553661476) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 846766900637040676) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671480967) (lf 123158389325868) (lf 10671480967) (lf 10671480967)) (node (lf 1450033) (lf 113260301500446) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 720657313366704136) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712130803) (lf 8781415881189735350308) (lf 16712130803) (lf 16712130803))) (node (node (lf 954846693886673028) (lf 9150269686876188377104) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 991257) (lf 1144037459110920236) (lf 991257) (lf 991257)) (node (lf 14564368585) (lf 846764700271607820) (lf 14564368585) (lf 14564368585)) (node (lf 8523620417) (lf 1062942977796063274) (lf 8523620417) (lf 8523620417))) (node (node (lf 999887088878043278) (lf 918817891967795224) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 565315) (lf 123158187999296) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 6936768483318561112078) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522875)))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 1008889885857513496) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 9372062994310682837068) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 6567779561946705330196) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885787659) (lf 107212584484888) (lf 2885787659) (lf 2885787659)) (node (lf 10994736881380184383522) (lf 1116994970222805020) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 114912724033677) (lf 1098994318561935396) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250155) (lf 936842191719497770) (lf 16846250155) (lf 16846250155))) (node (node (lf 79724190736521) (lf 918841538850160698) (lf 79724190736521) (lf 79724190736521)) (node (lf 837769598262853778) (lf 109962437656616) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762089264516544363790356) (lf 7674584199774221926408) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1121531563521933528) (lf 7674692301558441803812) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1253401) (lf 9371702673355143708688) (lf 1253401) (lf 1253401)) (node (lf 846779546229620890) (lf 9150539923744552026166) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 2056413) (lf 6936723446222775697420) (lf 2056413) (lf 2056413)) (node (lf 3408145) (lf 9003074054247129382960) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 105563317338136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 116009215262728) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 6936768486617095995412) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957921293) (lf 100066497314844) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538393350181) (lf 17046683676) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465414) (lf 950362887279837232) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718443) (lf 103364830937148) (lf 17114718443) (lf 17114718443))) (node (node (lf 114910844559497) (lf 13087801408) (lf 114910844559497) (lf 114910844559497)) (node (lf 958485) (lf 9372062974519473537064) (lf 958485) (lf 958485)) (node (lf 103367511432038938879508502) (lf 7674692286165279014920) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315707) (lf 7674647266661679644710) (lf 16846315707) (lf 16846315707))) (node (node (lf 2080612379) (lf 102264245534736) (lf 2080612379) (lf 2080612379)) (node (lf 12886450362) (lf 109963645616186) (lf 12886450362) (lf 12886450362)) (node (lf 6241820701) (lf 9002803818478277361676) (lf 6241820701) (lf 6241820701)) (node (lf 3408159) (lf 1062952873400713276) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663433) (lf 136349643374616) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 950352989393338382) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 8781496937186935144468) (lf 1908841) (lf 1908841))) (node (node (lf 9961593089371192508422) (lf 878307491057238046) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040468647) (lf 7822257243650597011486) (lf 16040468647) (lf 16040468647)) (node (lf 44535523123217) (lf 134155384815678) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905641320661) (lf 6494001601647080685604) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1220629) (lf 16644333688) (lf 1220629) (lf 1220629)) (node (lf 450585) (lf 13690830892) (lf 450585) (lf 450585)) (node (lf 1777753) (lf 6567707499954620760076) (lf 1777753) (lf 1777753)) (node (lf 8523833455) (lf 801734196321468458) (lf 8523833455) (lf 8523833455))) (node (node (lf 85837127663780156267462668) (lf 123154966773776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592305) (lf 9372062984415078187066) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 9003074034455920082956) (lf 1843297) (lf 1843297)) (lf 3195179))) (node (node (node (lf 110510650499207) (lf 3383707) (lf 110510650499207) (lf 110510650499207)) (node (lf 92919941079177) (lf 11274616860) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 950352990869733412) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 1044925284241702948) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1187857) (lf 139651063988268) (lf 1187857) (lf 1187857)) (node (lf 35737416572945) (lf 9371900839435329765406) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085524113) (lf 7674512142180183867400) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783987) (lf 792723698531827748) (lf 17114783987) (lf 17114783987))) (node (node (lf 1677910035) (lf 837748699420655632) (lf 1677910035) (lf 1677910035)) (node (lf 11511308769138040963096) (lf 8264979114614571089974) (lf 11511308769138040963096) (lf 11511308769138040963096)) (node (lf 16711950553) (lf 1044923083876270092) (lf 16711950553) (lf 16711950553)) (node (lf 3187075) (lf 9003074050948594499626) (lf 3187075) (lf 3187075))) (node (node (lf 106113677910169) (lf 1143997876691763224) (lf 106113677910169) (lf 106113677910169)) (node (lf 1663171) (lf 9150503904843137646664) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 8560136005003482988558) (lf 1876163) (lf 1876163)) (lf 3178821))))) (node (node (node (node (node (lf 90119) (lf 3375433) (lf 90119) (lf 90119)) (node (lf 106113677861009) (lf 7084261376612771282968) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412128261) (lf 123158724870216) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 747685509006147604) (lf 1990891) (lf 1990891))) (node (node (lf 92919001391241) (lf 878285499884830736) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121808009) (lf 123151745122332) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551661581) (lf 1004400584444756004) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 792724804620124198) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361898505) (lf 12214255651) (lf 44531361898505) (lf 44531361898505)) (node (lf 11215908654132547092496) (lf 139648580960286) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1008921229322158224) (lf 846764700003172360) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9372063017957968363702) (lf 8781442902787499622436) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 2080563207) (lf 6198817656675055681552) (lf 2080563207) (lf 2080563207)) (node (lf 67624059232307) (lf 8265006136212335362102) (lf 67624059232307) (lf 67624059232307)) (node (lf 761939) (lf 6272631652368769122316) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 846773491130138672) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 9150404799263056248856) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 136353267253326) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 8707601874500905631764) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 954870333587488792) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578863022218) (lf 954875276826345500) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886822541) (lf 1004400584847409194) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429720636300764741676) (lf 846773497706807344) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 97316511015049) (lf 13087752250) (lf 97316511015049) (lf 97316511015049)) (node (lf 499763) (lf 113260972589096) (lf 499763) (lf 499763)) (node (lf 9003002018649834406084) (lf 747672309095251976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905574121688) (lf 1062939679261179940) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 88520954929289) (lf 1143993478645383184) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126002723126591642) (lf 136351656640566) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728715) (lf 765688906628022284) (lf 1728715) (lf 1728715)) (node (lf 3375385) (lf 1062947375842574386) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 11074183301) (lf 11074183301)) (node (lf 100616656707719) (lf 112160387203096) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877768) (lf 1004417075240370184) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 6936777493816350752788) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787531) (lf 109964249595932) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926672416781) (lf 9150341752166807830558) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405666967695) (lf 1099000916437008432) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718415) (lf 1071960076145508412) (lf 17114718415) (lf 17114718415))) (node (node (lf 7674638256168252850316) (lf 13691805772) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309031) (lf 12214255660) (lf 4228309031) (lf 4228309031)) (node (lf 1777815) (lf 7674728314962298044424) (lf 1777815) (lf 1777815)) (node (lf 16443613405) (lf 8560136018197622521894) (lf 16443613405) (lf 16443613405))) (node (node (lf 10671579283) (lf 7600923328666862616592) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956087) (lf 8265069188806141919290) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832804045) (lf 9002812825677532119052) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 8781532987974186729532) (lf 3178789) (lf 3178789)))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670245) (lf 918821190502694940) (lf 3288670245) (lf 3288670245)) (node (lf 8560262142083443769480) (lf 738671709124853780) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751456828358694338600) (lf 9003056024455457079316) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731956871) (lf 819747502097350696) (lf 9731956871) (lf 9731956871)) (node (lf 16040386703) (lf 7822284265248361283614) (lf 16040386703) (lf 16040386703)) (node (lf 53331750363153) (lf 6936606350433440595976) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443547861) (lf 8707610890496253411364) (lf 16443547861) (lf 16443547861))) (node (node (lf 1946329093) (lf 5829855753602429288464) (lf 1946329093) (lf 1946329093)) (node (lf 8120623145) (lf 1117005965339246636) (lf 8120623145) (lf 8120623145)) (node (lf 6510288969) (lf 8707529812508821061644) (lf 6510288969) (lf 6510288969)) (node (lf 115457101795695841518534718) (lf 846770192595255338) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399822) (lf 9372062961325334003728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115557105825) (lf 9150485886046581620800) (lf 106115557105825) (lf 106115557105825)) (node (lf 1013431976714764496) (lf 792721504877281294) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3539273) (lf 1204357) (lf 1204357)) (node (lf 864779649745617040) (lf 9150296712871999160344) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 97926681115943859833552900) (lf 113263388508236) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 846764700808478740) (lf 1990819) (lf 1990819))) (node (node (lf 6198790635083801870468) (lf 864780748316999696) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 792726454291169416) (lf 837769590141796380) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344827939109294114897932) (lf 122606552858660) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 1044926383753330726) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398541) (lf 1116992774085738550) (lf 44533509398541) (lf 44533509398541)) (node (lf 106114751733905) (lf 8264961092519480180776) (lf 106114751733905) (lf 106114751733905)) (node (lf 1745107) (lf 1062937482117349384) (lf 1745107) (lf 1745107)) (node (lf 8121147497) (lf 7674647265562168016932) (lf 8121147497) (lf 8121147497))) (node (node (lf 10268893319) (lf 86871082516496) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550600218) (lf 9371846809433940754486) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 679963) (lf 738667308863750156) (lf 679963) (lf 679963)) (node (lf 3227913) (lf 8707709976285125509168) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 92370051022980) (lf 7822257240352062128152) (lf 92370051022980) (lf 92370051022980)) (node (lf 13490512007) (lf 136353669906516) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 6494019607249497178132) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 1144021517937393688) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416811) (lf 13825064988) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132620) (lf 1044951123436044330) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307833233612) (lf 1044931881311469616) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 97316510998665) (lf 900827140743299136) (lf 97316510998665) (lf 97316510998665)) (node (lf 7852154917) (lf 9150539916047970631720) (lf 7852154917) (lf 7852154917)) (node (lf 9003002017000365523092) (lf 7674611221371986198536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 9003074047650059616292) (lf 2089211) (lf 2089211))) (node (node (lf 119307817394313) (lf 8264961079325340647440) (lf 119307817394313) (lf 119307817394313)) (node (lf 4094124077) (lf 7822284280641524072506) (lf 4094124077) (lf 4094124077)) (node (lf 1663131) (lf 9002776796880513089548) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 9003056040948131495986) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 8265096191712208519192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614601) (lf 950352989259120652) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 8707664924895688933396) (lf 15638257831) (lf 15638257831))) (node (node (lf 918813498284261508) (lf 116561319460892) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59927477723149) (lf 1116979577059901470) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125265038) (lf 950373883201585212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 1044942876427747396) (lf 16443662515) (lf 16443662515))) (node (node (lf 82814444134824463330082835) (lf 14228414548) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 100617260679318) (lf 12482723884) (lf 100617260679318) (lf 100617260679318)) (node (lf 1827015) (lf 9002947931467330224136) (lf 1827015) (lf 1827015)) (node (lf 137455329968348) (lf 6936768498711723900970) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 12550627467) (lf 109960827043856) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705567) (lf 9150539925943575281722) (lf 69823216705567) (lf 69823216705567)) (node (lf 778319) (lf 8560136003903971360780) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 8707908141265799938108) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766629) (lf 1116979577059786780) (lf 7046766629) (lf 7046766629)) (node (lf 5302214667) (lf 1004399483859370004) (lf 5302214667) (lf 5302214667)) (node (lf 136904835915945) (lf 765702107344224292) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13892722831) (lf 1144006675268616232) (lf 13892722831) (lf 13892722831)) (node (lf 130853696258190) (lf 7822338308443889827870) (lf 130853696258190) (lf 130853696258190)) (node (lf 114912858316945) (lf 720654014831771656) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121147447) (lf 765702100767555620) (lf 8121147447) (lf 8121147447))) (node (node (lf 83572884127876) (lf 6862873421732043227152) (lf 83572884127876) (lf 83572884127876)) (node (lf 991297) (lf 1144030862041055276) (lf 991297) (lf 991297)) (node (lf 5973286937) (lf 765699906978791436) (lf 5973286937) (lf 5973286937)) (node (lf 140204243271902) (lf 8707709972986590625834) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 88521357582479) (lf 819738698689249304) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115489988768) (lf 9150512907644345892928) (lf 106115489988768) (lf 106115489988768)) (node (lf 1013431976446263456) (lf 6936714440123032567822) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 1204359) (lf 1204359)) (node (lf 1008911880453030032) (lf 9371702677753190219800) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125908377215173) (lf 123158993305676) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 1098966279941685268) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793767399558) (lf 10939924496) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1044931881915941000) (lf 1144014369366392860) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 112713566560397) (lf 1062972118612672548) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 801734202898137130) (lf 16846282987) (lf 16846282987))) (node (node (lf 10035389090457605750796) (lf 864793393975787578) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 102816619585683) (lf 102265856147496) (lf 102816619585683) (lf 102816619585683)) (node (lf 1744981) (lf 6567779555349635563528) (lf 1744981) (lf 1744981)) (node (lf 991337) (lf 9002812838871671652388) (lf 991337) (lf 991337))) (node (node (lf 10671546503) (lf 8264898028930557345808) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393267) (lf 113261912113206) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608356753915930) (lf 8781388846397831544844) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244303) (lf 1098975073886781488) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (node (lf 10846928731713944436742) (lf 9371783742546483036184) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1646665) (lf 139653010145376) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 8707628896098669903892) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944059559947) (lf 107213658325020) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538124898317) (lf 15033171996) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028331806795) (lf 1099000916034355242) (lf 61028331806795) (lf 61028331806795)) (node (lf 1648386740300103758) (lf 936846589766008882) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 114910844559501) (lf 954870336271843392) (lf 114910844559501) (lf 114910844559501)) (node (lf 958525) (lf 9371954888128416448552) (lf 958525) (lf 958525)) (node (lf 679959) (lf 7674647250169005228040) (lf 679959) (lf 679959)) (node (lf 17114816755) (lf 6567833615037838524454) (lf 17114816755) (lf 17114816755))) (node (node (lf 972865490711134344) (lf 7084387473004291375120) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738221912093) (lf 9371810782835944980538) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321741) (lf 7231916387398939181068) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 882808885621538876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 123155503644696) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 122604942245900) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 7231970434992514236436) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 139651063988252) (lf 1171471) (lf 1171471)) (node (lf 11879669903) (lf 8264961087021922041886) (lf 11879669903) (lf 11879669903)) (node (lf 53331750412365) (lf 1062972120223285308) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 1099005863165591656) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (node (lf 135252212498582) (lf 13422362668) (lf 135252212498582) (lf 135252212498582)) (node (lf 1630359) (lf 6051198665889813790732) (lf 1630359) (lf 1630359)) (node (lf 1126034063100707004) (lf 8707655929791062081578) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10478164980977407000588) (lf 9371864802941729341456) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592317) (lf 9371954898024021098554) (lf 4362592317) (lf 4362592317)) (node (lf 1827023) (lf 936825693676224524) (lf 1827023) (lf 1827023)) (node (lf 3309863) (lf 1099008059235991614) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605869320014209030) (lf 3219847) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128457) (lf 864783491727163420) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980235) (lf 116009886548010) (lf 13758980235) (lf 13758980235)) (node (lf 136904835670185) (lf 90170691403812) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113810124955783) (lf 1335340) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737416605737) (lf 8265096195010743402526) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556937) (lf 6051198663690790535176) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114800375) (lf 9002776810074652622884) (lf 17114800375) (lf 17114800375))) (node (node (lf 116558232961156) (lf 711647907975233552) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362412057) (lf 16643981356) (lf 4362412057) (lf 4362412057)) (node (lf 16711885013) (lf 87970325970956) (lf 16711885013) (lf 16711885013)) (node (lf 8120967233) (lf 1098971775351898154) (lf 8120967233) (lf 8120967233))) (node (node (lf 999887088878010510) (lf 1008889885857382424) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 614467) (lf 136352327729216) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 846754799432466446) (lf 1892581) (lf 1892581)) (lf 3162431)))) (node (node (node (node (lf 1335435) (lf 3440975) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 10200907800) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 116562057658446) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 6936714443421567451156) (lf 7852630117) (lf 7852630117))) (node (node (lf 1812062219) (lf 878288798956634136) (lf 1812062219) (lf 1812062219)) (node (lf 10994736873683535806474) (lf 954868679756480540) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121510062301325) (lf 1099000915631702052) (lf 121510062301325) (lf 121510062301325)) (node (lf 15772246187) (lf 1044928582776586282) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417992845) (lf 954870335869190202) (lf 88520417992845) (lf 88520417992845)) (node (lf 1089973376620322978) (lf 9150485872852442087464) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726248130400632852) (lf 8707601867903835865096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905708437736) (lf 8560136017098110894116) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1677910025) (lf 819734300642869264) (lf 1677910025) (lf 1677910025)) (node (lf 1126003273486450858) (lf 9371900852629469298742) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1810587) (lf 747674508118507532) (lf 1810587) (lf 1810587)) (node (lf 3440913) (lf 846774590641766450) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 9150449835259330035736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 1004392885984198664) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 792714902438805524) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 107214597963804) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055082509) (lf 6715371534432717832222) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 1004406082808283184) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 882808891795603516) (lf 16040943823) (lf 16040943823))) (node (node (lf 114910844690577) (lf 13423370312) (lf 114910844690577) (lf 114910844690577)) (node (lf 11363716799950563344404) (lf 900819985864507436) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1777875) (lf 8560136001704948105224) (lf 1777875) (lf 1777875)) (node (lf 16846250171) (lf 8560090982201348735014) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378259) (lf 9150422809263519252496) (lf 1946378259) (lf 1946378259)) (node (lf 35738356244535) (lf 9150485882748046737466) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241755165) (lf 6936777489418304241676) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 1098981670956548156) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128487) (lf 139648178307096) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 1004406080526581774) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 9002857866071852417044) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87420906365067) (lf 918841536971112478) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040468623) (lf 8264979101420431556638) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412305) (lf 1099009165928333422) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662549) (lf 6567788577942053109796) (lf 16443662549) (lf 16443662549))) (node (node (lf 5704425491) (lf 16644595832) (lf 5704425491) (lf 5704425491)) (node (lf 991287) (lf 1117004865827602476) (lf 991287) (lf 991287)) (node (lf 6510288981) (lf 6936642381429482881036) (lf 6510288981) (lf 6510288981)) (node (lf 8523833407) (lf 7231925411090868355114) (lf 8523833407) (lf 8523833407))) (node (node (lf 10478164998020038557708) (lf 9150593946049359642640) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4362575921) (lf 7527172407557188288576) (lf 4362575921) (lf 4362575921)) (node (lf 6510321745) (lf 6051198666989325418510) (lf 6510321745) (lf 6510321745)) (lf 3244331))) (node (node (node (lf 110511187370119) (lf 3408255) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402149) (lf 1116985074618007580) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388921925) (lf 1004396186398179364) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129196200) (lf 1062939682751217700) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9346855575561) (lf 837769597188259894) (lf 9346855575561) (lf 9346855575561)) (node (lf 11215908654132547092496) (lf 123155906297886) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1008921229322191048) (lf 738678308946083848) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577880247) (lf 7231916400593078714404) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080579607) (lf 900799095143366672) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 102266795671606) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 1062937482385784844) (lf 15101272217) (lf 15101272217)) (node (lf 3195139) (lf 801737494856351792) (lf 3195139) (lf 3195139))) (node (node (lf 123705863954585) (lf 6198817661073102192664) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 113263120072776) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 8707709957593427836942) (lf 1876131) (lf 1876131)) (lf 3195205))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863905425) (lf 7822131139562495524888) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681115943860034904130) (lf 136352864600136) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925315) (lf 765699907515662356) (lf 1925315) (lf 1925315))) (node (node (lf 110511187435657) (lf 107212047613968) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289445) (lf 360476) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344237589254090412032012) (lf 950362886474530852) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255299691) (lf 801732003874881574) (lf 8255299691) (lf 8255299691))) (node (node (lf 44533509398543) (lf 12215148598) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953460905) (lf 9372062969021915398174) (lf 12953460905) (lf 12953460905)) (node (lf 1008921229187940496) (lf 882793497022201864) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2039929) (lf 9002803831672416895012) (lf 2039929) (lf 2039929))) (node (node (lf 3691241495) (lf 6715326490739862650896) (lf 3691241495) (lf 3691241495)) (node (lf 34638576115755) (lf 105565330604086) (lf 34638576115755) (lf 34638576115755)) (node (lf 761931) (lf 6493992581253686394892) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 7231970450385677025328) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 9371765728147973521432) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 139651802185806) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 8781388850795878055956) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 1008913529116033048) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131685) (lf 13690830876) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306960629901) (lf 950362886877184042) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429720636300764741676) (lf 96767761170480) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 97317584773263) (lf 1116994973108994106) (lf 97317584773263) (lf 97317584773263)) (node (lf 417829) (lf 9371873823335123632168) (lf 417829) (lf 417829)) (node (lf 8117540287063797563540) (lf 7674593206973476683784) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056315) (lf 1098968476817014820) (lf 2056315) (lf 2056315))) (node (node (lf 88520954912905) (lf 6863008529720864587792) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548349) (lf 139650191573046) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 7231889365801174908940) (lf 2056403) (lf 2056403)) (node (lf 3408153) (lf 1098976173398409266) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 13221666949) (lf 13221666949)) (node (lf 127005875314855) (lf 9150503878454858579992) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 1004384090159480844) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 801722101693562900) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 112161125400604) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538124849165) (lf 9371702681051725103134) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297862) (lf 122607492382770) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696983758) (lf 129753110380606) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7674638256168252833928) (lf 1144026468625399884) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307680295) (lf 1116992771199516716) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 8560226073697495678984) (lf 1728711) (lf 1728711)) (node (lf 16443613373) (lf 8707709970787567370278) (lf 16443613373) (lf 16443613373))) (node (node (lf 10671579275) (lf 105562780467216) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956063) (lf 9150512904345811009594) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810645) (lf 846753699920838668) (lf 1810645) (lf 1810645)) (node (lf 3195173) (lf 8560226102284798001212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133852274697) (lf 3342703) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786647049) (lf 954849988058529820) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 1004392886789505044) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282196222757367775272) (lf 9003074038853966594068) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 113809185431687) (lf 1008898686447255592) (lf 113809185431687) (lf 113809185431687)) (node (lf 96768433111182) (lf 105563719991326) (lf 96768433111182) (lf 96768433111182)) (node (lf 12396576851988690042896) (lf 7231754255613330292744) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1117027414004498644) (lf 6494019616045590200356) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5704491029) (lf 6198790635077291409424) (lf 5704491029) (lf 5704491029)) (node (lf 8120623129) (lf 1144027563506122796) (lf 8120623129) (lf 8120623129)) (node (lf 8120967257) (lf 9002677717688710758412) (lf 8120967257) (lf 8120967257)) (node (lf 1148555360443678942) (lf 7231970447087142141994) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10551960982613777367054) (lf 711652306021744664) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115489988768) (lf 112163071557696) (lf 106115489988768) (lf 106115489988768)) (node (lf 8302034753247350751392) (lf 846764700405825550) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (node (lf 1008894837821472912) (lf 7822176175558769311768) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747322053) (lf 116561923440716) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 882793497827508244) (lf 1597603) (lf 1597603))) (node (node (lf 7379382255801213173892) (lf 878307490117713936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044931881915957412) (lf 1008906378532012060) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130306155323595) (lf 1004410480049553444) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 1062940782262845478) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398537) (lf 1116999922186387510) (lf 44533509398537) (lf 44533509398537)) (node (lf 105564995911824) (lf 100066832859176) (lf 105564995911824) (lf 105564995911824)) (node (lf 1728707) (lf 1098966279136378888) (lf 1728707) (lf 1728707)) (node (lf 8121131113) (lf 8560090981101837107236) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282175639) (lf 9150296708473952649232) (lf 12282175639) (lf 12282175639)) (node (lf 94905178115550791936065562) (lf 112162400469046) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1007691) (lf 7674584201973245181964) (lf 1007691) (lf 1007691)) (node (lf 3293449) (lf 8781496952580097933360) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 125355601207458) (lf 8264979098121896673304) (lf 125355601207458) (lf 125355601207458)) (node (lf 15503843527) (lf 139652204838996) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 6567806583544469602324) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 89620801110044) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898341) (lf 1008922871206674460) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854107422429315212) (lf 1062965521945559082) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1062946279820984368) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 918839888039215168) (lf 114908697043081) (lf 114908697043081)) (node (lf 7852154901) (lf 9371900844932887904296) (lf 7852154901) (lf 7852154901)) (node (lf 729159) (lf 6936768480020026228744) (lf 729159) (lf 729159)) (node (lf 2056435) (lf 9003083054849314373668) (lf 2056435) (lf 2056435))) (node (node (lf 720660063086346376) (lf 100065222246416) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4094124061) (lf 8265006138411358617658) (lf 4094124061) (lf 4094124061)) (node (lf 2056347) (lf 6567833600744187363340) (lf 2056347) (lf 2056347)) (node (lf 3391773) (lf 8781713126461723738162) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 116558433779736) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 950362884863918092) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 8781451901190661357588) (lf 16577847527) (lf 16577847527))) (node (node (lf 112159850864778) (lf 123158389325852) (lf 112159850864778) (lf 112159850864778)) (node (lf 90673421238057828838834188) (lf 1144001175226777630) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092016033906830) (lf 1004417078730031164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 1062957274937262148) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (node (lf 135252212596902) (lf 1116994970222805036) (lf 135252212596902) (lf 135252212596902)) (node (lf 2023647) (lf 6051171644292049518604) (lf 2023647) (lf 2023647)) (node (lf 137455329968316) (lf 792726997066711082) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 837756402512576650) (lf 9150485859658302554128) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216672799) (lf 9371900854828492554298) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040479) (lf 8707709956493916209164) (lf 1040479) (lf 1040479)) (node (lf 3211559) (lf 8781695117560772362300) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 1144001175226662940) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291179273090748661770) (lf 116008409350164) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608430249) (lf 792723705108496420) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671480971) (lf 100066497314860) (lf 10671480971) (lf 10671480971)) (node (lf 130853696225422) (lf 112160789856286) (lf 130853696225422) (lf 130853696225422)) (node (lf 123709085573321) (lf 6936615357632695353352) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800631) (lf 7674611236765148987428) (lf 8523800631) (lf 8523800631))) (node (node (lf 954846693886673028) (lf 7526956208386795044880) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 335897) (lf 15033172012) (lf 335897) (lf 335897)) (node (lf 8120901657) (lf 792721504743063564) (lf 8120901657) (lf 8120901657)) (node (lf 8523817057) (lf 8781496949281563050026) (lf 8523817057) (lf 8523817057))) (node (node (lf 8191075032088930599054) (lf 837753097467166744) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953452704) (lf 116561118134336) (lf 12953452704) (lf 12953452704)) (node (lf 843877) (lf 6936723447322287325198) (lf 843877) (lf 843877)) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 837753097467297816) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 136353133035596) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 6272631656766815633428) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793767399556) (lf 13087408144) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1400875) (lf 918836583665713180) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 1071972720797663268) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 846770199171924010) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605750792) (lf 878307492936286266) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133603213631667) (lf 9150422822457658785832) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 6936714436824497684488) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554793) (lf 846766894060372004) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282224791) (lf 92368640737296) (lf 12282224791) (lf 12282224791)) (node (lf 103916399583387) (lf 8265096208204882935862) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810643) (lf 9002749775282748817420) (lf 1810643) (lf 1810643)) (node (lf 3293455) (lf 8707746005082144538672) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912192706764834) (lf 7379562404179991855128) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 44535120453641) (lf 9372063005305799114848) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 9002776801278559600660) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957888523) (lf 10939105308) (lf 24740957888523) (lf 24740957888523)) (node (lf 59927477723179) (lf 1117015860944044060) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028331806735) (lf 950357389721616432) (lf 61028331806735) (lf 61028331806735)) (node (lf 1648386740300070990) (lf 1044932980823097394) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 97317584773257) (lf 1008913531800387648) (lf 97317584773257) (lf 97317584773257)) (node (lf 303125) (lf 136350717116456) (lf 303125) (lf 303125)) (node (lf 581655) (lf 846751500897583112) (lf 581655) (lf 581655)) (node (lf 17114816747) (lf 6936768496512700645414) (lf 17114816747) (lf 17114816747))) (node (node (lf 972865490711117960) (lf 7527109330774125920272) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094009373) (lf 7822320309438543102010) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 8560081960708442816524) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 936852081955291196) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3228009) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 9150593950447406153752) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 1062972117002059788) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 8560136008302017871892) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789811215) (lf 819744752982736926) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040468651) (lf 100066161770526) (lf 16040468651) (lf 16040468651)) (node (lf 44535523155985) (lf 1071979319478042684) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121131093) (lf 1099008062188847212) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (node (lf 532535) (lf 1117002666804314156) (lf 532535) (lf 532535)) (node (lf 2023575) (lf 6272559594774731063308) (lf 2023575) (lf 2023575)) (node (lf 134156258083004) (lf 9002803834970951778346) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10478164998020038606868) (lf 113259361976336) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592305) (lf 136351925076026) (lf 4362592305) (lf 4362592305)) (node (lf 2089183) (lf 1062926485121646604) (lf 2089183) (lf 2089183)) (node (lf 3326247) (lf 9003074085033454960744) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605869320014209028) (lf 3416479) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7046766601) (lf 954855485616750620) (lf 7046766601) (lf 7046766601)) (node (lf 15772278987) (lf 122606956314666) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425608) (lf 882795697656070180) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13892837519) (lf 1597484) (lf 13892837519) (lf 13892837519)) (node (lf 26941055115281) (lf 116558836432926) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912724066449) (lf 6936642379230459625480) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130791) (lf 6567833613938326896676) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558434312324) (lf 756683904920027152) (lf 116558434312324) (lf 116558434312324)) (node (lf 8120705049) (lf 17046683692) (lf 8120705049) (lf 8120705049)) (node (lf 14564368537) (lf 882793497290637324) (lf 14564368537) (lf 14564368537)) (node (lf 211114689232960) (lf 8707746001783609655338) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 999886538786652302) (lf 10200776728) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 139650862661696) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 7231970431693979353102) (lf 1925349) (lf 1925349)) (lf 3350935)))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 1116976278525018136) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 9150539936938691559502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 738671706910261268) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 878301993096364056) (lf 2885804043) (lf 2885804043)) (node (lf 10994736881380117200906) (lf 12885426204) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323533) (lf 950352991003951142) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 1062942981286101034) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97316511015053) (lf 1008908582051905594) (lf 97316511015053) (lf 97316511015053)) (node (lf 1089971177395601554) (lf 9371846801737359360040) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704738771093) (lf 9002749773083725561864) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905708437720) (lf 8707709969688055742500) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1677893641) (lf 837748699420786704) (lf 1677893641) (lf 1677893641)) (node (lf 1126003273486450842) (lf 123157516910646) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1827019) (lf 6494019602851450667020) (lf 1827019) (lf 1827019)) (node (lf 3457297) (lf 8560136024794692288562) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 12282306727) (lf 109961363914776) (lf 12282306727) (lf 12282306727)) (node (lf 57729796874249) (lf 950352988990685192) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 8707655917696434176020) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217707533) (lf 102265520603164) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416805) (lf 7822176178857304195102) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 116010288398384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452495) (lf 936852087324147772) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6493974569610265067656) (lf 954875282128011340) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1499191) (lf 918834384642424876) (lf 1499191) (lf 1499191)) (node (lf 1827033) (lf 8707709954294892953608) (lf 1827033) (lf 1827033)) (node (lf 16846332141) (lf 846767993571999782) (lf 16846332141) (lf 16846332141))) (node (node (lf 1946378251) (lf 9371783738148436525072) (lf 1946378251) (lf 1946378251)) (node (lf 35738356244511) (lf 112162668904506) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305045) (lf 801717703647051788) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 7674728343549600366652) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 2751782921) (lf 9372062965723380514840) (lf 2751782921) (lf 2751782921)) (node (lf 7969930299079227113608) (lf 116009215361044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282196222757368004680) (lf 882786895388983316) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9731956875) (lf 954870333990141982) (lf 9731956875) (lf 9731956875)) (node (lf 11476983951) (lf 102265185058846) (lf 11476983951) (lf 11476983951)) (node (lf 53331750395977) (lf 5460866824533992112136) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712114405) (lf 6936723459416915230756) (lf 16712114405) (lf 16712114405))) (node (node (lf 1946361877) (lf 17046986878) (lf 1946361877) (lf 1946361877)) (node (lf 4362526745) (lf 1144026463994478636) (lf 4362526745) (lf 4362526745)) (node (lf 5973385289) (lf 666609714825691148) (lf 5973385289) (lf 5973385289)) (node (lf 8523800639) (lf 8560090984400371990570) (lf 8523800639) (lf 8523800639))) (node (node (lf 1302559) (lf 9371954874934276915216) (lf 1302559) (lf 1302559)) (node (lf 532541) (lf 7600959383852160712768) (lf 532541) (lf 532541)) (node (lf 12986944728738600517712) (lf 738678309348737038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309867))) (node (node (node (lf 84122371432581) (lf 3506559) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121824393) (lf 1144006672784883740) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162629) (lf 950356289404665892) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020815994978472) (lf 1071946882005975076) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 26939175854093) (lf 878304194132918326) (lf 26939175854093) (lf 26939175854093)) (node (lf 1369129474381414440) (lf 9150593953745941037086) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8265082710607389065360) (lf 747685508200841224) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114783975) (lf 7674638258362913259556) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910023) (lf 1008885487810871312) (lf 1677910023) (lf 1677910023)) (node (lf 34638710399027) (lf 9150422830154240180278) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711885001) (lf 1071944681640542220) (lf 16711885001) (lf 16711885001)) (node (lf 3219847) (lf 8707664940288851722288) (lf 3219847) (lf 3219847))) (node (node (lf 106113677910161) (lf 711652306961285144) (lf 106113677910161) (lf 106113677910161)) (node (lf 46734412161093) (lf 9150512912042392404040) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 8781496933888400261134) (lf 1925351) (lf 1925351)) (lf 3227973))))) (node (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 123708011454617) (lf 8264852997332330070040) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681079912863791333380) (lf 139651399532616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 792721505279934484) (lf 1925283) (lf 1925283))) (node (node (lf 110512261177481) (lf 878288798419763216) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447385737) (lf 136347495268380) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827885064449117683724) (lf 1004406082002976804) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960523) (lf 846768000148668454) (lf 7449960523) (lf 7449960523))) (node (node (lf 26939175837705) (lf 12214362166) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879653521) (lf 864783491727196200) (lf 11879653521) (lf 11879653521)) (node (lf 696403) (lf 936836692550746120) (lf 696403) (lf 696403)) (node (lf 8121147509) (lf 6936777502612443775012) (lf 8121147509) (lf 8121147509))) (node (node (lf 10268893331) (lf 6862900443329807499280) (lf 10268893331) (lf 10268893331)) (node (lf 67624193450027) (lf 9150449851752004452406) (lf 67624193450027) (lf 67624193450027)) (node (lf 761883) (lf 6567779557548658819084) (lf 761883) (lf 761883)) (node (lf 3547567) (lf 7674692308155511570480) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 3020234789) (lf 7379535382582227583000) (lf 3020234789) (lf 3020234789)) (node (lf 13893181639) (lf 123159530176596) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 9002749779680795328532) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403045515) (lf 10939990040) (lf 10403045515) (lf 10403045515)) (node (lf 33538393350187) (lf 1117004865827602460) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854109071898132676) (lf 1004406082405629994) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726093) (lf 882802294725836848) (lf 15906726093) (lf 15906726093))) (node (node (lf 114909770817679) (lf 1116999922454822970) (lf 114909770817679) (lf 114909770817679)) (node (lf 417813) (lf 8265096200508301541416) (lf 417813) (lf 417813)) (node (lf 9003002018649834406036) (lf 6567806576947399835656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523833403) (lf 9003056033251550101540) (lf 8523833403) (lf 8523833403))) (node (node (lf 119307817394325) (lf 7084369458605781860368) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362575931) (lf 9372062982216054931510) (lf 4362575931) (lf 4362575931)) (node (lf 1728667) (lf 7674611223571009454092) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 8560226096787239862322) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 9371864807339775852568) (lf 15503646887) (lf 15503646887)) (node (lf 128106595147973) (lf 950349690724188172) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 7674647256766074994708) (lf 16577798375) (lf 16577798375))) (node (node (lf 79174300680324) (lf 112163272884252) (lf 79174300680324) (lf 79174300680324)) (node (lf 59927477723173) (lf 819741997224263710) (lf 59927477723173) (lf 59927477723173)) (node (lf 8191291231262545068174) (lf 1062965522482430002) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255348851) (lf 134151156957246) (lf 8255348851) (lf 8255348851))) (node (node (lf 1204243) (lf 13826023502) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 900822184887795756) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023635) (lf 8707800026287440527368) (lf 2023635) (lf 2023635)) (node (lf 16443482301) (lf 8781496947082539794470) (lf 16443482301) (lf 16443482301))) (node (node (lf 12550660251) (lf 9150449830861283524624) (lf 12550660251) (lf 12550660251)) (node (lf 34638576148511) (lf 8265096210403906191418) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810637) (lf 7231970430594467725324) (lf 1810637) (lf 1810637)) (node (lf 3227941) (lf 8707800054874742849596) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128485) (lf 1008893184392282140) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 950352989795991572) (lf 1663051) (lf 1663051)) (node (lf 13282196222757233557544) (lf 9003083046053221351444) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10671497359) (lf 1008913530189774888) (lf 10671497359) (lf 10671497359)) (node (lf 130853696258214) (lf 9150449838557864919070) (lf 130853696258214) (lf 130853696258214)) (node (lf 114912858317001) (lf 7674476113383164837896) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 6567806592340562624548) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235091) (lf 684626311150501904) (lf 117108257235091) (lf 117108257235091)) (node (lf 532521) (lf 1008922871206674476) (lf 532521) (lf 532521)) (node (lf 6510288921) (lf 738678309214519308) (lf 6510288921) (lf 6510288921)) (node (lf 140204511772894) (lf 7674692304856976687146) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 86441664369572064459407374) (lf 756688302966538264) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953551024) (lf 7822347334334842257472) (lf 12953551024) (lf 12953551024)) (node (lf 1013431976714764448) (lf 6272631653468280750094) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079192) (lf 8264898033328603856920) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125907840344261) (lf 9150539935839179931724) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 1044923084413141012) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454313395251101828) (lf 918841536031588368) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044928033423917192) (lf 12214255644) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724082829) (lf 1044957720103157796) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 1098969579281874982) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035244958226898321416) (lf 1144014371850010678) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1466419) (lf 9371765736944066543656) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 6125057697579801018376) (lf 1990867) (lf 1990867)) (node (lf 991349) (lf 8707664933691781955620) (lf 991349) (lf 991349))) (node (node (lf 10671546515) (lf 9371657637358869921808) (lf 10671546515) (lf 10671546515)) (node (lf 103916399648939) (lf 9150503894947532996662) (lf 103916399648939) (lf 103916399648939)) (node (lf 614427) (lf 8560027917512914272268) (lf 614427) (lf 614427)) (node (lf 3326217) (lf 9002857881465015205936) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 2483200005) (lf 2483200005)) (node (lf 1026913085091496068) (lf 102264782405656) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893165191) (lf 9372062998708729348180) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 6936741465019331723284) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 107212987154460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 14227767324) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1062972119015325738) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1648386740300103782) (lf 1098975076840013872) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 97317584773261) (lf 918841539252813888) (lf 97317584773261) (lf 97317584773261)) (node (lf 499749) (lf 123156577386536) (lf 499749) (lf 499749)) (node (lf 729111) (lf 7674638242969750470664) (lf 729111) (lf 729111)) (node (lf 2056427) (lf 6567806593440074252326) (lf 2056427) (lf 2056427))) (node (node (lf 972865490711134356) (lf 9150404794865009737744) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 33539064438813) (lf 105565599039546) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956932425629850) (lf 6936768482219049484300) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440925) (lf 9003074055346641010738) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663461) (lf 9150539907251877609496) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035269) (lf 1004406080392364044) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 9002812830075578630164) (lf 16040911047) (lf 16040911047))) (node (node (lf 112159649513604) (lf 1335324) (lf 112159649513604) (lf 112159649513604)) (node (lf 90673421238059478307602444) (lf 7379517371482252951582) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 1044951124644003900) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 1098986071956291652) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 1144030864524427348) (lf 10403094675) (lf 10403094675)) (node (lf 135252212596886) (lf 12885426220) (lf 135252212596886) (lf 135252212596886)) (node (lf 1826967) (lf 6936615359831718608908) (lf 1826967) (lf 1826967)) (node (lf 137455329837244) (lf 7231916403891613597738) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 33537050976269) (lf 112159850332176) (lf 33537050976269) (lf 33537050976269)) (node (lf 11732696719620923899934) (lf 123157785346106) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 778271) (lf 8781496932788888633356) (lf 778271) (lf 778271)) (node (lf 3227943) (lf 9003056046445689634876) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670217) (lf 819747494782369820) (lf 3288670217) (lf 3288670217)) (node (lf 13893214411) (lf 116009483894820) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899561) (lf 801730904363253796) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113810124955787) (lf 102265520603180) (lf 113810124955787) (lf 113810124955787)) (node (lf 130853293572238) (lf 9150503881753393463326) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912858284177) (lf 7674485120582419595272) (lf 114912858284177) (lf 114912858284177)) (node (lf 113039213253971786519593014) (lf 8707628904894762926116) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 116558434312338) (lf 83572547584016) (lf 116558434312338) (lf 116558434312338)) (node (lf 991273) (lf 1117015860944044076) (lf 991273) (lf 991273)) (node (lf 15101272277) (lf 801728703997820940) (lf 15101272277) (lf 15101272277)) (node (lf 8523817025) (lf 1044928579018145834) (lf 8523817025) (lf 8523817025))) (node (node (lf 999887088878043286) (lf 864774695634042904) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115489988768) (lf 9371900858127027437632) (lf 106115489988768) (lf 106115489988768)) (node (lf 876647) (lf 6936741461720796839950) (lf 876647) (lf 876647)) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 954846689523761176) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 139651667968076) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 6493992585651732906004) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 1144021517400522768) (lf 1006739467) (lf 1006739467)) (node (lf 10994520700901422022666) (lf 12482723868) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306155323589) (lf 1071979317867429924) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 882798996190953514) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605734408) (lf 900827140340645946) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133602945163411) (lf 105564391079976) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632900) (lf 738665109840494600) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641238745) (lf 7231970443788607258660) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282159239) (lf 9150341744470226436112) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 116560447045686) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810635) (lf 6567788564747913576460) (lf 1810635) (lf 1810635)) (node (lf 3375377) (lf 9003056039848619868208) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 10847144904496058220550) (lf 7822284261949826400280) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874309) (lf 139654620758136) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 6567833605142233874452) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559941) (lf 13086588956) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403964941) (lf 16643981340) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556295) (lf 1004400585250062384) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773485263) (lf 1062947379332612146) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114909770817673) (lf 12886237248) (lf 114909770817673) (lf 114909770817673)) (node (lf 958501) (lf 139649252048936) (lf 958501) (lf 958501)) (node (lf 974871) (lf 7231970428395444469768) (lf 974871) (lf 974871)) (node (lf 17114816699) (lf 8560081975002093977638) (lf 17114816699) (lf 17114816699))) (node (node (lf 1269787) (lf 8264979093723850162192) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 8265042167208377647162) (lf 12953559227) (lf 12953559227)) (node (lf 6241820749) (lf 8707655913298387664908) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 1044938474622795836) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 3288670247) (lf 9371954879332323426328) (lf 3288670247) (lf 3288670247)) (node (lf 128107668971721) (lf 1098994316951322636) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 8707709960891962720276) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961376916589078724614) (lf 864780749256523806) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11879637135) (lf 9150404802561591132190) (lf 11879637135) (lf 11879637135)) (node (lf 53331750412361) (lf 129757338239038) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114419) (lf 6272640672762163413028) (lf 16712114419) (lf 16712114419))) (node (node (lf 7748434236364146507923) (lf 1144037463741677664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 450601) (lf 1144024264971190316) (lf 450601) (lf 450601)) (node (lf 9076798002143725928598) (lf 6493920523659648335884) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2089087) (lf 6936777505910978658346) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020038606860) (lf 116557896908816) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 532543) (lf 139650460008506) (lf 532543) (lf 532543)) (node (lf 1826975) (lf 1098955282677481484) (lf 1826975) (lf 1826975)) (lf 3162411))) (node (node (node (lf 84122371432583) (lf 3359103) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318121824421) (lf 1008898681950502940) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893197963) (lf 129756533358700) (lf 13893197963) (lf 13893197963)) (node (lf 1117020816129425576) (lf 936838893184614436) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7600770206283894702214) (lf 139648916504620) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416605713) (lf 9150539910550412492830) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556881) (lf 666607515802435592) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130743) (lf 6936768495413189017636) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 819734300642738192) (lf 1237015) (lf 1237015)) (node (lf 8120508441) (lf 7822257256844736544822) (lf 8120508441) (lf 8120508441)) (node (lf 15101272265) (lf 936836692819181580) (lf 15101272265) (lf 15101272265)) (node (lf 3162371) (lf 9003056036550084984874) (lf 3162371) (lf 3162371))) (node (node (lf 88521357598865) (lf 1116976278524887064) (lf 88521357598865) (lf 88521357598865)) (node (lf 1630403) (lf 112163608428616) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 7674692289463813898254) (lf 1990885) (lf 1990885)) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3539279) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 6863008534118911098904) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 9371900865823608832078) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 7231862348601457147924) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 878304192119652376) (lf 9597722763) (lf 9597722763)) (node (lf 15772115115) (lf 13422362652) (lf 15772115115) (lf 15772115115)) (node (lf 130306960629957) (lf 950356289807319082) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 1098971778305130538) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 1008913531397734458) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089973376418857106) (lf 112161460944936) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007206549) (lf 6567788562548890320904) (lf 134705007206549) (lf 134705007206549)) (node (lf 1121531563521933528) (lf 8781496945983028166692) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330573011789929414664) (lf 9664036880) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126003273486385306) (lf 9150593966940080570422) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 2056415) (lf 6567806579146423091212) (lf 2056415) (lf 2056415)) (node (lf 3522833) (lf 8707709977384637136946) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (node (lf 11342766215) (lf 9150485864056349065240) (lf 11342766215) (lf 11342766215)) (node (lf 99135754527527676485877828) (lf 1004399483054063624) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 8781442893991406600212) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 107214866432028) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350157) (lf 8264898036627138740254) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929432590) (lf 1044957720908464176) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718439) (lf 1044938478381236284) (lf 17114718439) (lf 17114718439))) (node (node (lf 7674566190327676371080) (lf 954875284275494988) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4228309043) (lf 927841584031383596) (lf 4228309043) (lf 4228309043)) (node (lf 1777863) (lf 8781496930589865377800) (lf 1777863) (lf 1777863)) (node (lf 16846332093) (lf 7231970444888118886438) (lf 16846332093) (lf 16846332093))) (node (node (lf 3959660571) (lf 7379562399781945344016) (lf 3959660571) (lf 3959660571)) (node (lf 69823350956091) (lf 9150503897146556252218) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305037) (lf 7674647252368028483596) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 8560172059089269456956) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271623) (lf 3162479) (lf 13745036271623) (lf 13745036271623)) (node (lf 7046766631) (lf 756691601501437980) (lf 7046766631) (lf 7046766631)) (node (lf 8560226109437932765320) (lf 738671708319547412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282196222757368004648) (lf 1062930883168157716) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 113809185431691) (lf 13087522846) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040419495) (lf 9150422816960100646942) (lf 16040419495) (lf 16040419495)) (node (lf 44535388905489) (lf 720652915320127496) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712114389) (lf 747687702258040868) (lf 16712114389) (lf 16712114389))) (node (node (lf 46731190542357) (lf 17047249022) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120705079) (lf 954876376337989676) (lf 8120705079) (lf 8120705079)) (node (lf 8120901717) (lf 7231790286609372577804) (lf 8120901717) (lf 8120901717)) (node (lf 8523735103) (lf 8707664936990316838954) (lf 8523735103) (lf 8523735103))) (node (node (lf 10551960965571011592206) (lf 136349106503696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575921) (lf 7822320312737077985344) (lf 4362575921) (lf 4362575921)) (node (lf 123709890896033) (lf 747685508603494414) (lf 123709890896033) (lf 123709890896033)) (lf 3457325))) (node (node (node (lf 110511187370117) (lf 3539327) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104984289447) (lf 100059182366748) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388872717) (lf 1004399484933111844) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 1098968479770247204) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898509) (lf 1008906383028650038) (lf 44531361898509) (lf 44531361898509)) (node (lf 1369121227708629008) (lf 9371954882630858309662) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 941365585509941392) (lf 765699906710355976) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114783927) (lf 8560081973902582349860) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691192343) (lf 9663905808) (lf 3691192343) (lf 3691192343)) (node (lf 34638710399019) (lf 9371783759039157452854) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564270233) (lf 1098966279404814348) (lf 14564270233) (lf 14564270233)) (node (lf 3227907) (lf 8781451916583824146480) (lf 3227907) (lf 3227907))) (node (node (lf 123705863954577) (lf 6715326495137909162008) (lf 123705863954577) (lf 123705863954577)) (node (lf 46734143692805) (lf 116561655005256) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990887) (lf 8781587005880947834894) (lf 1990887) (lf 1990887)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p32692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0608d19000641a4695400380062c1c69c400386f60e4c1c880031a5e030468c82a504c6085419a833719f2352c0178b5104521f0c43787d71a8a413a5a8c0c11a3231046218d42960f03041978d188e4702ac2d740d18c5a1d3a001d065000640ec67380c11a32310462180d11a720e3c1c983911a560ac46a384a5207e0332068c00301823464156906b1a550336066800901a1000e0608d1900060cbc8338d38869315f42ab40038006088c06087231a31000e83280031a82030468c8c43065e34e41c983d7160e094469283490ece2d443af82d91a91000e832837b0182346410a8c41188609348358d2b20da3494001886f0f860cd419b832f19f2352c69c802f07260e441148d438c46187c6a18d47008a124480b506d8446030468c823d0e470cd419b8cf90e46352a835d06501823464834c38f065e34e2833c3e31a0d0a5e11186cd06920a5c12550658182346419a833719f2352c81cc2232071418e2de8526a0c31bdc2be86730e3d124e2d78fdf0926033a3ffc83d0ffd40ee0608d19055e0b1481d505f819e129624a84a50b5d417601e816aa08f028c823505b8c8e183a82cc42b00450a661f8851508110a5e0098320805f030468c8025006600bc6a18cf90a4205440b940038fae1f2c14c82970bde000c11b50578c4e19e282ac0c1064a346202dc05b0495215602290168e471b2c7ec471b8e36150439147798ef21f5a3f0c86b10a9072e0e581c900451de63bc87e105f93f6e315904c90bb171c3a747778eee00123bdc77b00091ea6435885c8f0f1d243a08fde88430fd42518420893f08747ed4491893e12442d747558f0e1ea23a6c74d0b321d52829c3f50841414602d85568efb08c442d423b843a00fc115423190e61f8a116c21d045903063be80c106f6087411d8d33206e352c19c8230a06f087481b423199f2010c0a882310bee0c7a81ac21d206940e60a886a4a00721bc3e5477d843634cc10c8d2b043a1df467c804302a208c42fb8635063e400c6a540c181821f646a5821d0456010c19c8cf88fb3087431a822c8183030411d8d328f031e043e7423b843a0c9c1948cf91a96010c31a8230818308ec697821d018233e40218151046217dc3188635063e351c6a587d920720aac160903ba07634aa81cc24d05fa1f843bc87d71a8a34ac801c38f066634e26a2c68305311f6611d8d2f07aa3502346c68d0d1e16ba3c8c7cb10de1f82124c60f0046092430780230e02065e0cb835281830304695877d843a40e2060c0c1067a08d419c8d4a846b087431a86cb0462002c18e40c18672352c126823b1a5e087431a86cb0462002c0078025007e011c18e8ce71a86026415482970fae1f643bc877d0f9a030411e8d2481830fc411a85ed0c76190c060860f1a92120c3458d46847708748018cf9064e1e441988339047634cc6958d391a96093413b82850d96086431a8d251a8a08c431f800b007e1a9418e8ce706f60cf411a90510f9a21cc3ec423ba07a350c10e822d047608aa828c099053a1a0c827c7451a8d413610e8230a0970fd40238637083941261fa80470c6e107a823c6910545411610e862b0459410e43787d6a0831a4435550038086087462082310c6e18d46a583291a6605440b9816b0aea1714801503f825e341a257c5c7095d33be2e28526909b21ac3fe46a58d960c7a11dc04319f200fc673802500160fc410e85f70c2218ac31886351a8a351c6a584830a2a102c3fc87fd0ef21e043e5884d10ba08ec6958683056e1a9211dc2d505a60b446a48cef1a4a1a0431e804f042e17c411d86c9067a0c74699503d843a011c31b822e8f8f217434dc86b0f8d02b634d80ad05451e463c8903919f140ee1c78d38a0730cc419383391a7234cc6a5838f206f18d4365831f001608c23c8c043046217dc31a8d4b06660ca469c8d33071e054418f40c18f221fe40608165081540d618c831b001617dc11850338432013c11b503190f21eda817c62f0e9540b629c87bb10da20c2815cb0113be035461150298d961b92813d029204e273c26889d4a053272c5fb84d517f5409e26f84d918154096026863f046d19f633e8ae89013219c40450238ba215dc27c85e48cfb2b0432d8b008cf719f42f9867aa0431744285856f0aad407e2e885790bcd40762e884e908de131a7fec5d31ff93b5e10b821504323b5a229c0a3018d111e22984470aad31466288c530aad406e34a86c4a0331cec39c860e88cb0714011445f88ca14fc22f501787ea148431984208d2b1a5434985aea02b15fc0d850138afe06ca333c8751049199633385ed0cc940462dc8519201f074c806c827201721b43d750098b6a074c2ee90078f5a21d4420500588d21212801c21d046205cc31a8522a0031bd4378872f0c1d3ffe2e9842708de139c2634ffd884e132a7fdc4271ff3174427684c69fef1cdc3b444f38ba213cc2df85e29feb1cc43a9487d8b0206ca1cdc7bf109221f20dac1bf075a0e220d6c1b50a8606b21cac39501560a8a1ccc39b0b5a0e627f9c63d0d121ac27f8c6270ce93fbe3538fed8d52183a7f5c5cf03723f927f4c1c703dd3f9e2a88541011211827f2c3c11fc5288e511836906b22e1a511ca3b06aa288a7f1c18503c13f862d984e109093f7e05080a50b5d3f7630385f51fb7010c1184fd982a20c727ebc2150451) (ReplayFast.packedGroup 6 0x21e43f5446d8fea11b241bc7f510c920d63fa885890031fd44004821907a20823cac83d0f291e3641e878c8fd3218c3f4477790de1dda419c86f10bd1fce43787f28e5321c439446ef90d21bba2f8c84f0be1164e41d8592906320e42c9482f906a164a406c8370b2514e641985388f4320c429c4785905e14e2236c80d08d9052e3d0814a800b1e14002477f8efe001211cc217047145260c281e18b9e07828a3c5670bbb17242ee514580320c7a752c5710b863a92891c18903dd3f962e78fe4a1e31714878503f8baa40fa859c5d1216542662c091229a5f175c6974d4b84464262329c5d51a950a5e3298296a05318d481446a584461a927fbc5d51fed10661fa8418883f0fd420f46d18a1e1b421cac2210729055e2888156845f0874117422b843a08aa125c21f049517a62e885e88bcf17442f345e58ba217922f1c5d10bc514ae285852a8a4b142c29245298a1614a220dc3f5083510761fa841c898f174c26345eb8ba217aa218c3f708610a8e11082a28993174c26444c58ba61312265c5d3099513362e984cc8ecb17543b247698baa1da268cc0c11a310c7e111831e8643088c190431d84460c7218cc22306310c6e111831a9fb3088c7ec41f38bae07ca0f6c5d703d907be2eb81ee83e3175c0f8476b8baa1daa823c221208d02b611080ac89e715dc27951438cb21c6a0fac5d703e944b62b9912ca283077c2c784baa27f109c2778462a27b00d4045513b8bfe19da878c50b0dc643c281fc6fd207d44e62e984270aad44de6718d9904c2372a89ac7ed0f7144ce0d781b302ce01da83fc5d720fd44c622685568ffb1bcc39047a98f521ff23b3c62b0cf110fe2ea87370ecd0386412843e81b7036c0708022a25f06247f44d438ba207ec6a1512d8dbe1c72895c5cf02f60782894c5b902be425a893ca1b02be2da2225c5570896024a88bd11716e94496397872d0c1d201e43688068f6b1fdc3da51238dee1c82890c727079206d26bbc0bb1aed428e2eb842709de428a88fc3b90e9d310e2eb8c428a33141c28c45238176075a209c5231d4a104c355511d80ce045a88dcb0906ce2d3a88cc68b2191445e3b78b72a22b196c5a95113884a110a86fc5bb21bd33be2b98ceea0ab16e482a51118b021c72887c7210c92155a886c16520a9442e379871ca21305940ea4783800a20f43c145278a16171429351079346441605d8b5c967b266c05d8b3c9fc7173c1e68fe299cf175467351038f5a1e623cfc7f70f3d205e43c8816a2030be44cf50ff8b8243362e881fb219943f63b88b7499df142c677484589b616d42e4846921f21e5c3ce887910ce205c42284bb0a5a177287dc5070abe059436a85b90a353a962858ea4a1f302ec26a81129a57142c69550f78cb615a4033842509b2110a87ac5430aaa1c72879c5c70e9543c6209852299df1b7c67750ef838e43a41cf50ed8dee0d4a875c0e7042543a637b90e5032a0b741a950e78b8e1d42805c15f03a91e9e0cf85bb01761e9c80581d2a1cb175c0ca81c703e9438e0df83ad02ba0752870c5530aa20d3a86fc0bb03a5437623785ae869b05942dc86d520a90d2e1a585550699436e0c68575035d43662cc859b073941de2eb9076a1af174486650d5810a404a03bc07d00ee008a869c5d50e56310a868c57f035d1fb643a87eca19f141c1fe8516a19b15ec2f350cb8d724322416c879105a14e2864c6f90dfa183a293c5750a4d2076433881ca18f17446a541b5862206d283cd01920f1431619c819ea0f30e741cf831520f1430e3258678a1833f7c01150bf8dee1c72855c3b7215542f618483e6a17714d40cf50b980ca067a7f4c5d71fd142de0e18022a16b158c27185dca0c7142c83147c18fee1f02859c5bf09ee1792858c0850cf142be43687a6a15b1bd4378860ea1571cc43a750a98a721e8c43c882ca10717540f785ad0ecd1ede84187b6a14f1cd4399860ea14b00f40b58019019d428e07484c6a143142c2e18526a13f142c2934ea5881a148a1edc3db1d4942762858522908f2124423509b8d161f3a84cc1510631425e0df83a903a942563d687a4812b06e40bd8d4703c1024e04980070129424e2e0874ea12319143128678a11f1964390508d80ca1102845c15f20ab141c82a50898de6421e2ea872b0ecd42162c081aea10721e441f50818bae06540f7503b8b0240ea83fc1c501b607b243bc87910ed41f607d81d2a0f70cc40cf5079853e183a83bc1951fd141962e89064a0eb173c1de81c103c141ce18483eca0e31114412c82510ea2012827c581209d209e4368826a0df209443a87a4a0db1cdc835c6f320d317543b35067904a21d43dc50658af2352a82ac51b104e21b43d781d4a09f07e40c481aea07f19143b2503b831a06ba80bc6d70dba183a3dfc8490f7d3fae80381d48f5b21d43d64d4b8b82179a6a4c1b91fd6351e0ea8d458f6e21e43d54d4383123fa26a0c5730e3934ce21284409a5f07140f74229806608a2695c5c3081a1492692c4771ff51f2e03787cb10de1e2267cc6550ca6155a673c73718871bfc3b3405b843e195402d4c418c06181c0aa831e96a300f40674b078c4a19da3ebc6270ced1f3e31286aa8463088411840038006415469947c58ebe1aba3e1c11d018d0bee3e7875f10d62184357400380064192118c0a3054500be17d82310f89)) (q (ReplayFast.packedGroup 6 0xedc90f90aa967715e485f4acd82f606e42b0815f0b7241bc28d8823105640c43da907d03bd2b1e369915c933708044cd8ac7159a42241b28aca933715840af85c10b7208240bd8b5b0e0a266c1b28b3d16760194387906e967b05ec0dc85770bc62cf427681d322da2cfa5adc17b0ac2057c2e085b92476441c5a28b5b16aa0194837819f0da61e8c8559031238a2d325adc1b90aee13cc2f18b5b09da02ec8b58b62a2db03548b6510782f606e42b0815f0b8216e4104857922ea422491e910716ba074c42483fd0f562d5c81884ed241e077a833c1e120ce146a91dc209134242244d14b3d967a16fc27985e31676133c274806524762cfa91ec5bf09e6178c5ab84cf09d201945b2923b884a46b2914c0bb016641862038005900200125a3c03f018d266e4cd836513412676312874c888b16e442087ad0cce11144ce86d3142b059428d499d832a1bdc1a985b90e361c7491d857d142a48f40df83a52211111642190af100e210433387ad032a1bdc1a985b902be146c369871b0e3a19642be923b247a0e940ea81bf133a48a45a39061088948f6325874d07ce189413f8678a4770edc87282d707cd48e61db874d07ce0d4c312830b218541860318065161241845a3507b8fda42bc0cf907b064e0e22438c84110e2210a91bc667215e20fc0cf8519087248aa91ac76d16e548ce029913ca4630fe42d7522f906a0012916c067022948ae2d885dca4532d1c2718b488e6b1b4c8554733a0d21dac88587210e6a1ccc32286270c1d489e1b68b08a44b00fc8265223860a488611e828c8ce30174145466d8cda19c4307423f847e0a2a90fc7510c5a421c88c8768a43b18b4372521ba062285a90cc30507cd485e1cd8a16a38303548e084bca42b19cc39052138b1e1222908c0d50221483e06a8b64a36303540ef4a17838246c235ec6bd142e159c5b346bd8ac2156c50c46b78d7a1adc307520da13e42743a58169241718bc20e520987fa0594424520782ca0382902c1b91fc545be0dc81e0886310c42ab516b81aa45ba28bc51722d6122a901c5b7200a45ac28b52018f5640c440b91c9a392077a8ffc633083147f60258004a3f7027c06351f9831a06ca8fbc427098947d67f791f3a24a1d2a8f8c1b903a947be2aa81aea3db03540f15143884a450a8f5c1f501db03b40788022a3d31edc2ee51e7810606b28f2c72b23c71bcc3b251e1810606ca8efc69f0e95477618a86d088db11b400251db8cde183a8ecc63720a5475e27085dca3ab153439285aea3a715540d951d1831206ca8e6d1cd0a35473e28c91cd8cce472e42085dca39314d425d51c789a6450a8e2c3c7038245228e1c6f1063547062c781dea37f109c28051bd8d7e1ae480b51bb8d161aaa8dcc7ad03a546de2df901ea36b1cc43a851b38aa213328ccc0bb2331469621191a4a0e30ff42db90710a3146c61e5912aa35f010420e51ad82f603540cf90af103546ae2aa81eea177109406a90bb103541be837851aa177201c2214445888a110c28a90baa35315dc2f351a78ad61b4c29583fb0e2211128d2c05d08c1468e40a87b090bf05ec06a885ea34320743de519fa24a16ba8cec7510e9e16bc316868f0d55466e8458460a33316ec3d6881103a6163c2425197807a031a8cacfdf01950206040841508b9464e34086130cc21a8c8c8c82f10a5463e0e381f4a31b00dc046518b803205aa40dc7bb1036217a8c4c57319de1b7c0ac909d033e0fec8c3c5350881461621384c6a30744943a7518188e612a28bfc425097545f601d841aa2f7219c04651798c5a1c7a8bbc09f019d45d62bc85e2a2e705ec0dc81dea2e31d042d7516f83a645b66a281dea27f021c2be8673227d45ae40a882881c316dc1fe80e10a3145a62b790c6a2cf063c01151658c661072438c667100e42bc28d819f0da614d443851638b8217a2017c02f1fad458621284690975457e2c784ba82af063c0ab4825904a110234dc69b1fad457634f874c8f071cac3b445f18f0617c28adc5c122b315dc2f151578c5210728aac1b70b5d41be837819ea2a708f41764243847a0d4a0cbc243032d45462de856f0bc5453e387851aa29b1a5c151514b808e18dc826514388d212e28a0c27b06a144ce2da9146a21b1b7c880c5730e36427484f866f204942d6339871aa11715443905025808a1072808c5c52139402607390e490f311bc26348758dbe1c6a439c23d069521c68a1844290df15f433984610aa21c7a436c5bf0bc521ae339845e90d318a420c4867806e00ec292486580aa155a431c4172139217e2e5914090b715d489944138a16104a42cc5b9221902562e78094909f16e484548498a0e404241ec5c920111f1631e87c490770bcc88048398b9242d2114c62304511fde130902483c7173c0f14233842e08ca11bc217046d0a6e10c829a853b086414e440787e2101a204c3f1081110161f8840488170fc420544bb8b9612ea28dc5070a35145e283851683cf173c0f341df8b9e077a0f2c5cf03c91d8e2e68762897f172c25f44b98b9612e225ec5cb09791fc63fb87f08f6721243d9477f90d61dfa3c5c86b0f151ca643987288ef721cc3bd47fb90e61fea417c87310b5205643388148fbf219c3ef479d90ce1e723d0c86d0f41052e436814a8fcf21b43f3480d90ea2032408c87510211fd643c882e8fd7) (ReplayFast.packedGroup 6 0x3f408591e903bd4b3605c89b8a5970aac15492a525823702964c0cd0b8e3f7c0638035007a06c2963d2c7054a0aac1548d8b25823752963cf731b461d141618f70a5870d6c8e552c18d1618c494b904ca527150439585c5205e4a4a95fcfdf232d40be2e286e3205e4272954cf93070a3e028e5c015239642248698ba3173a081c9605293a552007494951cba1a62d0c95f8565076e0e94395876921a64b0c54785b501722dec0df86c303ae2e4c3d684db23954b1680381d6a587434c4d6801521a6080c960c37114414afe84490d317454ae63d691ca802b4ac495c801521a60dbc5864f2b9de63cac1558f04a57b365479582c31e094aee0568697072a16ba954c5c50e56432437192a90e954ae61ad8014a56f0ac47084015a1120edc8698d6f00294ad60eb92b3a206044a957ca9906222a4292fc3251ce53ea6141822a9adf2e8c1888bd4968b497c56b47d797a20c445cf40158e561da400a82d507d9005684390d3076e4a042aa872b0ed242243eb83ed002a2d1416d81f2802b434c1db9281002a4ac46b74f3b9e763ea415882af1b813ea678782b71b0d35be75b8e9305620adc737823b1add3cee7af8ee70592367a724ce491e763df41528f0e9e770aac1588ef49e1b00640b94e499ebe3d2415e8ee68faf1cac3b487d705b20fb23ebce4925620054843854121a60edc94086fd0aaa42240d981af25663c34389870f1f521f5c7d74f0d806e08ac9578f0d05622c2413582511e753c363898f0ca55f00dc115867b0cee021487881730032031c95782b70562361a957cb0906c62d0a724d2b1255e434c1db9281211205bc84386fd0df24ad495b86270c6a392295bcfab0c564aaa95ac6e50cee3eaa959c7130e1e3d743eb8f60a55f4ac400a872b0b8a1d2c371822d2112434c84383b725021bf43b486b90cee4a5c950816b1c931c4c78683351c914a4e2a092972542432400b92929b7f3f7c93b80c6802b434c1db801525023a4a00ac7490e8a1cac3b4868b210e150486390d3076e4a0437e855521120fb4958929b160e3eac18482db0d8607cc5a28dbf252e1aac95092ab255e05ac0b980150366104c0474dbf8aa2150431786a9019a140422d90271b7e0abc78552b1860a0fb2957c68b0dfa1be42a086a91fda4a841fa92ada13a05ca955d2ab1e260ce470c52ab866e0cd47274fab8e261c3c7d552a98a8249ec84e862f25414a969528d87054a36b2953c55f06992d165a68b45241e2b2a952c2af05523bd2951c4a5018e46ac0e652a1803e0084864529f9b3e3d2494ec2bb1dcd4a6e318822ca53300f40b95297801a003c86445878b7602fc0ec41db969202e44db41d183a2161c0ed47038c8e1c0a94ac96f09c2290a949c16b00460fd42925291897a4a3e2c285dca51b37443868dcaa517027c064528981460322943c0430a554a1602180470a4941f683e88408b131ef440e87bb0b9e035421287a10b1212ea941c6c31fed46e63dc80bb0b7646e293dd09d24f6427a940c31b0d9e1b34834527f838e083293ed09f213a054493dc04502d549e62cc859b073d34ae2b88d2aa4ef00f4020852481b7063c06d5275a24a1d4206dc0db08cb063c0f981f103261192071d0c90ed5037606e80e3004549ce01f906ea4e3429c937d0692197432c3b4526d83fa0faa935c1c703e149a62a1855308c1499e421913281cb10bc07284c6a4cb0af477549f98eda27e2931d1350711063e0e1818f03dd49862e390aaa4bf0c4456f41578386055a7f6c68b1fd92b1e2ad85b909c202ec2ee883d1082163c408866709122b1c28d5229816e48a292ec2bb059238f234dc78d10ad0c0e181861f0d361f9292dc76d178d49662618500a4af1db45cd52558eda296a929c5a90ed149462e0921ca49f072418e521da10e1cac37c874f243a1d42558d24f156205844fb524f82ba059452751678326459a926c0e703e149162df9244a49702ec6a8524989e217a28d5c0e703e5420e8d585e70a82150c84151ab8b3616648d590688bd715dc27c85eaa48f06e4895524589ee17a2921c6030d55145e2db83fd0a2d490621291aca47f48d46dc82af1ea948f62a185e6a46f48dc91f923d1e960b146ce523f854a0aec15c8da0a47b0ab41578daea46f48dc77b8d8505663b9291bd2371b060afc774523b854a0af415c8f6aa4730ab41588f8aa46f0aa41538d88a46b0a9415d8daaa44f010c90fc6352099483e1e38eb0940f1db450351ad80ca46b28b6c5b70a35112622b84490aad45ae32486470aad45762d8851aa20f2674892507d902212224cec627133941be318904c96b70ff428c4445888a2da259fc3b707cd11162228a1a93371eb40eb4445969e1114542856102be080410485b9133e2b240dc817b159a1b4c2e090ab1696266c50b87b90f761eb485781d3033e02ec0328b5909e62d4a4cdcb7521a6266a222c445143521c60ea87b30fdd05d63db922a82df05d4005816e8d7b138405d883c888b2d6c54286bd169e2db491a8b6d06b22d0c0af85b9167e07f4222899f0bba21c426d84e116a62d845ac8b6381ea3ffa59fcb6d06b22d0c0af85b9041a2b245b186d3167e0c2c9134b6382f61bdc38d871d0a8615f45a992391696285c3dc87bb206248da5adcb7521a62d0c844836516e521c6032883909c621c259fc1b9109e0e941f34b3d8e56))) (q (q (ReplayFast.packedGroup 6 0xd1639585d511fa1bf41fc90870a8e16bc2fc8769068a2b2c1cb89a0868b005447e86fd001e17e41a29219045d0d1600a88fd0dfa003c00e834507d2031c09783e6868b005447e86fd210e00841a286f921a6445418e8dbaa22b23f447a86fc9fdb17142e3905291fb3fb44798221002a088c1cc8607043a007c006801b0bf60d1484385470aaa1cac2ea8dbb222a1d4435588fd025e4a8a88ac00d0036171c0674fed844208741118345002a3e9c6dd88f29f4f003400d80c68dfb005437e83e69e7318bc319874c9b6b3c141628db8969b2d3478d8dcb05763e225a6cb4d1b6a0ae46c74b4d858a0afc77f47d7932a29e45978b29163e13840b288ec8dfb1cac00a90cb15621bf43eb4ab18b8e1aa43a846fda1961bf439590870a8240bc00a8f3307d1266e584911516e51f5e3eb90cb0dfa266c00a872b210e1504817899d068a15443b4908924a22d34319863515612d3639590870a8240bc844801524a226741a285510ed21d34318862f15631b0c18285011612116c8138f391f4e0954785499b969a005484386f921a62ac493c831a8dfb432c84386fd0df21cac3b4899b1fda44648e5c309019944663958015133618b43a78631169a49e41a290d3250236ee88c8dbb1eae0b146cf4dbb855a0abc6dd51199dce3c1c1598d86a1b3436478c82af1b91436615982ad1b19369e7b38da7058a3bb24cdc345002a1cac3b490d30ea21d3431a899b05aa49e49408f3a93370c244cd50cba10e1cac865490ba1b2242c6d082b11b11242e15b890aa1b3373478e82af1ed53dbe7b782b3058a3bba7b7cda9055a3642799c3d1040611123ebc72b0ed20b643eb4f2f84aa096c77b4d9b870a3b92565c2210d2e2b2c1514d97834a022a6b7c631252e08ba698cd311ade3c8c1608f149adf0ae415e8fb89a633be47c882c71f052e3e318822e968b184c3504acb803a4322476c55b23990d1600a830f11da43642e385c10b8a434c1a283e706162b2a1a2c345002a2d1484490870dfa26a45c7830f11da436486987131add2e3e5c7838506fa3da25c7cfb707023dba1a2c015061e23b486c834516952dbe0fc81ee968b00545a683e695972d141888b8d151e26b45ce8acb172d05d62ad8174969b1cac16a8768924f0eb442c48ef8176045a476c72b0ed223b416a87d691db0c3c00a8399210e1cac3b487510d161504844921d205e4a842a385d511da2ac4949801d07f216bc0e681f907d123b6187801507320d1486988ed062223ba3ebc01507cd0d161878015210e151c2a0872b0ed242242ea89a1068a48743a8902f0d164b0494b92a1169a1f5c18488fd87d648dc0fe8fdf039a417a3ebc30f13420d145a690870e561da400a87512582266c3eb88fd124e2d561928ee8969b1cac3b480150ea21a2c11082a3003a2ac247ec37d070223f415c82c51b620b546d148fd9b163bac15f82d51df11f5e3eb830f13420d1486988fd15620d6c47d4a9589d2178a47ec30f13421f5c869835b11f926d610390c6924b249405f80b913690d1654a83450b8e17042e2830f134200545a2ca97179e2f244dc8bbd159705945634a95802a42f24d4c99d0ced25de0af8ac6924b25e405e8a94868b00541f385c70b8200543958769210e434c16a830913360eac36182db05b2140449289271ec60d147984927870a371415b82af1f724b0478a4925924e0e146e28df3124a3ed2493cda11bde3d9c492c90d01fe25da486c0bf017226a2485c2c91dd11f5e18789a1002a422486987d71216243455892af0b8a17042e38b99173e2e3c0b28ac7217a26ba3ebc30f1342005484490d3062224944938a99156217142e085c717961f5c5df8165158e42f44dd4ab1802a421c2a0872b0ed2422490e8751205e44624d0c0150e561da41cc82d507cd266e00a90870a8e150439590890baa03342e38dbf24391ae64cd87b8802b42241db91cb258626845588341067e1ae400a90870a8e15542a0872b0ed2175496983290622080c8a492c91b360b7c9634ab186222d324d0d2c3239642244d08ab106b22872558c9a10d724b0c8e5801507c6434c1db9281210e1bf437c85470aaa1cac3b490890baa2ac41a192d903fa4b445a292cb019a171c7ef8acb001a031a5a2c6fd0df21554797821f05c607d40e28acb1b3e0aec1618ee725823d7a565c0cd018e003c01f8fed1c912ac62a3872b0baa2b2c55892cf1eb12b2e15282ab1e124b047d149a18d724b0c8e5801507c6434c1db9281210e151c2aa85410e561da484485d503f2080c10392c913424b2c558834325aa367c16f8d96956336f47ac82c325761d247d149a1969a2a1c56589a116de0d5c0df8185078e16d45848dbd020e47a4698856301122d5235cd2c3239600541f190d3076e4a0484486b9169a0d641888a1d1ef607e41e38aca8d734b0c8e5801507c60edc843908921a62d140fc92d325023dec1a18f33043e1cac3b490890d724a4c0b78ab11c6d2d1696191cb002a0f8c86983b72502421c2a385550a821cac84485d5168a3dec96b92d986b228c41e38a0aa5af080c9648dad25ab45241e38a6b017226328a4ca99017226ea5a2d2c3239600541db83a52112434c957833f168a06e48a487b90f5a4b5410387d70b6a0c9c8f852d5a39642241db92c325a70c441ac8a30a5a31a5c1ca82e103e94b3e34b8230a3d3) (ReplayFast.packedGroup 6 0x19d29d2c0d305c91f2e10b804d0f954e8e2778ffca7431bec368539f99f2092a9cec5f90c0219da9cdc5f90c0219d29ccd16b0ce94e5e0c68352a72b0d4c1a586fb063d4e4e73083351e494e46228844f0526476602391d88837106c20c904b007618a4149538f87fa28aa418c7a110614e3679c8418a71740fc4d45389808608ba9c3c4590cf54e16021906ea7071894149538182a20c7a9bfc5fb0c0e1aaa9bed1c5161d490e2fb9242a6f702b42d7448b8d220a8a243c4870b0a122a9bcd37907960f1c5d0537997a60f345bc5157889e455a9bbc637093d313e2a08543069d269662783cb079a26929bac0510115335e31a8cd6a6e738440ce8d0aa0a70d2c1a98191063d18ce319804120a54dc61928e4aa6df1bfc3b5536d8a7a16ba9b5c23d05c94da6316862f0a554d9e31a822ea6cb1cac3a8536381520bb29b0c3150dc94d7e4828909004546fe23091bf08bd11ee23d87f481bf109c06f535d80a6023a9adc4c9099a109c28251a180ca469a810c99500ca2c627cfc30907c9104e2b884129ee320ec17b8b08870311a406a81df234212ea1bfc701085a40821bec37d1ee23e8c1c08fb886fb0dfc7b5837d1ebd0dfe1c2837f1f3d4d6615185f520994d5e1fb850d0aad4d562ea850b0b8a1cac7ef4fd5960e189497d4f9785a20d4a795cf2b1f2e0af41528f789f2f3e641588f549eef3e5c7ea82ab1eed3dd66dc85151aad3d3e7a782c305523dd27a7cf95056e3d3a9a9c53b0a9206ba8f7c54123dd4d466b18d53057a355a1a8c223043e0d42465c5470a1e0c7c1a848c99f0a3e1c23e8f8a9177141c2db880c80eb2324465802280e722ec45c8022800301cc0008074a47b07c40f9859b247946162779184a69f1cac834926f0a8240ba9a6c6ff0df20c7297cc19503e5179627885e50a7e150c26385ab03d92d6e2db8b5a8a4716ec29150718aba41c2070c55d01c148e609c92f89b2f00dc6cb48ed8b6223b265fc339197d47c61529238810315c404045098b6a47c20a5c50902954cfe2ea933ea62b18cc98a523384fa48ca9a5c645160d2a562df8a9496df06245b7434581460d127d4c0391f514d260fe91aa845315e48854215842a08a28e7c55b0b62473a9a2c18926894c5e2b79316936b15ec4da50838402420a9a3c5c122e943c62b890f0a68b07e47f444b989ae109425c5343838e175c39885c70b5d01de0fb8189036641fc03b534188d224fa99fc50d07ee1604379855687b70f4c1ed533d899a13ea99dc76d12bd4ce62b785bd21394cde1fc83f709e203ac26353358de63f5a999d2ab064a389a998c283045d4cbe2d68750a1b30fd41fb857f08c1369e86c8da6a437486c411532d844a242c1638f6e83b31ed40ec532b8aba2162833c5b920cd4ca639885aea3db0f2c8f6507d8b66134c234907d24554c9e1fa83f7264b02142bf845ca64716c4962922aa60b0a1498253218b0214341fb86f7031a155a98fc18921094c761d681bf03a9401e899900721c54c6e0b0815d119505d60ba81e0a0cf05940dc90669a930ec46a4531987ea47326a4c1650b72352223bc3b707d1037e06f8477098d4c5e2de8524a62b148420f51db8cd6476a427c561109d4c4e32286930c1d4c462bc86f30e654c3e2bd8652a5eb069497a4421808218bc210530d847a0d42669c0d5158932be420922a989f26f41e389b097670abc6274bad97662eb43b68bb08fef1fdc65382b119a51fde15682c7195d1e460278790842f085c3fb5233825648ca985c05301154c2611082a30c0a008a983c03f171d4c163158cd7807e08ba628cc8b0a9615342a7853d19ae3142981c62b050e4c0601c822ea5d70a0497552ff906621423e4c78d0f914bf633c92fb8bfa1aaa66bc2c919ad4be6144830ca5ef12d44ea52f58ba2175c094820ca5e7014c978c651049530fe9788c7f04d230fa978c26f04c630ea977c459011d4bb6325824aa5d7192c029824aa5d32ae4559876d156d4b9e3b68c229fe712d47f952e5806e023a971c04b00dd4a8605485d30bae0b74145812125414b862b18bdea5bf29dc3b88a7ca5bb0134964429b813a0a6a96dc04d04714b5e2e985d7013e4b5a96cc4590a054b5e08c92a0a5ab013c96452d387920f2c55d52d1809e08da965c6450ba6175434586c4a593190c11b52c7837216d40e952c389b62c8a960c83f2457156c91552af8cc24a8e41a87d4a543014407b4fd78b021c8265fc331066a3c82647cc8f197e09ac63f4c8f84c609c464740918afa160404847c780563f5a351c7c70d451e4617f8791046d17b62f685ef0d454a5e037929390021e3a859c57b040a42ca49fc42509ae12ea49ec93f127a008a926c1fd24994a2e07a90e4a5030c2410183e4a4a31554834521d8d960c720f5c1eb07d947a601a811925152fde8f48bf709ae302a785c335064e3bd2723d21d1c8e0cd4785521d864a0c9c7105211866a0c9c78751e989a613745fd51cd8ae6171436f909ca33f105c25351798b8e467a88cc4550c5200ec20f511589aa4842565c51b201a437a28bc55d0a2d26863129178814f053c05380228f6f14b429a85dd0f6e078247ecdaf1dee0b247c546fd807618a422a841c872f1a4431886aa868b00fc0674015a1121cac84386f9002a23f437e85f9068a1d443a685c50dc90d161a285c711fa1bf430285f90d55)) (q (ReplayFast.packedGroup 6 0x97476e54a39e82094478c538b8e564e2aa50c329066e3c1aa4fc28520893f3e3878fce9d7314bc75c87aaa21316e4884512f83ee44baa4ec5812429526e0148615087614542049499a816198aa4bc38f063d525610081f0a9271bdc1a75491a8c207caa47c20120c952362749414a37b1bcc8de876a8c8f1d3c38d871d0c8e449203dc18b00f6404aa45c6a70ea152260ae8d5aa90f219c8b250eb8c4a1c6a1edc1ef21d607d21eac3d507b54da69b4852b213e128c2b891ae85371a0c14d548588fa10e42035483896a51fa272c4b509c9520609980cca8ff2fa46108771184951bea36946e80b3016c12580590aad51f60088009011d51ee751824f1d0d3dbe00880090115242e4858f6f05960ad46c147dd82561e5601a8452842b00b410a806e81b303643ca87dca8f316b40fa5477878a02528acc1ff0bd513e627c9158a8eb081486b5473840e435aa03c817206206e4a0351a38b76418c99c815907f6468c0e845e589e217928c0c0850afe170c2068d2b09ea012422e816720b2030c8c051bfa8e246fc282442988521182a38c57d0af2141223ac475099951be5f98c310ee230daa36d46d17ea1db45f8546d8ede1dcc61941d983b220aaa35c14f03995196a328b348f93087410f828a842b1f2410a52b98aca16d495c8508a8d32cd4a33cb2f28cb1db459b544f83fe408aa26d44d289d518e30b843b00024a4c20354618b02517e0d981af00a200dc05353d5843a4f54117545d83f20fb2a2dc5110a1605ca8b8c74922e1516616b83eca8af1b2c18d54558c2618fc21e8660a8a7185c10b9451880e50a63fd87cca6c743ec0b2882b0f6a074247ec8fd2851110e9b182a2833715ac29a819b0885486e2b085b90e1e486c9ff46998d320a8a7d0d4511e260cbc7d0545186460c94790544f9cda09c473c4a1d86da0dbc50e48fda89e23f415c82bb1b9923f6a278db7058a23f2a27c2c705920af46d75429a89e50a46c282cb11f950a61609428a89f3c046c882bf1e395136131826b1d5510c667c8430a8970f441b58a22a893057404a5447902e40c48e454458b8a1cac3a55443829e05aaa04c4e32811510629884b71019179607485e503fe165c2cd84c70aa607b2a1fc00b00120e3c1518603063d50f60138613090650ee21d8406a83303e4a0c8bf0a87305941da8d5aa86f171436f90aa924f06fc493529182be0252947c1c1077a078a1a8c18d0dee0d428e0c81720624702916c2f9245914b63de9291103a14b425f48638dc215cc43145e583fe17928aec55b22b92d6e2ae8b5aa31317148c44acb8b722b2a6dfc50b1b7d48362e2920c8b1313642c452078aba481a904c55d241146ce8d9876aa3db08f482947b78796070406a84db23da1edc947543588e21a72a19c6df1d4950c62b986df217d422e29f908aa85f2714a16c77113c11d4e36086bb202e1d4a960c4db103f50b496044bd81aa207c25e5423a8460e72a16c4db283950ae0b088eca2f7000c217917aa8530b0c6c454278dea1c82a12c62b093d3dc690f8f7120991cee39c873b23b6406437a871e932f265c0328b1aa8471444287831ca8430174437541f9ffe0b6c8fb53f5a7ea2f82850c5732141507640b903101aa457e0f281e30a6a457aa06d40d20f1037e27780dea4631434918541b85ee044a9b0d36107395066a0c8be0a61b0634986541989c62712a0bc0eb09d6505623784c8a79f11bc9e784cca8270bdc5a1541189b62e4aa07c05d036143762e990dca81b091c176540b8ff6214a8e0c0d5238214d425f51f788de139c8fb540980ca0452947c7bd2062207441f928f0975475e2d991d6a80f11a48e4c0d523914a463de9031103a20fc948440f881e129a860c54903164302216c42d0aad50161da858687370e6c0f354038b8a427c3a7940182b20e9428451d38a82474a9ffc15f0a354ff605881d0828b02c40a253fb801a007c0b553f9875e4f5a9fbd09f0a5615c482553f589ae2fa29f9c00b27e317dc18f53ef85623a529f6c04302e54c560229314a7d70b24756441f8c6e107a41bc23d27291f5641b87d4a2cb14948b2909ea7d3010c11547539fde1d4a9c7c3fd148528a69c78a28a3bf1b4c8ef43c1830a0f040f240498afe05a40244145827a051406984cf0975421e3298541210d477636d91dca7cf096496e43d587a60f547514eb9a06241d21edc3db1d714f963da8586a7c710942688440a7c3015c125462f8c5e18b484e481f903e1f040ef487989d621e29efc69107294f7681e84aca26b44d41c553db80a2008a9ecc0bb07fa21222c2c58503ad4f5e2dd80bf03ad4f562fc80229ee3105c295483b90763dc44ca53d3838247b29e8c0b903ad105693b80c8809310544339277250a01228a1c4d12285468e23491a309094f3e2a285aea79b105c99c520181aa11a490081d6a797157c36a81b9279305941d89054a78f0f045bd53c587fa2ee29e1c4ed17c14f062e984270a1e1bec2ab42cf8fbe0b3a9dfc86703614ef62bb93a6a777135480253b99f7a120c6e451a587f646929dbc4d509751d962a38764a0c715bc83153b58aee109c276845ca0b30fdc82c53b38e620e7c14f86aaa11b137c84653b18db61b429d7c4ed17d14eb611e828aa753173c9d453ab8dfe1d929d4c46901aa13541c081df0a6220343dc53a789da178a33ac0870c4a) (ReplayFast.packedGroup 6 0x3745478563144216d42b385dd108642bc40386d30e662e148d08b7b0b8a4c3c5c68ea5171201948d391891745469e8d38159033e1c440cd530f951e158c51085b50ace177442087ad037e437c0ac801519de4c3a8d0c733170a2e748c78555234153560bb8543151e158c510909d213e0fec0ac819f23320194a30cb8d1d4a2e229e4c5c50b5d468621f9085974a1db4a1b8ba28e672e744d680dd151e158c51085b50ace1774421880710821eb41e882130e6649ac5bd47338da62a3c2b18a21037e0ea484b852302b22e3475290a10b862e248d08ba28ac702143998ba50ac61dc43b793c91739158e0428733174a42140fd8562a10b02145479085135a0ec41e88733174a24144848ad504220f140dc857b0b821dbc2f18ba3099e47cc5cb85b902ca44243d587af2062507441381e1172614bc54a84ed0a322e341fe8b88a3e715ec2e085e30dbe4734677816922221c6c37a91570c52125c8f95085810a1ccc5d290852302158a9e7d03122dd46061029064a10b02143999181174940062e393ce8ac71dc45ce40dda10a138c5c44085970a535403dc085170a1ccc5d2807b0f5a03742b1900116f6080c23b5001951e16d48008b43075e07540ac8cef02ca2e5a88ec2f52239513e4d68a8f280702e45a140dd81ba26b209fc18903f207ca06ec07b0f5a2d0c54785b5200202e41da81d680f72a3c2da8733174a1ee4420807b15aa1db45d180dd135a20e45c49085027e1772842c4e128223ffc5c640dd8e662e9454785b510821db45d1858100f62b543dc8203027e1774267908501ba43540d98b890106137426b8b8d172611bc26484c70aa2193c7eb93cb8e3a1b7433c508587960fa41db8b7a827f2a3c297855b22de2e5c1e5943716f501ee4208733174a2414484818903f207b40e181c500f626b42b1858100ed01ee54785b5120a242441c813f17122e8c2bf9085036601ec01b8022a0032a3c0dc81bf15aa4d145bd4085951e2e1404289ad01a616d43998ba5120a24249e58b7b037e513c56a876d07962e8c0f185810f7240c43d6883f10722e248008b9724561384a088b8d283e0f9c54783a52211400687886df1a824004a01544f8e662e944828909031207e45b794610ac5500601c81aca7972e1439883b707ce0b4c1cc9279073e1d3c0e4921ca61f158c5d252b582b2437a042c733174a02142b1c76d1745021604280d30ac6039c56a456384062a3c2da92b50bba48ac2b18b9717121b7c87a90d4a56b2a3c0dc8581040620fc42090310f5a077c0bb81af28024a02042c4cf010a2e2426b80eb17250376547817721ea1b4c36f9067172d02161018905121215fc04290d5035a154c0c3845d008a037209fc13f0e67513c3998b9d0ee642245d147338e6607ec98747338e662e7495a94db13594ad63998b9d0af64ad426794aca56b53645c28a8f27962dec1d48ad50e562a3c0dc890512121da49a786c3172e2e4c2dc80d525694f2e5478ad529b22e143998b9d0af624144848737087e49bc379902f17464f2c5cb52b5951e2d0ca0980b9256948060dc80bb09aa4802a6fd4070f5553762798b8ca9b7081498754d98e6653564da8b9c8e67005439954d18ab62162399d4d1170a241448487731746160439954d18de62e8c3b9944f802a2e129e4d06517454f1e3b88ba4a3031dbc5d1516781ce49aa811c57d0cf110ae2be8720831718a438c413f8eda2e9203cd4d109ea2414484807914424f2409f4079921224148c08b9729a213d40af856100f22e740c58ad5038a459c82c40798ac2057c2dc81b70b3624144849023289e15dc1048ad5170a4f1c0e58079085611741fd8519104620ac81887b522560f4c0ea53c78b722dec9e383a92521062e482918103162e5a8c0d4d11a564604a21418ba9a213d4a6a815f03162882a6ac55b0b6a13d4a6a8a2102f653643d790af104e067c9ff851900ba1b4c38783fb174615f438e855108b953662da81b703aa0ed45a154d78ee61dc45d1908917495356a6884f50317062c9e4c90523022e5c8598b9d0afe080c5478b850ab606dc3b9877117462e9488590c18da64f220c5c905121204fe2bf80850b5a16842cd81ad03164354860813ea9a316ac2cd84f50822535282cca8f0b6a071c5bd81c5038616ac2d381b70b36175c48290a3172653442ee84cf09a62e34a6987af104e4d245c287730ee22e8c5d2857d28661bcc5cb85570a3241641fd94d5818a12a2a69d4cd03a953460e38b7b151e21043d6909726922e12a67c7ad0a1253361d78b42a8bf15f4231418b814e062ca2f53898c6a4e22226c557089a06caa65c223043e0d2aa1dc6172875152e2a5853f0aa615148b58289089a19e2a64c2372546197aa63c5c3081a129aa62c4dd2455484e05d921310791c8e05686910e460a8aa61c5011d4a140aa60c3251f5d52fe1118221074552f6287831ea977014c97254b9831207b2a5bc6eb030a0f1c2b480d50382079e2c481e6907720ec5a78b1705ea27129e3c3bd278d52d6400878f00d921960c58864a96352c473654b3856e3b92a58ce91055e35b2a57c21f04420ba2860c187218152b62e085e2a477170486b43498cf219dc37b8348a3e352b491d91f11e9552b677b8f1d05563ba2a55c56102f651241999066a95315cc2e28646a94f03342e38fde9f9f1c4c7e754a584d2)))) (q (q (q (ReplayFast.packedGroup 6 0x42bc403856700ca067c0bb853502f205f40cd918f0882185c069805f016e02cc3bb87f908151e8e2b18369144112fe1f28b8d0ac628845478b9d2266210c857883f2062159c4d68ad502f606e48d881df1726034c7ff8b8900ca10be0ae819e87cb000c2b18a21151e2e742da85672266210433393ff172e1eb44d683e516f606fc987852307522e121f2c56314422a3c5ce85b50ace44cc42089ad017620443d680612426074434f83a5236a2a3c2b18a21173a44cc42085670b6a000c33393ff0b8a2e5a030c563144205745474003951e158c51089ad0da6018456a817b037212fc001806517120f945ce85b5226620fc42090310f5a077c07d81bd03a62e5c0ac85710b8a427a1f2c9ad0ac6288400180651712017425f806115aa1b4ca6e8a8f0372158c51080bb07a62e5c0af8561109206f41fd87ab276a501c5c943d3951e02ec2dd81b90ac628840bd933920c60fec0ac919921be1ee43d88d3303be20545c980d3090a119c7fd4003897e2a3c0308ad50372158c510817b0da626b461c8b9700062e342dd80bb07a64ce483183fb02b2466486f87b9100a1e943d88d3303be067c40a8b9301a615ac242908d1712119c7fc43d3935a2a3c0018b8d017616ec25f806115aa06e42b18a21173a0834899883f1082212c81887ad0f3e44ac0eb88ef074a0f4c17883e51709000e4d6806115aa12fc61c8b970ac628840bd86d3151e3a945c4856b0006067c0ac906321422e744039266800726b40308ad5097e30e45cb86d31d4a2a3c0dc8563144205ec3d190af2062210c8d881df22662e4c0698b9d203a13a4831842f231a000a61cca8f0372158c510817b0b72057c2b0819f0f461e9485790310f5a199c42191b1037a437c28c9133172602c45c683fb173a11bc563c5bf09d212a225fca8f00c22b540dc8563144205ec36989ad158e12fc5cb815f0ac2067c3d187a520621eb40ef80ff037912fe4d686d3099e12fc8a88b9c958f2a3c0dc8563144205ec032810902062e240ef87b90f5a06f45cb84bf1d4a2e745c692b520c506f62dc815f03a501864d68563144201840de805d00ca018c5868b89099e2b1c8ad8b9c958f2e242679411084e1ccc5d187730eda20f65c2801517491cce339945e837b01842678733135a06f45c2883d173a170410085e8907b03d4a08446b8afa442a0dec061099e158c510846b172e1584547815f0b721ccc06989ad120e240c0de8b7b212e1ebc3d88375215e209c3ce8ba3033e14649a3817902fa18845ce84e324520f8408741bd87a201845478563144211ac5cb815f0e6626b40de8b9d04261384a088b8d01de03cc23793430a22317461c803726bd06f62679347231101865478563144211ac5cb815f0e66034c4d68061173a06f4a6c8b8507622a3c5a19413017204542bbd10303a106f60308b9d135a158c5108065171215dc89689ad0da6158c5108063161a01945c48375216a2e8a030c563144211ac5cb8561151e057c39980d3135a241c481922b239e212c310879f158e500c02fc111107a0184032805f037606f48304ac7951e158c51089ad08d62e5c91588410f5a057c3aac0bb03a20e94563446b8e66034c3aa80f508d512fe27184e128c111ae2b18a21173a159c3698a8f135a241c4818b932822530c899883f1086212c40b8807215e1e7c8d1815926522e3475285c31712019449f842522265024088819f234e11ac25f82710c2a18f432f80b702f205f491753298ac62884547913310961e7c4208811107e205c05d846927764edc9a0811107f6108c5c4805d0ae211728d1c56314422a3ca089133108642bc4038841102220fc40b8b930ace1b4c8508b8d27764d041fd8b890ae214a2850c6d30ac6288475285c321422e245d18065234d1d562b7875529b644b639d8b848eab1b4c99c906302b20fec3998a8f135a513c0e88d3301ea2e4a39dc201218d1cce36989ad0e661cec3aa8ba30ac628848968b7b038e52541ba8b84a25b4ce483180450b7a15bc547880b170a0ea43b78ba5288a178c24b920b099e2e3427680bb23462e4a405c20122d11d564d6875516f64ce4831804507f616f42b7880b1a662e4c54a85e322ae1c6a405ca8f037e4ce483181590b7a241448490df171a4d1c9e684970e96449437a912c8eab418c0ac933907f616f45478563144226b44828909038e52545c2932929b6074405d8b8d1d4a52345c48b930ad6019426c842508822014405875529aa463aa6dc3b1151d4ca60e3933907f616f428585d7135a241448487b1102a34cc5c9948d171a4ca42679150a6532a3c05d85bb090a119c994508d8ac628842118427171215ac846548d8b7a142c9e6948d21ba407432790189a671ec440a87af100e158c5108a8f27762e347528b890ad6019426c8d32a77716ec05d93ba8e771ccc2e08733172e53645c286d3135a536c5d185790ac628842b08a8f02be175c48289090bc6133c1b9871d0e362c342a386f10cb219cc33791db171201948388b8d09d211c45c99113100a1eb48948b7b038e1cec2d754db8daa2e5aa6cc2010b82407c8c4c6d517451cce4d68b9d0e6603745cb918916f62a3c2b18a2102be473c1fd85b50ace177442190af0da6463c0bb819f00ba01940318b89161a21bc8d0c70f1745462654785631442057c2b381bf280620f2399cb9d135a) (ReplayFast.packedGroup 6 0x5f684085ad1885052e07392f8828b084c10880e58312463a06ec5b902be0ef41d4809481b7019426c811081af1bdc2c093cb213103162128469028a4012061c1850dda0f340f3409b82be146203cc5c50a1633bc36f91cd0e960114248920a80c3158c5108a8f02ba000c5478061173a17043d18b850412017c27c90c722d217a49228ba3171215645cb84cf09e22e342dc8b9316b60ff42348425104620a407088171012205432d84bb27c6401458680d300ba02c4185813c80c301e45c28061172e1dc45d287731746025e36f8573221501e60308b970ac628840018905121201e43d59031012e2dec00a8ba5142e1db456a8ba303fa33bc8e6804501b501e654785b50ac6288403c8061172e025e2e28909120a2cf484240618ac628842b38a8f0b6a01843d290af0f5a199c421915d0a3244cc369809715aa4b1ca6b847f170a533c5c6926116f5025e03087a50cce4574369800329ae2e140fe809716f642ac1db926d038e07c41699278812f2a3c2da80610f4a1eb41f240618ac6288454785b50006025c3d7806102ee05ec56a94d7170a07f47f48079a1c62dea030c5631442025c4218567033e017404d80c315aa01842b18a21151e44cc5c984d71712000c2698b8d00f24932061c56314422a3c4219133099e1ebc3dd800303724b1c0ef94d70162034c5c283090281026e2b18a21151e159c0cf8097108644cc3dd85070b92026c5c480c3298a10d43338b8d0f0a1b9c3848ba3018a2b540dc81e129ae1d7441e40c588de158c5108a8f2266133c2b3800301d2131c29f85450e3a4d0c369892716f5026e2b18a21012e000c04d8ad501d2428c2d580c5170a0dd41b98ba3227e2c32062c1fd03e1026e21385d30ac6288454788432266133c3d787bb0372077c28480d3074a131c7ff85970b4616a42d5919c812f158c5108567151e16d4001882722ba14641fd80971726026c0cf805d01862e2421384ef08ba15f48d040c3951e16d42b18a210ace14641fd8003120a24245ad8439171a44cc2e384eb08de210407284a90f5a02c406280c303a64b1c01181bf15aa14449a18b7a8137174c54785b50ac628842b3851907f6000c482890902f62b54074809b17122d6c5c685c709d611bc26484c701ca12a4253864f0a8a031406186a9224a42dc2d7409b8006158c510817b15aa03a40bb856720b207d204bc5631442000c04d8b85012e05dc0bd934915a9025e04b8b89104e457454785b50ac628842b3851907f61b4c0cf805d2342158c510886f06da2c3204dd3c7012e2e24413915d0da61c3c2358ba2812f2a3c2da85631442209c8ae86d316b6135c5c691330b8e21043d680970b1e07545a183b3075e2e148558b7a812f158c5108a8f09ae44cc42087ad107e205c21285b50ace209c28c83ff22ba188428385c9097224fc06e809701ae06ec0bc814b03aa1fd43d086c907061d8434287070c821ca43774097812e026c0de40d78a0e2a3c2da85c9000603e42b18a21120e240c3bf879302fa10342f886c701ad10362da85c90d0a035e3fa81b901ad05f62b385c90c82035c0bd87a081bb012c0be819e8103208c40b914280bf082480f4003935a017c267800322a22e7406e84e309c250445c48b8d08de109c20685710b861174254886723f5000e02f89ad172e02045ce84e1171a50442378a8f0ac628840018acd15aa057c2178b7b038e4d0c0b783d304263172217c563144215840018a8f0b72057c28d882b0f6a0f960df94d287a71cc49a183b7284502062b18a210ac2000c54785b902be146c41587b500be133c9a385c101022e8c2f18b850ede15048948ba5087e2dea0cdc5b927fd02062e0805f099e066a02fc5631442017c030c3691709017e02f8a8f0ac628844d6806116f606fc04085bf0f3e0f4c5c984f303362e2403283e50402178456a817b2362162485d86e70cb21c2c3908ba287cb2a3c0df80030ac628848b48b97299a213a1e9c5bf09d2066e00189ad0ac6288454791510bd22e5c1008acd15a90206547806116f606fc02f80030ac628844d68b8d017602dc5cb808103361eac3d890310f3a044440580d315aa0f9450b8b93174a1b0c92991b283372a3c2dd856321c62882040ca8f0ac628840ae805f135a158c510806517122a3c001806116f606fc5c680b7172e202c56a819b010102de0af856115950186030805f151e158c51080b715aa05ec3cf84bf07a61eec857842e897f26b42b18a2100ca12fa3cfc563144215ac25fc4f317110f4e02f8a8f135a158c5108003159a2e5c2de856f037205ec8d881df1726034c2748fff22f64072030ca8f135a158c51080b715aa06e40bd8b8d07a62e242b5806500c21e9a1e9c0b715aa26b45c68a8f0ac628840018acd172e017c2de856f07a60f949d38b9287cb02eca03879722290f4e05b8ad503360184040c563144226b40318b0d00ba2e345478003159a2e5c02f83d3017606e486f87ab280e2e4c2768d25276a109c04080c90a4235820cdc9ad151e2e3405d8563144206e40bd80d303be1ee43de87ad0f3a437c0ce8110816f017c059c2011fd2150c39d405f80062a3c2b18a21135a241c4818b9d0b6a159c89988410f5a199c9ff8b9707ca2e3425f815d200e2dec0e3805f17123a9469580b328060742059c3a50db61cc47ec839c80bf44cc425879f1086)) (q (ReplayFast.packedGroup 6 0x20043c7819d029210ec74d88358c564892408c029013239ac34f8491086a00fc90f8e9f0c360a6421d8fdb1d351ea604c8e6b0d3e00e49818e9b0c261ea42488435243e3a7c3e1824d04f23a0431f87110cbe214480192d11bc2202e08c91fa8f8700e411547a981323ea473547a585121154a3e47a3811a1e7e00880c68f2704ac3bfc03528fa031a385c479080d1c2639f87471fbe031a04cc69f013212fe19a84be88d7171c2534099857a0ac474882c91ad6026467f812b006a31d434f8709058e0334063801902e605ac2e185751fbe11ac24c873f213911ae15882c91ad6026467f8035057a3a44095869f018e03342e191fb1bc211cc30f84a7298e1484a3e870b049a0a2413e846b1d021a6e388851f8c7e061e02794c881330ac41648d6b057a3a4430f869f044a01740158187013209a419a8e05007a1dfc74c84390d360334063801908e60cdc0b984a70a3e3a7a3bfc03d02660334063849b003205cc0b58575036642740c6921d064a3a4a377c27f21851a863d486a08d3703e408e81331bc23a6402592972909061e15882c91ad6017434f83351c0a061c19b870a830f0104290931502e605bc0c390128d0b027c3e1414980e2000402580f923f6378204cc69b1ce9011e3ec92270c6a487c912824d004a011c01c877f09221a14a4f82770f263a747088ecd0dde3b449b98e8d043202641f8863f009a01c43c490030eee4b6c0a4833d046a3ada3c9c2b71c0a3a5c74d8e81087650f40ce804d0f0b20043c780708eff09346a884351af635d466f949f04ee18746bc8d69087618fc026819d00e21e3c41a86608ae315c46b88d6b056a35ea394ce6b1cf60ad4738470b9d3e0ac476a470998e60ac463b469b9d9a0ac474b44bfa56e3812235ce9b05623b42163c46b058e4fba235ce9d055a3b020e7c63f299106ee0dd84bf055e0b141648e9d0e8a0cdc74f41bb839e06ec2358fa90d0b342c15b8cfe88d7073c0dd86310c2e08b4142846b037618c430b81cf19fe0acc3a28d0288d73424389846a8c2f00e499844bf839e06ec1628cfb1cd631bc63882b71cf612fc73c862505121aac18687490d1a0edc62089251ce60e1473744bf8cb20adc30b8e7a839f073c16284bf056e0abc73d86851cf2185e3a286171cfd1a1602e87451cfe1c3c34285f121ea1a6c73b81090d93273c05f897e8d374194a3885050366113c8e6816e8d0b01743848e008cb70e4462044bf839e39ac1648e9d058a1d1425f46178e1a11aa25fce9f039e0cdc735446b8e3617c2162c46b1cd60b1474a446b85660abc73841cf88d615c49c281cf056611ac02e87091c1511ae0e7846b0cb647640dd85e1097e1d14a4f871a897f0adc38291d9004e017476684bf293e1f649b98ed10dde093413b86171d1a18fc02686418cc61a6c03844bf856e38448ec8ecd097e3b520e7c65b23b206ec0e785e1a44e127c30886310c81073e0e7865b23b23a5c235870500ba06ec70281ad033a17843a286c91d3d17868ec8e971d3a1a1430e949f0fb2093413b8706839f15c49c28e9500ba073a235c65b00ba06ec2f0870b0efe3a543948e9f244e073e70281ad039e067423547298376178438587291d361c442f8477fa3b23a5c3948e9b0c62017424f87451c0a06b474f8515033a1c44527470b8bc20acc38581bb0e521d142f887131d7d1c2e2f093850e151d8695186628e171c2c709870f0be11ca61428fd48e170174384c1ad033a1c2405e80bf12c11c264b680b913e11b2628a89d7017a2902342c05d035a3a747028e9f1d2e06742418515148117860dd865b0d0a527c36486110c6e1784320d49f004e010c320822b049a09dc38382b71da23b343778e8d0c7e0134331885310ae1fec3c68407017a01ba383ce9d1d363a5c740943d087618fca4c45e180ba1782364d49f00ba127c82680470bc3178415b86c79c0a0ce474f45e1835a178476a93731d9a384428a8a4e8d0b489c8148685056e38441938eb68d0b38141938e928cb706ec32d86df0be21a14a4f86c7056e1c4c74d46c78e263b42342c745293e1c4c36345f18be202e405e8aa68cb7196c34286c90be11bbe768843b1d991b262b985c50d911a1605e86848d934fdc9bb909c8d0b17149fb849f0c6e43c484e91cd17f215d40328a448cb7196c320c6410d091b1e74d82b31d7d1a1624f862b0c621782320c2b71d3e127c31586408cb717149fb45e19daa1c4476845718ae23a741598ec08ae30b2c15b8e948ac71c3c3898ed2837712e406685590ae216143188563093e011c01c85e10552381474b8cff020e1d1474f85150376275a320c7111d3517c64e880bf1301178606685590ae212e42f087451afd178606685590b0a12e4318849f067235420ddc749037516162c28d6b054a359a2c2c2bb055239aa2b8c571057e0aa474a45719ae20a9c6b54563a0de12e22acc0cd09723a446b682b31d461d246b682af1cda0acc75187450c62127c703906f1d5e06ec0238ea7097f14544eb80b9017a2a8a25cc491019a10d21c9c3930d9e0c7a248c49105860adc74844919d3a0aa4756446b92c202f44f844359ada35ec1558d6a885f020c43e440d81aa06e405c82f702261e5c3cc94470f5a16121ffc1ff02950f960c68242870720643dc915e86e715f48cd41e78afa1bdc90a408181022d6a0ddc047250d) (ReplayFast.packedGroup 6 0x6740148070828f04cc24c80cc80db21448018216806318fc1308661254640ca008c041019a0ee406384a10e623f7a002c03100ba00442048149055602640d48e6d1cf2001470081ad033a01b4734827f05b239cc73e875f14b628448f2836f14b10476025802d0c3a10e4a428103296901b6700819d056e359c1558e6d005a1874026825d00da39dc21c8785290901b67008c7118de04cc1938e6f068e0334247849b0e7e1c242d7800b07221a92002c0990352052415b8d67055639b40188409007a1a146ee804b000a31c4016861d07f60a640cc81730a2615d408e88010f1e171484e873f1b7e03e4099806d087239da08ec02d0c3a5214385840a800b00b430e83f1043200640a380c7023a04cc6ee8e77013a012c0029484853300f401683f1043205bc852816b0a2611e400c81470816031c400811d1bba02748fe41a9806201740088149056e0aac0d48eab1af200fc90f8ed30532127c2fb823b04ee10d41948eb4886b05447ec816b23a64e5a14cc03f243e3b4c19c8e0e8353052415b869f106a527c21a40318022052415b82ab006206a46808cdf260a34220d4d3031f523aaa018c09919f602640088e7902920aac73682b71ace00c422c803502560fec34f80cd018e011e052846a80630a243c9401188120fec0a482b7055602640188433087610dc02384b918de31c47368d6719f639dc14c803d019a031c24d8011003202340d48709255912e60219227097235b46808ea9025a0334063849b0022006404681730352427225cd22700863ea466f8d070532124606680c7093600640b9816b0aea4272023c031087605241558099008e38046788fa91c0d011e04c8149056e011c6b38031087633ec01a8437055639b414c8c7118de10243848347867239fa023c03108760524155869f008e0ce47578fa91a190a6609581331a0d00c60a482b7055602641a380311cda08ec6b64031868e00c411d8298883f04ac02992330496023c0c690d0853305241a380310c3a0adc341869f008e08ac7d48d7f0086337c6a882990ff2400c41982171ad20b646b987c51af900c60a482b70132359c20f8e69006212e416c8e731cfa124423e86c6892318742488406897300b467d840582560332018c09902920adc6b3841f1cd2187423c82d91ce639f42488407080a009401680310a2633ec700812b1e1a031a248c6830ff220cc3e2441f8132124467d8261083d124604c8149056e359c09582b71ace00d431f825f0c6e40cc8fd8ddc868f18740a482b7013209341a38025005a00c424887a90c7e12e46b38cfb1c0204ac06680c723f611e400c8ddd20661f343fd84050a2605ca25cc4910f5218fc126861d056e0aac141921f0972343481987110ec11246126861d056e0aac7368d01243e09e42b88eaf1d061c4431f876120650d1e0a482b7055602642ac863f092239b46b68e83007e09e490f8eaf06720ca49128e071d4217dc0a88fd9068e05cc0b58575036512462ac863f02920adc04c8707092209dc6b4803f243e3a3c19c8329244a380c74285f702a23f640b9816b0aea47e2248c09902920aac15b8559092218fc3d4804b013a093430e82191ace186c20394850e1711e4363d4811ced186e1f887f910021ddc3c7814700e206640ce905d1c01124631f861b102218fc13b8d690922377a30dc63f1cda35b46f18e83043a00fc04f8057243e3abc19c8329244a381c75085f902a2008a2acc24d0c3a052415b82ab0132156430d8e6d1ada15c401f84b9243e3abc388949b0cc61b1c703461b8ab2186c126861d02920adc41e8277101635a46ef8663007e027c08e885301961fec385483d8132156430d88119bba0b5c7344559849a18dc30e8149056e0264819881110a6215c3fd878d080e11e42ac87a9009601bc07c883d04ee03346b3483d819a35a22acc24d02920aac04c8e6d1d06156413c80f925c63402408c24d0c3a1982405c2771ad21c4401f921f1d1d1ea63838cfd04ee33ea383c27d050639a231bc61d255d186e126841f02920adc1558099097215c41418d671bba178601a812b23f515c67368d6d1bc600e440544b999f6340466f8ceb092300fc342440982920aac15a80990d3e1ca47518409049a0a0c14282771a063afc743841f8c7e10ec30e92af042d102634f809908121ca20a4c0991cd61a7c0a480471d3e08ac021841e881308ec2b84149849a178474b861d029210cc04c8e6b0d3e1024023949f1f5209dc74f8e9b19fe3a04388863f0e0e198ca4d8d6b10a6381401f86368813026473585e11d2e18740a48433049a1a7c2488435007e487c74f92250c563a6c388866510a61fec14c8e05081233fc043808909723a940b7429980620a622f0c099229639aa0a4c0991cd605248a58e9682931a7c04c8e6b0f52052430d824d050a3a6c30982771d0218fc67f843b07f6011c74f841f0e22010c2f086631ad61b1e42986378ff6102230dc0991cd64fa404c8e6b0fb21b1a20fc3391c09052604c8e6b0d3e124421a803f04560264735869f092210d401f921f1d3e186c3d48cff049a052424f862b0c6e3a6c74b843b08121ffc42b87110cc91026016843b081250ec289847902e600645a84149813239ac34f8491086a00fc3d48cff1c0a052474b904b083e12847b841498052093404c8e6b0d3e124421a803f1022))) (q (q (ReplayFast.packedGroup 6 0x199c22285310cb1199e00887050ae2445a2c5c0110e0a15c42c584cf0cb2445c2224659a2c601b22c5c44f002114c60368b5909ee267a227c15f0b7215a422787132225113e4028667229d02162dc856b104a026a008c08500222dca114c6df239a1c6c2279100802308a45a7806d21fe286c88d80110487065437b82428453523c036408596e6021456440d981aa030a042c08501b208a42e6806d0af2286c5ac817b0b7e13cc54a85e316a62d8426784f70ad610944cf84bd80ca035485d881b0cb21c8437383dd8b121e842c591b081b308a4036857901b226d45a788f311ea267c5ac8a8523e613cc54a81b916d22d4c5b0855d01aa030c5a186f721821c7206cd18100d9021623c80d9010a08a403683d1133e17048c084f9150a286c1ee911b221a2da206cc0d9033203e403690650062212a1c0c5bb0372173423484d5070246c425e85310f721d6440640d9845201b441a883d099e13b406c808487bf06e4a6f90de81b303e423c83c516c2507406a8797150a0f7c06c484b84160f442224835906a2d4a41ed34700d920d654280bb143623cc47a81b900da47cc9048b68810b02145a7482185e20f9a408c56b21710f762dc815f07ba51da405c5bf28e51e3e3898b728ae31e3c2b847fda50a487a3d4c06d22a211142f4465d80da2d4c9de8b6087831bac32e83c08f1f1d5c1148b7321a60d7c03047538b72402a29cc5070a711ae62dd80bb03721ae47f2465d830a16221efc3df21f112ee1ee8148845301b425d865d045222dc45a91bc8cbb2a2425dc085169e01b42bc85d10cba422447c88f716ba16fc2798b5709761c6c39086d30dbe1b7436b85470dea2dac30791250aba05941d8847122aa415225dd08900da19745ae85790b7e178c27b89a3010a2d3c88d84cf152a2d942798b5711ee23e432c866f0cd6449425d871d0e961bc47f744bb884a1b4c36f8b6b0b7215740b283b10a36415441188291056163c40b88090f6a12ec88980fb03a110c682884308cbb02140368579268e446c2678b75045247943fe86df0dba1b5c32c867316d223cc47a8b53240e1adc2128b608c6f06e4427408580da0f4483289b500621112036c78f0c6e1974036875322221bd437b90f50e362a142c08b6d0ee22d3c101855921aa021433c8629133a47341db8b69086a2d2a31bcb6d150a1974036875322221bdc2da86370f1e1dc45a78b69000650dc6778b4b02b21dde1d681bf10e2448231bc63716ea144c5b68a850cba01b43a991110de21bd437b8771169e000c21a8b4b076e4d143bb874c8ea718dc5ba87a90cba1b5c36f86d3150a2db43b88b4f133e23cc47a8b690ab6059449388ed1696136c27084e30e620edc5b08b5916a6171c3a991f6900306249a447db837214246a281e08f532db43c78771169e1ea41db8b6d0cba1b7c3698a8516d22d2c2ad89268f5301b45b6877125022d3a3c9c3a510b11e3e31b8b748f0b06e405d92050f721eb496383310a451dde03d8a8516d223cc47a8ac9133e3fbc1e6818503722d6427081748ec31164282470b9d1609ac73447098aaa3f9c044885520291c1e0bd8509212a067a036cb6d00da2d3c31b90fc8063171428591cd0dbe33bc38d8d4107ea18a402293fb0a9a1bd437894430c1e4494018406d80da0d6450d44b98e5a2174921406d80c212e40368ac88d8f0c7c1a7406d8c6e1b1ca18806c8d8f06541e8844508ee063c1f681f305ae4e5225cc4b916820f4432e9431088a28645b3863716e211dc5a483cb07d20e940a48a828cbb18dc03644b980c212e432e46838796512232ec63700da50c45b444b987a218dc289844508ee2d2c50d83e9074a2dd42d883cb097118de2b88b6d0ee642245b9461b805a50ea2b8c015169d156610191e089cb05ac29244b9a5222a12250d4a51a41124e0ef883f0a5e1772247c7bf238910de00e8021039a48c21a6c3ad069910d689081bf075a1fbc3d9910888134a6c3ec874c853308045644219841249220a4c5b925210366542899f16b22d8404cc5bb240101b65b98b6d0eda2dd2018c68d0e9500461ae8b42800b12648ab40018132052415b806d1ace001473a82ab1cda1a7c3948001002200c425091ca806301046388c6f1fbe0c2406340119ce60edc21a872d0612051c73b80410d0a37741fa8683018e0a6400c801b1cf20c7c31487a5262639bc67d8e7d070a012c08180d8800302640a482b700da359c0028e75055639b434f8729008231c463786830d0a00441dc8ddd01f204ac099837b0e6233ec73b804b01b239f4204800103923fb431480308393010424940019bba0dec025809d072207247378e73067e0a743ed87810f1608cc734843700de0004014819902d63802018ce790c2610f40188e690e8e39fc247885110663fcc10c44918c5246ba204c25d0811123e388843d04ea199206cc09d096a036414e4437886610f473c86290ddd10d639f870f1cfd0a6630980410d0a03340638ddd053233ec0c387a9081251f473e84330c7a197497f8ff2830f18fc12f818688130b64734429988f2184c21e8275020600c43328e6910ae2084272821985b239f2036c00502920adc155914b1d4e35d40368ec9007e487c7678133042e0ce47064217807e487c248406d856e35d411d82b71aea0aac75393051d96093414182771a0a3a2403694548353) (ReplayFast.packedGroup 6 0xfd400780210b8a1392061c0c300e614e649c84d792b61dcc4aa40c380e624e426b837b12b6030c1ba88a889af01cc49c83a792b605c63b7895e82974c5c9139338818717542e0872b21fe10da03ac1bf0b6a44cc05c83af258901ce010837b0c120c7c1d384d7001e17e403988a511f2144c2b0816102e223340df8359075a415448086d30dee049c87a871b228208ba039c9470186136c26b83f5239a01cc45185b1113206fc0b283ad0b9501ce4a380c3074e221c26d83f5239a01d4010837b0c120c7c26d800f0042007400b9007263650ac0a5817702fe524c039414b8da6451c42190af0ace0fd41b68811218a22cca1088c280eb003c010801d002e401c03a40c38186236c4af412790de0ca495540c3818624e429c8127112a237c0a580608b973fac915453986b21b1a25bc1fd20e5049e36383a7128e049c0308539110e1bb40bd83cb03821c9c2e588f90a0e158450b87b90f761f0440687a110fe12dc3b145398dda05ec1e581c10e4e0e9c4a385cb0ace44ac3dc87c1110e21fc3b194410a7224fa093c12720e62252093c6c703ba0e9c26b820d0612285c3dc87ed0dee0f2c0e087270eae0fd41fb86010bf20f9c1d2838b07120a54187834f0696150c11e87210e520bac090812708ba19e2394c6050c021b12363c8a909af226c26b81f90e524c7a333d1cd02e5135e46f86c711b622741d38667030a255426b893e91b7005444d48c780224cb4485485390a63be477582a91b1522ee2a6871c915f3e8419994a0913b0f1c1e488e09137030c49c488f811219cc86c46c7874e2554061837b00f61824010818d0dee1b1a26bc4d702e9221e44388cd0b7223e2443c5b50b6223da333c1c1037e22ba2efc20307ea003c30085f9239a199c8f391ef035a42c47eb43a7818624e44da857901860e9c49c88f30bbe1cec46e45df928e0e9c0618939111e226c2348479001e23cc010816d0ba20dec2e5801d0a0e16dc8328201041222bc0648887037e057c26a80bb21be35843d585df0fea1c9421b489b8af21cec44d488f874e030c49c888f0b7e407c10088de911f15e439d88da910707fc83243a78186251c1d3893920ca17041fa91cd038207742e8837b041210dc392872b1106223c47b89d70b762212447c4690382172c2db88bb110a1ee450b8896910711a40e085cb1146220c45588bb0f724f4a442c17b27510e9e0ee85d101860dec1fa91cd20ca17049a383a7111e13dc44189d7086e221439585b9112e0f2ca55488f925e082444743a787ea47340e08947001e008400e8017074e228449e817b2362231c3dc85b910cf1eb487143a7838222a40bd91b10f7642bc483893f1022057c46840c387ea0da44c088df0382267c061899b113a473443388a302ee41d41d387b90f5a442444c499b8186267c2e8932100c1030e4a383691302237c4cf88a90ba207041bd89a30b8210dc395899b01aa250c49f895f120e157406149a391a224fc8c083a90b72480444a499f92da25524c0c96d06d222a44c089549337225485989428a6307dc298498183f6419226bc947099e135c26d893b264e22524b6c7712112257a4b3c189267d24fe1fa91cd1299241e279893a92070fd48e6895091f30fd48e6894891ef0fd40078021003a005c8e6807491e70fd4007802102d64c5a433c6f710cd22d639888b4916f019467248b58bae071c918487d876e1cc41fa800f0c1200842fc874f02d64c5c3724871a1061cac21b486fa5560c9c99948678ba215e49ab485f832a524a394d319001e199a163c2c70e51052e0fe814a90bb07f423b4855837246e48b7485390a60aec1578f4c90a736c41528da29097278458180d518491ad61d793d08d67166c9974349847a0d222f7c6b30bde1ad2424c5b5200d20f68838750906b0ef45eb482586de0dc45094805817e02e44e947a9826203323c7c38f26b11d660df856b07fa02ec0af88488dcf00c40b74667804205ca32ec8270a35162e68a82591db915c60fe80e722ce493418482e505da07148a64531831210ba1efd0af10210a6634a90c883db268c8828a8881c3497c7584085901e1222036c18901ce07b2008c06d0b82021400887590ede2d3c4da865d16a6286c27991a909f22d644cf8a8501c205ec1c0408580221c142b8911700da17042c5819907be2d3c3d48209053202145b0858b02f601b42748b59150a267c0dc844182ba437c84a881087bf01b41ef85c100da435c50d43df80da170403685e90022133c0369169010a1c145428b6916c2057c27884e9133e2d64032878f20e10316032856902f61c4c85d4085884a00442b483df0b16031426c80650882200c818881710be0044382857100da2a140428b6922d2199c070c29900d903162b88b7500221dbc5a7858b03320f7c21284330e0a01b42e087a9099e2a14298899f0b7608248b4912716d203845ad80851336208c414805d0616205c40a80c48cb31704a3a458b8cb2286a1efc01100da0fec2c591690b7a454498b84cf02b21b9c3ac876f169e0824a398299100a27a41ef8966900b0dc400847598ae22dd2373c06d07f6162c98b815922a245a42b88b75002201b43b78b4f040219642678425002215a450d8531235a2b222c5c6590b162a1232cc06d00221c142b88659040e199e88b8b4e8cb348ec036458b94362da41fe858b00ca)) (q (ReplayFast.packedGroup 6 0x1cdc937489f8b7252aa44cc02d28a5225e01694628137158404d487d8c3a521240fc51110f90a6e155829a8f1f50fc3c7419b8ac2066a39cc739103d224699b807290c7170c431488fa95e5032124d4cb049122262ba920c88374e4420d487d8a92232a40fc6fb23b91f1e6a285228d4305643ed46958dea192c7eb4677848e0d4a32dc1850fb515c601a91fa87b323f40084391806a028c09680c685fb0f6417e41ef833a01c20f5c39102aa1a920c9c65b0d2903c615e82c31acd01d67bd8f09057636f2001c3ed01e2000c03a80ad05aa02a4151857105a61a4497c813f247a03349ad81eb1d1a39a40c98d6883d714040f5855306c201820f5c2511ced064e164801081e301d4126852c8007000c2cd81f103de0b4c0f5403b8076094412b825f1dfd00ee01d826304d63cda01dced904e23b82001c0030442063c0549309002e03c42324003832601d412680ad00120a8c2b886030d2212b481e803b0005064e03a80a30462180c2b880c7006a00fc001c003032607ca001c18f032a0c8433b825104d2347c0018d228cef19dc76d8edf00070cfc001467784ba344c1a080608ca7385c6a98e23058600422efc4d313a9154e94a8a5281530884004801d01521192296c22d045617d427ec0090545129e6b283291ab10e5630f87c6838b1874350840a80eb01d40c9c2d307d901d60c780ad0bae07c40f9859b036e169c2d681c527be0e542a185530312064c95d85f50bfa133498482ed06120c1491e8b0909fa49dc0668041006a129c267850324d219dc87a86d3074a01d44b28975109e264203aca79165e284403a8b1289fb02b42a984cd09fa14044ca8a79165e2c7c9618d7689fb12ac281841109590d7e0ca939482e317dc89d41258b0207e48e840c38b8217a4a56857b041501ce061807302e20054092895482e301cc061933b12a901ce29680c300e605c42e08705127226d443e4073a10e14b427e8ce7121201cc1af80c287670ecc00844fd80e605c60b880c280e701cc49c41258ee624e2039c0c310e214b41db873100e625542e089b504121d3c47988a911a222543698acd129901ce039892309fa194c2ef88a511be030c382800f0c1200842fc88cd0e6a25240b6815f103e24d4444907721ca084c09286e50daa39841ec8e4091132224452481f818613f432985df114a237c00780210e6a05b4466894902be207c444c3651201207e39a894907f214349a18941119a1c140078609003a17e483b81fd0dca224406486d5017635922efc5df11bd194e46f865309fa350c4aa465391be13f4039891f0af607ec32980731252030c40f876f1229207e5b7859b28e513f627e88de901f1bac0bf882c8e6b171445a44fd81861dcc49c80c30eda01cc27e8015125113f6061876d07f214349a2801511a622ac9a1885d116a0edc4a288970b8a25dc4a84493936a23ca061c0c311be124c2e084fc8bd708242f544fd8e6a13f449c4735892651cc479894d11a2124c4ad805f112a16e4249895b28e615e42f184cf103e251c06a88890e6a11a4a0380bb24021e5c407811309120b04008473591421cd45664889928e124c454856102be4904483481f89fa256c24985790ba2030c0398947122a22fc0dc89b5113e23cc48d85610b72057c2e0805f086e178c4448725099e2214920891909e6245a27ec07309fa223c40f90d31251207e447881f12bd223e4ad84930ba213f499083d101860f1449f88a9268e223c27b88d1128616eca55488f8416419227ec00f0042007400b84fd26bd207e836895a8b6706e40f144fd92b623441fa91cd1a9225321cec01107661032061c0c312b601cc4a3800f07f2143400e85f90bae0e742d9881f123e224444c88a512ce4c844ab8901078623349a189410192135405d8dd311e213f444788e7045e22761138d8a9133030c1ce881f00e6247c2d983d112b6066410988cd0332224400783f90a1a008400e88f90a26057c9a1816d12820324925481f80e6248c2efc5c1116916ce4ad84930af21cec49c4493818625521cec95b073a41941ce80730186459c48f439d818607fc4aa41bd8b7e07fc80f40c392b60e74061894312b6124c0de807320da248a0dec94711be257c3b88939037a177c45441bd89a616cc8a388410f5a23440dc88f5017e06f449f44938186256c2498073124617642808017003a03dc4a388950c0a180483686c5103e035446f481f89b637fc46f881f12bd124e4ad839d8a5a124c39881c7076e0e7c1ce8609004243a418e4493892624e20a2c14524d5124e4b6895a8187256c249889512b614b4836895f1132251c061881f89b61d7c40f893e8187030c46848999132237a44dc159281d22661fc850d268614b2249c4930a5b01cc4914493a0da124c29683091086237c46888a90372159c49f85c7215623d436983b510b114b64af87711271124e1fc850d2685030e2da81b909b6035429691c1092501ce03980c312b5221e1049168889f082492240c3818621c4227487f8afe0fd41fb845b08ba02249ce48718eda00544af444f818601cc4a38955136a22a4468837b07ea003c01088f30b8221c40b6894d12be486c46f82010bd246a4267939b1276057c7068e0f0876113a438c5c10ba221c2437c5432691210e10183ec8e5302f400846c79ece3d4415c8eec8b9707dc0c491aa89cb) (q (ReplayFast.packedGroup 6 0xf8c48a834b16962dd43878fa50ebe0b7c7d84b7596960edc19283290696245c792875f05be3cb248bc8730a59245648a89170e1e4aa248bc2a505560aa45ba8329070a3f4c48b92731e492dd67d5870f1e262dce13d9044922b24543878f60922b0c9419483271de6245424f93850e2618ac7bb4b71a1ea524a5b6c3fd09ba473a5b3d0bf23861c72541c45115052d9618d83190c0600641514b5d815a13d4a2b81eb0d962d725b0c225066a0c945a490391c912d762d7854d23d92d6619a8e2b16af0ac471e4b5383d616ba5a5c01515712d267198e2b057a38525a1c37113e92d063b68a6a9637080c4da80110e4e00541db83a502ca16e40df84350daa4c743d587af20621fac3f3882716360f2c0f083890a5e0ca44934b1b83f226d400883b7074a2d045698afd1636063437b9493207244425a0c1f922ba1b4c5808b3d8b022c7e85f806096372b4c57e818d0dee524c2c0909906a6444418781b10da60cec1408227157d299e4da81f914cd1b5636a855f161a249c4db89bd8eda26f2586c0b926c52bde57b82bd0586338257bcd1b057633a256acdd5057a362a215c6f308551c2e385825f04a239e2566cacd1ce20cd47054acd865e0cc47004acb932a138458f4ac99cee0c947594aa39e2a2a8c19b83351f7640e47284aa39e2a0c947cd4a9b82de049a547d021142117f659a801528cd038e2f985fd01c52a26134826f1dfd1f1e3e39204950b07e40c4949122450e6e26284c70d5a034c1cd876295070c6ca2b86cd2221290605c911c8eab1384915816510821eb43aa4a218af22a5250dc8df1e023d4c1578db694330be44ef49e983724a9a4e9cfdf16a126b64d68f81064a3c124d6c33706523bd24d1cdad065236e24cfc19523d5266e8ed871a93234ce48129062930305944bbd10912eb40345ad42b3855e0acc642496d8be64bea3e5cc0307fa309a255c5c70955009e01387ca929300444a3c0011af63a741578e7a8953171c254445d8afa11724a2c7510b8e03224a0c07324e21b122ccc5a90b32467a49fc7eb071924f64599381115d24a62b7927a92470d64030491b86b22e6248cc7ab0a5e4f3a2c4c5892361245e6e18dd7070a36aa48ace611c6a0e14727450f8a1e3482485c26d1ce124260b2815d146d23e6004918a91eb0abc5a746e18ae618a4370871891e32ad41b78a76912f0db453c478982c22a6a331c663217d18a631486272139123e1e3848f03691d9619a8f08869b06fc1a6471f8406063486a47118b6a20e2372c0fb1a41198e31387208cc333e4307450f8a1e3d0a320c4f90415165691b80108a9347c4008448f891e1fba2a2cd2d04c23e22287c26d1db913d628894bc88c7020c183829288a3160485f443188620d4a1b2c5470a920d3a11cc45122f908d61b28bf283df16943b2402991ea31e4014930311ea31e4287850b0a8e14ec0f78cb10c6a1c8437241ef805231cc478833918cd022e241889680e3502c330402991ea31e40388c670052312c01f921f067232c2014c1ef187a23d463c807118ce067429d8549036200a464f850b0a8a041c04591d92092118c27a896e811700a464f8c3d020e07bc65588f518f2022c0388c67033a09bc6548897090632b419c8745196107be47a8c7900e2319c0f7827b11ea411463c41ef83de0c9c65041ef8a1e14442a3854906a60c72045c5a50b4e0e7c04540af807209e4115408b8a1e144418f8ca106463292038c50b0a224fb2014c8f518f201c43ec808b187a23d463c8071244e319c014824d04ee0a1464e8cab009a18fc0578ca9087607bc3c4900304720cf41a08235194102be47a914b18f101c604588f518f232c40578595049a09dc1428c9d195618543889377195618fc61e804d195200b421d866310a2215c801878d04720d64038459591ea31e40218cb1187a15142a3853b207a08bc654862b19561c7c230871104ea23e2057c08b187a319c01488f518f2142c2a4853b033a06c4057824d04ee0a1464e8cab009a18fc30a8711293632a482484330c8102be0458c3d033a23d463c850b207a32a428a8a4c811723d463c821d0b46142c2a385950a760a0c04588f3189602bc6338617260640f4318863519561c7c65484ad195a32c438885150906303a057c8f518f2022c02882830246365c639408b91ea31e414193e918ce316447a8c7900720a0c10e85a70b46143428585110a8a151c2a4853b0c2e4c0c81e8635195632a4658871f0a2a1c44595825f193a014c16c808b004613349a980af183a04a40fa89d701aa2bda425c75f1095022e2868511043e014c01185a70b4648cc0458123015d226621d8898920f18f402694c8920312743d448f988762c6a47ac32f066a0cdc6528c67196223dc47a8c4a91ef00f4a2d48f58e8a00441648cac91e3142c288803711e123ce01a850d0a22027c9ed48f1834a05b2473c53b26d9238632192d50faa1ac2165c2a71b990ad647082cb1b3a0ad46d742cb85960adc7a548e19b6e3d4c1598f8a91bf237c15d82c305523bba46fc8dd1b220a946d448dd85560af46c148db85760b0c64848cba0964e2484e48c3866e530245ac55d219d22ce4598cbf1c360cdc72d48b3997e0cbc1998e269157373c78f82c91fa1229637d905a8b0b3dd46d944198b0a52c20c5c41923fe062a35bc6b723c9228e1138b2e9143) (ReplayFast.packedGroup 6 0x363c6c08ce12696014c01b809116cd260e0fc8a831585230e1db872d0e824e0446147658f0e274c5d184a48bb71d243a08722888b069401b816a83eb004422285db0e8a1cfc3a383e3076e1d9422285db0e8a1cfc3a383e3076e27fc0fa925d0ca522b627a8b5283eb282c1db83e30bb61d1c39f8745088a27fc1e583c9074a27f40fa8983122a2e644568a6b13ce50c40b08a749307057405c896503f2260a505c3b707c6176c3a3873f0e8a11144ff83cb07920e942eb89fd03ea260c05c8a5e93ff4d444b4c969066a31224b4c33511bb1d7c46e41f5876e0f8c3a3873f0e8a1d941b7836d044e194c3af81f512d2312446e496983f2089c1f1896912e622b417a8c7e92d3059405c89d70dbe2632456c73f0e8e07e41db843706ca24545358973115a13d40f5818d0dee160405e85af221e298c238901683eb089c3a2873f0e8e0f8c1db89ff0bae23744b48365122a29ac4b081eb0d96065437b82f503ea414c1718f0292d3059405c896912e250c44eb48dd9b22311c6c28d93257623724ffc96313ca02e417a8d8493fb080c0fe8b3b06de0db41138a0b13fe2794329943102ca28123b2c76510a6314427a8b2a888b176c39383e3076e0f441d280b113fa1d945b886a50032002c0638203041207f40948445143a2cec0e083890fde1ecc3df8a1713ce283c2da81d6943b089c77c826f1a2d111658484450dbe28724fec01113fa0edc2ed874507c62af4192833516ea2d2405192cf018e002c352875f1c992dd614a82a516b127f61e585db074a080c0fe8b3b06da27f41138abc9677297c0df89fa965707ac9bd4abd87960edc2ed874507c61d7c5958abd064e39249678f10957b38647128385259e2d2242fc36f06da0bd455e81f912e2217c4b44abd92c626344c2818d292527ee36989fb109e0dc455e86df15852cae1db86a50032002c063820303fa2b04478c36d1411176e39383e3074a049c18788f100222dd42ed8abf016224fe0df83370672385c71181d1055624fc3d54abf866e0ce432945db91e22dd400883b7024e13d41f187490e82176c506c3370672385c6328d530e460aa470a45db8e821d244788b75076e0f8c0df812709ea1c9c2e683a50162240419b833918be387470b8c6503a238841e587870f5628341b68b2b0b5e129423380cd0fea08240fe85db157d2cae0aa81cd03d207f46ed8105132928364788b75076e0f8c0088b3b0e924da419b83391c2e240471083a5016207443da812709ea31943c38c5f0e8206fc39385cd141a16e458d859308ce16bc0aa81cd03d207f46ed810512dd2836506826f05ea2cac6794b75876e0f8c59d8011024e2e5c7928e270ebe05940ae8f2d16ea326c1f18f05076e13d43a487410e463bcc1548d9526d2283413782f51a3a2cae09489d6941b2cac5418a0c972f0cd472082bb057a0a946b28e65208e38d259dcb3b0e1e4e4a59dc70506de2c243af870f0e262cec7968f2726962dd679592cf25792cee19a8e631cce39049a582bd1cc923c61a4801116761db41b8836f11e226d44f34b3b94f629ac11383cb1c3a0ce47924a818bea17dc8a282a28693245437b90f506a60edc1b28b670a7e14f438d8a81063e17dc3258915076e0d9427a8348950324541db8365150650c455789f5122a1bdc87a835316762a0411e836d14ed2a060b083650446245437b90f506a6008418b871b0c960edc5b3857d153e2db455285c723ea19bc44b491586ca0edca2b8915150629fe03089eb86b227d248ac3b706ca0c64005801916ca40d45a583e3122a0d6c1ac8a99150e27dc1e488530406031a48ac3b706ca0c64005801916ca40d45a583e3151629fc5488915018e080c5a1491590a60f2c1b88a6103f227aa1b2cb4b06ca2dd448a83c900c1245648a87450e7e1d1c1f183b7002230f465e8b97244e2a0261ec3e3122a1d1439f8747076e30f462c82bd18bb32245cb4c59876e0f8c48a8745187a30e41928f2298970aec1618f22987b489c5c98c3d18833e8c1938e5e987b0b0c6de83271ab9303e0e09135238924561db8b7507c62d2c1b28915181e0f2460e4c399e1201d415e82a51f46411c7ac4c1d86223e94008833706723c247228fdd270a3e8c16182ab1b7a08c47ac4c0f86ca018248ac06107920c447bd4365922a0d945d2c8730fb12e361938dbc950338ec1938f7a86cb0edc5c68a8106ca24543a2873f0e8e0d2c5a583e3172e2e947858bf9064a1d7c65b8f7f257639225fcc3e3002a0edc7808c7f0ebe385c78192bb0ca23b9415b8d851fbe274c5d190dd20352e965ce887314e12e761b682f513da080c4bc4b978eca2e7477c8c8b1e460b0c5cb8ad5015a028c5d185ae971b24543a2873f0e8e2d2c1f183b710e600445c68ba5173b2e741928f7a974b1f641b28ef919163c8c1618b9715aa02b405185af0eca2e8e95f81fd28d52e7615e83251f452e361e58b8d173a29aa5c6d493031a065452f836d13c929ae53d8a6b03f22e325cec3cb17330dbc1b88a5f03f2279a5cbc2ab24c92e4e31a9224970b00247ef921f11bd1d965b887651c892dc619283271c3924565b88915076e2a645a58b85079629ac43981f914f62e361b689f697133e4c1948f7a970b2e147d28325064e3c945bd8e60970b0ca419b83391c8a3c245bdc87327d12456008891516eb0edc54b49158696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcdc32e419387c60edc3a487450e82049c27a8a6305760a940c99047188a1c8a0f4c0df076e0dc45ea41a183d2385a06fc3e3076e037c70b8e1d0ebe38940d081e98ca6388c96782ab1c2906866328c6100760f8c00a83b70e921d143a0868b024e389c38d8b67141a19ac33791bb0a7e24043c386c5092a1294263815503d2073206fc3e3076e037c3a487450e82049c27a8b670a7a1c8c0c982a514c5064e19b8e3481bf00ec1f183b716ea2d24048812721ea2d9c5b288370a820c5c8f6409180760f8c1db87470e7e2d7419281f4807700ec04883b7162500ee04883e3076e00ec06f8011044e0db41b789ed146200c40b78a0f1455037e01d8091076e0bd406f826300220db41b7826f173a28c4018816f1456059467981291aa5037e13180b103420f8c00882a90586176c3af80df04ae064c50d40df83421d7c01d809107c60edc3a487450e820dbc06f86e70cfa1c8a373c0df1de60db450686e7146100ee01d820305eb024400883b705ea26e20c9cee305be3ca201dc203034202441f183b70022089c63f8ef918fa1d7c1b78f03034e23c449291490b8e16049668365122a22fc45e8a830326063401d9016834f0f8c63f8203076e291c0d3929914be385c35283391e09069e1db8203019a171c0fc83e30aea230c39f872d135a4e0484f41a1876e00545eb80918122005459b81a1104a02445a581bf002a0edc1d281a7136a07e4101801105ea089c4ee898f1332275c0b292a70ab638744f18927134a27ee2c086d3217d266617a8203002a33bc1b789e2834f024400a89fc8343209404883e3002a0684509814d02a21444009826306de095c1378999040606940d38c3f1a1e27ec505939e933305bc0188998942706840a6815101222d2c00a83a5143a059c0188a12943b06fc596816f254e44240fc8b390f562b14a49903126f9068604880150342080c0b78031143a284e5098371167128760b78031002a26661b6836f14b906864128091169600540d0899913c227ee17a80109333266405c8b08834311144128091002a068459b826304de33820d0c09107c6005406688f7007a171c063817302d6006c00e8575034a068459b8c3f294e1cfc84e8417224a00ee67c916b007520960488b4b07c600541db83a513f6171c4128011143a266405c88f1148e29ac0ac803d03a247ec0b9816b0f561eb44da81f9206221045998ac5238a1c445878b1d28623ffc59c92c3257129ae52f831f0d4a1b3c3a59369165a059470b8a63866e390252fca5f066a0c9471b4a5f9e16385a523c0190016031a50ec3b707c600442e3822718fe31f450e8e1706723c2c78281eb0d4a1cfc3a285af0032002c78080ad018e3b9415b88f0943b0f8c1db8011044e00545a58a1d0b8e06940d08d1104ea2a2452389ad150605c49c04a4787c6089c1ab836f18fa31fc5a58015076e1cfc81c92bf11e202e44d88a0ba926278a412c203002206fc50e8825167200c40b78a0a943b089c412836d14ba00c4528816f141f059470b49fb83da080c0df89fb002202fc47890a513fa282e509815d06e2385c59c83370062213c59649fd86da296a4fdca4706da2c820f6c0cd11e220140f648f19b0a0c9419b83351b5a36e481c8d568bb7322c64483e3076e362c42985db18951d963a488f70ec9230e6df856f0aea083242fcad51b6107d672481f50ebe13f661c8f7a83eb07d415e8cc91f5a331c95d41f5996e32d495d8f7e81231c9c1f183b7074a07d40ac801101221d1481c836509fa0c947248295037e0e343f787b303a20aec1648f7c89fb0edc1f1801101221d1c39f874503ea40e462e83cb079213f41b281bf074a217c72488df070a23dc63d92bf040607f447889fa90bf02b41f184fd07961d7c42f8c97192a3ca42d782c301562e8c46e485f8d2e0b7c151834b11f207e4101885f157513f663f8ef918fa3bd43af83851e064aec7724091802207d41f183b709fa230c4d68f0527021c3c36789fd01221d2a4fec3e3076e171c2e2816f1252080c5418b510be23612461c4fd03ea00441f183b71186171c3a485c502de080c06688df257a0ca449482a30c061a5c9c08f110ebe3c22494c0091e19230e27e81f500220f8c1db80910e961cb4397938111860ca47878e49058608c46c348c39e5608c495e44fd83ea00441f18337044e24a446184fd057a0aec4fe898311ee315a4fec5c70e923cac6ec89e781462d4227ec8c307c60edc4d68cc12702054430189830e92171479584fd02e5260e4c1874a91870f8c1db872d11864e0415e89ac93070f8c1db87410e461d9491f49298bae153c2a68cd919864b4c152875f06a632cc16f8cda81230f8c1db80df012214f42eb854d1916326c38e83cb0e1e1d7c561867d992e4b2c64740df993213d41948c8081231d0400881f507c60edc391876510a60f2c0fa87650e820edc391801107c600543af8091135a3c0c6c28f052702352c0c9870f0bee17fc35586c521ba037ca188a8302dd037e535934b01723bfc06f81fd13bd037ea35898d01be19f2048c09105523bcc77883290e1e1a2c77393810bee1aac9c085ff1a961b1486e892928d623e45418b0092530aa40fc81fd01ea05bc6f3943101fa277a3b2c741076e1d92048cd831b2a364c1c292a50e1e352c0a88091130605bca1889290bf90246138825704de) (ReplayFast.packedGroup 6 0x1d1c0c983e3002a0edc5fc81ec83d30b0c57b8d871a9a23741888101136107160b7851316ca00440f181e91892324c61d8c8d214a00b423c81c483d307a415e8325199107a61928cb6829f2d940568445029e16bc97a801103c623c462482bd18a9078e0f18c93058631fa0f1c32505923322053c6970c0a088414582ed006e4a8402880a70b5d0606093816f11f2171424586990e95058e05a803b07c60edc4399223047a13d4008816303c606042e387490b8a05bc0fa8603046207a20fac16f10e60c7c00c800b019e07a655f8b972579078e39691450d3106063a587230d224b2c2214163876e1d1c39f8b5c816b00440fc8015016a2c0c05a8203136a037c0c981bf007600541db83a502c61b5488487ab206247140c08ba1186a060e11e818d21d9060606f8193037e0e940b191090f5640c48e287af104e1fac10183b702ca00ec1f183d122ba01ec439818d030220dc3a48151148e2afa0c0c0ad052a0e94439823d031a0c3c27a883706a60e340aa91d482c702d4101819301be00ec1f1801502c61eac3d69031108247140c081e30b8a060a0f1c9d717361c4411e83171801060e05a83b7015a088401d83e3002a142c2ba8183034a059c0b4828b052608fc120823d0c524c244888b6501560a8489285af0c1e15349d841838aea00ec1db83d1213e1cfc5ae887300f506064da83b7015a088401d83e3002a30a44ab8ba10a1617142ba8873047a0634540883705160d4c005815102aa02242a6870122f245920b1c0b5040626d40c980df00760f8c00a83b7074a058c4ee8c29017217142ba81d102b2427c39f8745093212920b1c203037e00541db83a50b6a14240eb8159017220144eb85c70aea33bc84f89e30e7e0d6c5ae8873136102d610181f9136a0a5406f8193037e00ec1f183b7074a17343938b1b03d20f2c607838b0fde1fb43f888470f661efc43d81e322de034c29785330a6e06040c187630d5a454c5b284fd043602d44d580b9064e074205ad3d70b6a14242ee81d70b26058c25a80b507e61a1c23641e9837e07a4187831110e62b4c4c285b50172075c3d688410e221db45678ad7011219cc14941e98e4e0a540df838d0fde1ecc9eb81e916ca13f41e48ad3130a16d49e841e9815a0884439823d031a13d45408353272a1534380802102aa44948bc85af0b8a2baa0c9c03b169624540c981f903d2299c0c6823d06a61bdc5a041e9874a037c5a58365061e2454393803b07c607041e583890fde1fb43df887b03c60784069853703ea1d8a0c9c915007608f40c98ab7122a0d941db86f706921b2c829419386ca0c3c06f8b4b0e4e245401d83e3074a1ba40c981e913ca07041e583890fde1fb43df887b03c61d8c06981f58d5a454a0f4c193169608043b689f283272d2c3b6819304022aca0c9c3a501be2d2c1b2830f14d21c9c0e083cb24c6285a06fc3b7152e00ec1f18015076e0e9406f81f505ea064c0f4820317ae1db456e85090f561eb48188841240a1494a1880608a4b48144dd8b7d0e222eec11e831781120a2a0f4c19305ea16d40fa80df00760f8c00a83b7074a00c40f48525062e2b7c2b3850902f651241e687af16fa42bc0cf823d0ce114961db801505ea037c018876d03d328cc1b88bd883270bd406f8015076e05640ae8cef0326080c0f4419381be056467782f50bb207d400885c500760f8c00a83b7041a15d484f873f0e8a12640c984a587c623c446f8b5d24220af41938d868933056484f8a471b7e49dc35280c714be484405182ab057a31ea17ac01101be17141f18015076e0bd40ac815d094a2f4c51682030aea26dc0ed909f0a4a1cfc3a285db148e03346df86a51a5612642e98bb71c8e13645e145db93fe217a252c15d02b207d400880df0b8a0f8c00a83b70ba226d41049063146625ac39f87450172230c4b4885e85eb07d400880df0b8a00ec1f18015076e0e9417a84a50ba226d4104856f140228cc4b580b903a21eac8189205143e21cc93e873f0e8a40e44619350894b1714285891d17a6247c5168adb040615d40ed81d10f5640c49028b79031a21cc911823d0c520a2c1a9939501120694a43854d0e0222940aa847122f10c5e0188a3085eb07d400880df0b8a0edc1d2819900620dc45e88adf041206e40bd9149137607443d587af206242bc8d88811178a4ef45dd41f581be0edc0fc8201006207d45e88371145907d606f81f9006200541db81a083d328cc3b68a3083432f543b68bd6832702e44de914881bf004401d8015076e0e940f480df02ca2f3451589b503f2080c5e38ad913ae16d40dc80b903ae1eac3d69031108248143b6871116ee2f2c0f38bb481bf00541db83a501be05bc4da8203032606845e6925b1795068636a8bd483270f8c01d80df02de0694149820303f226d41db83a50ce62f3c56e85090f5a21044dc87111771037e0f48015076e068418b81f505ea26d406f8bd3179a156c0c94317834207a400a83b7062e2f34515876d136a2f1a18bc55f03250bd60d081e9076e07d45e589b50326156c5e841a187c607a400a83b71c3a0bd40d08e250ebe2f5a17ac3b70e8a049c713870f03ea2a0c5ea41f5802a0edc51980df146107a600a83b7033205740b781e917ad064e1f183b7074a064c5ba8b49015a07d46358a5f14c61d1c39f88ac83eb16e415d81d10f5e)) (q (ReplayFast.packedGroup 6 0x22c69341c5838a38d41938f60848b1f649f4929b03da071619c83291c59037e01283b700c2037c81b8ba481bf037c07c8013038907a61b280b91aaa0c9c6cf41c5838a037c07c83b7004a0f8c11f8365017207a448b8244852b2dec25342459b3e0ca40f6423f83c607ac0b181ed0672086e71982179c560b0c6aa41ed9eaa36ac1618f78838b037c01283e3076e07140f680b905520adc1b29037042e0ce47cc421781be03e400941ed838a037c07c8013039303e401283e3076e072481b8163067236e41558dd8839300941f181c903d321cc11d41c9864e37041558dac838b037c07c802507c607241b280b9023a489c9c2804713460aac6e083291bb1011e9c2914b042e2d1c02380cc823b00941f181c5055607a47258d6306522e4c08e41e98e8a49cc25341c981f20edc01283e303d6058c0cbc0130327064c15482b71c79064e6ab82ab1ac5004e01283b7253641bc009823d00160d7c9ca818d0419058e9128a4727e104767208d65055649cc73240df804a0edc0b180df023a064c81b81e306723dca0c9c11d10e614b41938f58823b047443993e90a5a38c208ec1e303d638c206fc02507c60edc06f81e9032e07ac08e40df804a0f8c1db80df206e07241f183390325037e01283e310e6037c11d8b8c83d7127c2fb938083d30aa415b8e3b270a3e420e4c2a906723e4a0c9cf931bae0aac9398fd282c7064c1db802501560f8c1d281e902c6080c10481c917a228c456f8a9902ba0db42848b150f5621cc11e903103c64e948b941c986e21db45164163876e0094055914b074a25e40e489bb03724a9c4eb85c50296058c10641e9815607f410089bb0eda26da0c9c3b7004a02ac00a83a50796064c0f481fd040206548a589df06e20dbc4b089650daa21cc11e89d7206e0d4c2e28541213907a61d283b7002a009405583cb03260724580820907960dc450341e3950250fc82641c9874a0edc00a80250156064c4c6837112c5064e8a589b503f2080c4c689730daa064c4eb41c59c6e355c1948b931c810476913938517120aac08e41979c76357415592731cbd064e2e281638aea05263fe909c823b3e8c1948fd281ef00943a292271881037e15482b717121d147c840ab81be2dcc1a590370155037e37b871b0e4240dc2a19492816b0f2c0a440ab8dee43d41a94013876e00944399037047a207c10e83e30ba21704104820100260e4c9ca831f0e96150c2fb85ff0c061c8c2f182e705ca130c4a0401390e608f4009801903221e3c1a982e705ca150407b84c30bc502463538fef215a1b4201dca1b00760b24a59403b9b0a0ac46ce40258022024401280ab00760f8c1db83370672071470b4091804a02d43a087450e920edc05584f507c63c146618983172d009605a874501220f8c1db8025054a037c6598b970eca48d206fc337004b02d43a087450e921a7c1db80ab09ea0c3c11180df032606fc01d824d07a20e940b181c9016224040e887ab0f5e1ec43f387df06760b340f18c6518c6317c70e93691c421e1c1c38421023a387c18c831f0c42182437d81970046009401a8cf3021a10e418087e5109a101c2dd847a83c702ac01d83e3076e07120e4c0b50e821d143a483b7015613d4048803b07c6069c50681c582a2352c22293ac82c702d43a087450e920edc05584f501220f8c0ac8163141a069e6ca82a91de5058e19c80b50e8a1d041db80ab09ea088c01d83e319361e1c08e8319063e182437d8197004600d49d641558406275a08ec00b02aa417a05ac3b7015613d4111809100760f8c05a88df023a058c0c083391e561d1c39f86cb0d4a07aca2b80190016008452380cf02520a2c14982450c4e183c23885af19260aac63d4163a072058a0c0cb490556388a0b1d38102a21b3c94c85c50e95047615282bd066e2d847bc40b5815602441f183b7016a2d6419b90391e5502d6055830f0122064c06f83e3076e0e9477c8f011dca0adc1c388f1034e047405a873f0e5a3cac9c0893e823b02ac18780910326037c1f183a50b8e1d1c852893f1e5502d61f18c7f1e020edc05584f503261d2c81c86a503d6385c52381c902ba04a408d81311df634446f4811d1df902ae04880df00760f8c1db8011015602d40b181810e8e1cfc1928c5d1b36060462e8385005231ec5c28327169200f495f89d31746080c09485af246205ac0b793fb051611c40a6851d0db61b8c330418186523caa0b1c3e301be024400880ab016a0c443a281270eca153c2a6834f00c102d6429832506520e147728ef30e8a237a055c01101220f8c7248745024e26b40558765254a4a746cf40ab99460a9464140a79252049a048c3b7015a00ec1f180b502c62d940c087470e7e1d1404880a3015623e452f8011014e236c0f185ae814f0f8c252935081230edc05a816316ca06043a2873f0e8e064c06f83e3002a0a8c34b809114be0044053814f857a48449b840a7802231740538e1906220182053c16502ba0c9c788875f14a22894018835b14b902461db82a30cfe02d40b18b6503021d1439f8747015a00ec1f1815902de148428580a7029e07142d7946b174607f42568011076e0b7405a816316ca06043a2819307c600540f48091100a07b40fac2bd064a37020f4c7450e7e1d1c0c980df07c600541db8c5d03ea07a46c88f0f062224320fac7450e7e) (ReplayFast.packedGroup 6 0x8244eb8a4d097a306a1cdc6d509e62ffc00986d50402157c274846f14422a5429f8015149a2bd40bd85650d7a2f240e0872707960e6a35ec6e91855159661783770d79157e36a820913ae004c10084f30b8e11e424c80c522ea133c37d8ad90abe1594032816f075a057467a921901251bee10489d7211229342bc856b00ca05ec25e8aa91782307c0dc87270796285c3dc907b0f7512f60bd856b0b9e109425e40c598561b5410489d70402293460d80c515e91b9e1ac8b948dab11e424c8c268da30c2433046c786b20db45ca8243164d1af690c8b2c8d6b074488181168d370f241e58ad08acb292c1008a048abf2ab41008a6489332abc0aac55f0aca055424c8c0c8d33080c0f14499802a194c24c8af5004b07e401244998ca616041bd8499031a0d4437b8661292642fc33183530a3a1a94365824705b200847f7860f224a50d224cc3ad0b6a01841e38185238a123c3ed87b90e4e05643d6849913ae19f40084499893218aa343c061238a2bd233ec1bf0d6915962af8155181a293442486610612275c2b284e3283e2ffa2afc55f0ce342241f246538ca630b215ac2b512360d6492b42b5856a29420aacaaf02aa2f22330c3ed00260f9a2b2c4db1835157e2b28bec82ab05545f6855f0acb1dcc615455fa0da0f962af8c2c862b13340394155981a15943308155031a1bdc1a9824707ca524c18a94cb0b8e2cfc19d80d71fde507c039415582aa1986329865d802a30b2329c76d185505568368155173641b44a789510b8e1cc41db90ab06762ac436b86a71fde42b47eb866b0c570d5c5964621817200420aad3450b6a171c39883b721560cec0308af51296253455880110dae1a9c7f78185037248141e683b5215a1ee43ed8fd70f5a0564335904503ae2b3405c81548acb15945e445db99ce51ba2b2c565149a14a4673855f06d22fba2b2c56514991666872839f076e0b4c1f3456597920edc90c836d1651157e3b88bec8a5702e40e8452992462932292c1950dee0d4ca2c81f2818b1364062451d831a3e5a27ed28511964d9c9fb44af8afa0232252c039171d127e484878913dd0e3680b874c857f006494c42b9857e0e3415c82bb1ba10e366da8f8e857f3c8478282bf1b290ab60dc9208854f1b1c15382ad07190a9e1538f188933080c8f3447ba54a4a7a0d3c9ad064a0ca40d344719bb20cb46e0446da0de487c3a6445582520fba222c6150d350e8639883a086431cb419044439a523db49f38f3087e7338c6e793e71b310e4e13d864b27c10a9e36382a71df90e367b382a51f0d0e2e7388e95054a3a8a1c3c3f707f213140394245848a00421b2c0a3208e1a643a8434da6f22b4c56d83c915fd0d26856872086770edc8da431786b22b4217ac5b711690b365148a268597171439686db0e9d0ad63b68a4e854730bc1b88a50854327e44fb42958da6249a122c2b5048a0a5415482ca852b09147b582bf1b51091616082c30556368200cc0190016033a0c0c1811c2d08fe28593c88437106400841eb8e8a00ea0f4c16521f64034a0241e38b0242fc0c6903b2072524a0edc0a3261107660b285b903b243ea0e4c16502ba28aa076c0ed08c906c611e835e832f15d40234151a72a0d4c0a891ee81ef42b438e40f180023a7206fc0df01e239ec15d8d7a81bf39b49f58d6c80070b44001409180260fb201dc8df007500968278125006e06240c781f328ba05cc0288123239a1b7c38d828908aa4b92009c011032e037c10181f9136a0244009833d122a00541db83a5004a2f5c07b8add240a06e43dc87ad2212075c2da8bc681ef02e40ed89d7130e059432d4025832e0edc0128013067a40d41f183111ef630745c980f7058636f20cbc0df03f2004c1db8015032e2f5c1e38b02832f0edc00980df03f2058e1e483cd15b9052601c9303023b487c38d40df81be0244009833d122a0d6408e84351499047600983b706b228ba06fc01500260d6452d4091804a011c2ba914b239a004c1ac835b14b1011e2e2914b0291004e0088025229600541db83a501be2d2c009903516fe06fc0239227284a1c6c5d392a7173604748084047837e011c0b18b9b254e44245d387af104e0244369884f22ba28944da8ba08123244410e871b208a18ac339866b224a2e2c5ad8b91012243ca0b1d14b0b8a473405787fd174e04762ba83711449011e8a5816502ba2e6c51285c50aea1ff40574013969600948a583e3076e011c81b81eb015e0474101816302ca275c05c8013039208fa0b1c3b7004a011c08e820302c607e44da914b206e07ac05781e3169600541d281970daa2f346148af913ae06fc2b292b90d7a133c6088013095d065e1db802501562d2c1f1801513c602e40cb8d54823b00948a583b7008e40dc0f580af01562d2c00a8c3706e229442af8a51069a28ca057c5c50a55011e5a5802507c600541a58047043602bc0d88c4f023a1d1c3a28b930ffa07a40c9411d969600948a583e3002a14a40f4811d055238dc1948e4083d305940ae8a50836306340f481b084372dec01241e98a820d3a023c3b7004a245c0f49273172648940e28047040604c40b790a50b3243ca0f4c3b7004a245c1a58b7307c6091413c81e902b2489c9c2829503da0ca47af82c31e9107a61f18025048a09348a581e9038a1d1410d815d064e3d747af8d9f1eb6))) (q (q (ReplayFast.packedGroup 6 0xffc06e864f0976296206ec081028a2f6452e80dd16091476040851c83c3197427a80810b7217040b283b10d0e15ec6a19475295a2c044ef84cf03720f1488487ab0f5e40c4a0e882703c21466611852f152a13b428c865318291a1e040866386d2296232ec081028a30da27ac145010213d2329c3fd1809193e1df83c515bd17760dc81bf15bd13d61e8946e871f0e3c1a7446186aa0d9c585444981763f821aec19b23be122217cc4df00ce23ba0f5c97503a1062e2e391f48103051428983d108c217449a3808106aa018427a809588a21b5c36e85d1264242641a8818d0dee46049a3818306a60d3c123831301ae183c2248459053e169c80a9079244e4a64008830d03d5020683285c1268e15e428983d105f2082c06285dd070213c41ae80610dee062c1d881650a2605bc04083c5012a39749c78a3c81032ba4576808107fa1d7c72e435d9a920d7450442f982ca144c0b785c10af217442dc83d111060be41aa80610dee090c0ca864f0ca606fc1d48727077e425c63687ab0aae1fac1c4830f21c1194e1b48a2e8c9f06540e3928b10760c3471d8c690ebe155c71f864f20350be64418165268e133c52d89e107620d740308243166e0be403186210d69172e121806088c305142e586530cba1dc457d83c50762118232ecc331606156c0dc83b11a9214d442c46538ca61dc41aa806104860d9c59746538b9630cc2ad81650762194c5eb89270da61144151465398660f44072912f0022034c07a89e101720bdca3f81d109b64aca2e5c5cb0bbb0da452d45cb8ee20da452944f5a132063437b834f06a613d411e82470892035a04ac5b907ae02522d0c6d3163d11866a4853508c10ece1d9852b0021159607a80e48a6b27ec03043d38e3a415c39042958dda17349028185205905168698295211215940a290ff1601051684481450b960ec432981650a6a1cac1e88b0117aa16841e986d30c8114d63299089028a0ec42e581650ab61cac2b285b907a22c045ea8d490a120ef449380610f561ebc3d687db0da64eac40b8827108214d432086ad0a32177460a91c707f6133c26e8c23180a109c99245cba11205141e88b010bb60a566a48060828b05142e586530ab61cac84483d10b422f5414a8640828b172c0b2908907a2051421f86f91fee1cac62182db05c2277c00883a305ee02e49a68fd9148e355a329d0891861172e2e585648c83171c88f462b8aba4f622d0c9df17aa30540df83a909c202ec9914565a1a615922bbca1916691596844944a8abf02e44d744bb89762c020bec21302f91476030835d14b112662cb869c88df1dac3b4855528f10e8e0e383a2810b1354042408195da2bc45748165010111860dc910912322162220d0a723c5103e1348ef687a706e42dc81d51d7241521cdc3fd1b8d03a60748878870313dc436411580ca136408a40db8aee036a15acc2b00be2fb415a876f18590ad65f690d305470d5403041df88de47dc35d86c12782183c7f7840e818b19048d4407b849e3c6202fcaaf00be01ec9a28af5018a01ec0ef8015076e303415189d7056a01843c292190c550ad60628c0d03be0a8c4eb84e100be01ec1db8731031a0f4c2c086f708a2426459f866306a609fc377851d019a1f6493c839f0676169c2d0869f227211240428da716bd0a8e02f820308ee01ea0efc05f136a309a03dc05f00f6252c4a689b5002a309c542865280f70314606805f07a219743ab82a313ae2f2457a83cb136a309c32981df0f0a01ea0efcbc903c6426400983ad03bd0a8e32e875700be031460689b51792309c32986990d0e1ee43d6839b16d1017e557805f056a02cc1518a4c810b02ec2dd8469280e0212151c0c5181a0ad402f82a313ae1cc42e083b70ea21d3c3168015276606dc57a8c2d02f60e0460d93bd08822ffa151c3b704123e7a0e4c03508c1017e15a805f040217048d49163018a072435e84fe839321bc39d405f8abe0ad42e080c5181a017c24c8a2b15b22f04151817b277a275c5da856b00ca07243d34499949a017c15a80c50546005457a817b13ae303461683cb02ba2152151c5c10432306a02fcbc9149a157c0628c0d00be275c00a8c2d0e4e159202fc0c5181a0ad42e0805f002a0a8c24c8af48d7b080407a923c8d370eb434145658b76221457a455f837206fc56c42b5955e0ad452644bd876a004215ac2b5018a303425e885d13ae02ec1db8011019a05bc1da9488897b0ad41db84bd041a0fa225ec3b721790c5e9ad8500856b2abc5e48a4d097a0ad40628c0d062e248c29281fd13ae13844244317818a30342af83170aca1a6c1e380151735157e0628c0d21a616ec57a83ad0d0630b225ec2b514962f1c3638a4b018a30342dd8af3097a2e542af91c48b33165c2d4874e897b292c0628c0d21a630a424cca170f721eb41cd8010856b126425e8015056915962dd8317248e157e43387b8897b12643738a4a8933309c1e9d0d30ca50e6e0df93f883bf1984a4f8aa2818b11e424c80c51016309a062ca4d0daa03148db83711855031606286d509e62ffa062c1df018a080457a40c583be0314237839b08f2126457981c70e620edc2cc83d283bf0314237839b0daa16fc1048a9513ae14fc80e80d3149a05ec39888e7036e077c3dd90af1022057455740c58daa080457a86d50b7e03148ba84cf0af2) (ReplayFast.packedGroup 6 0x2d4470d476782623a8a3b2c7a91d451ce600882bd066a2d4472b47199be20af46fd470f823e033237dcf35057a3d12038c0710c35188e311803304a6013421c94512591072e312822100a64bac16e8035208e072c44746ef88b21b8217fc1050f220bfc3be85ec8dcf014c14086e68dab116436a46e7806a04b497745df8bbe273a1fdd3e70faa0fea30bc6310c2d1b8632282870ecd1b5609c85048d8f12d455546bd817a2a9235dc97f153e01944fa46b9806a4dd2358c5c126c91abe0b0856122d91a6601a91948c9f11a432743bf877e1a6441a8bf4877f2b9458183bf15b91a661e283cb175d1a1e30981ce8ce335446ba85151afd198e7038e01057a3842054c0a9091519760368bf2830306045a482a516ad196658b887300c1194e0008e10889701942b58807215e112a327c5cf101a1ee440c91c88c83000476045c39cae190415e82c30556171c70d85c32871190672b82bd05860aac70d94391c5e00fc5c980a31fea4d6228ec0350f450206040856f0b7a45448b48381026204ec28e45c3868a38ba2d6c8f9232d15de3e1822b008606b206bc69501ad15c61928dac8adb1b4c22889a68a672f841fe8be48a5f01b405c80bf138114a678f8dcf055e3db228ec8fd246e18bc820451990c60e7226bc01320c912e66a3917288c3120c7df41958a160652226d31923e50e0e37b86df0705112e8c38810889308041f544478bf62642218c2671ce10bb61098e8682430484176442d9a5a03ec6f842a381720a8a11bc643046e1f54357441f877a027c5a3828a883b16e42dd8c0c882b52dc1b5d0690dfe0182036c36b00d9103681788a087f7190c35843e589aa501a1d1c73707450ef608c8570813716e404d43bb805a21f2002c04100090ec601a841e873f15fc226439d8dbe52a2114c5c504510e262b6880e861f12e43a642f98ba6400214fc63d232506567ef8414829712d44704081a296052a036c08100da0ad40ca9151099e45a42b7830f05f207ec14f806d00c22c041c48c1507621ae21c4c19500da2a541c4430f80da06548b482f9040a277a14fc08100da0ad40ca85bd061e0a7c0ca85bd0ade01b41e885e322d20e0454a84cf1602082c1cf8389873a308a1bfc18d0dfe10c214fc195053e16f4187d0cd05f301b4331429f876201b417c8ce7032a0eec1e8916904160e7c580818d186e01b40ca856f0e6240bc39c81b907a20f144ac895b182a02642918c230f560dfc818860f0b661aec14f80d305de0bac11e830c85f30ec4869806d032a0eec1e89169041616f461b806d032a0e7c58081b90b9e193c60a8bd50b760264291872718461eac3d893bd20621fac43b879d180a4a3c83a838901a614cc29b830f0fea1d8c23386ad099a1544986857705f22cd21ddc1950b7a51d41d8806d21a630dc0368c15160229642dd947702ba29621cfc65913bd0c562e9870108590a8e087889b03a1065603683d1032a51ba14cc3f707f20c520cac06d01020ad44ac84d7269d02562e2829880db01b40ca8095073e0a8a1c1d063267201142bc838287671b7c228439f8dbe114436f86f70af20f448319339008a0e0e8b491510e32082c27b915686a308f41474097810e21aa04ac1950af201b40409347099e0e7c37b83512302275c57a81b90762434c61683b3012a2f24393838318362a5460685230f560d9c3f58096870730b45e4872701aa0e0c3f68367012f0e2404b8b28812b0f4404a43b387a20ef41e2809517990e7e0ca806d01020e7c8c089d715ea01841d89347099e15e435c8c0d152a306c2068b68873f02041a8c36914990cae7638e7306563ac20cac081054650c41e88671184d044e1cc924f073d025e187930c80db02040368097022643fc0184113822642244eb90ff268e15e42eb85290dee0654121816f185a2f241df8a4d165205740318c6d089633da089c9d7268e133c87f801105ee02e415190e501a6044c3cc87ad0766057452641bd8fd6448204bc081012e1dc41aa81bd184e1b7c59e41bd80620da45254145838e52fc8f5409780da02040a281bd0dbe025c0188351167a16d46778159285a2f5c84b83bb0f561ec43d687eb102a210441c91cd07f6301c0da94330b1a112460b4351837a025c61941bd87a242241f28c28828b01b404084f513ae42240a28c2907a20d445cd9077037a084a1a8d08906b229440dec56501ca2dac60f80d305ee2112036c88300d905360ff916880db01b4040814d037a1dc41aa91cd07ea175c52981890a6207dc83f835110b60d9c47141bd810201b40a68199006105363b88c2680db220c0de808107a242240a6841d0b8a1b7c27a803103ee01b42d6911e883b0f441f2414d8bae30a436f814d0a621144230414d99de473402286df0b8a15cc2858a5724f60d640a68ba10dee1c643708447083913d636f85c50a16175c0e3873100f21d2c346841286a30d44990885a8753131c03941bd810206f423c85d707a242240a288630b861b7ca19890300f219042d683a9097707dc03643a98e5e33bc36f85730a1649ec9fd814d224a42b48b5871880f3175c0e3873100f107867528678828b055461440dd81764822040c1e109ea02042dc80dd0d0e15ec87f94ad0bba133c32e864f17aa2c044ef83a902ca44243d587af20625074413851920e9037627a85c128ea078427a80810a3a)) (q (ReplayFast.packedGroup 6 0x1e942354623802220143ea80cd08f2207c026886d02061f4c8fd82db0fe2128402083430efa08cc3119429077521b6250899490d7335c3a64071819a11e41de91fb04c2207c020807090cf1164a3e4139827604e412946fd8d2a1c842be809288fb1eec25086d50dfa11f4a5148659646265406a8ac08fef1fdc64346b185b20b5c358831690bf04ac01a935c90b738bc70d82b11cad214e4298d3884a73a1c68182531ce1215e4a989370ee22572250c4a1294a094468a47ff9e8e3c7c1298d3e8e67422c399443b904a1df421d861b0ffe215c3898664901b3f3c5114071904a1f543be88350c7e10ec03847bb8f7620341288f1a90ab37ac1298dec90a73c641298f40909f3c7c1588f6c908f34e467180ff19d9061e3898186908b348469e8d3f19da34d4340875f009e08da40cc8191a29188e7e88f1d0c4634f23bec77d1f81143e7e58f69056e372a23ec47d1f8211f42874837901a209241ac6130c323c72412c7bf1f9509567388e8704aa3afa086c12f0219207e68a8d3d10330ac4694480f864a0cd4721480d84be1eea403c12f0c81201635b8fc68ffb1ff478d82751a291ff6134826b1a751fc67b18f1505623ee23d9c47d1f8e1ecc6e6450f88fe3732130c2610a1d1fbe6fd8d4f059237aa3f3cf151f720b246e247df8f523d12071d36f01c6092a3eac6931e891efe78d82b11ed109863df825504c234523e9cdfb0f8737ac1588dee8f7f3c6c69d82531e851eee7a1826b1db91ece23f8fc08f5336641648edc8f4f366407f8dec88fb4ee4240847d1b8d1e467a08d21020637b23becf1705623d9235bcf6705623c62349cedd05623cc228fc2df1e6a3cbc28f44fd8ade13f22c5c20f1d4511261298d2c885b10b46d74349820637c2025c78f00961d342c586b70b821d4434984490dba15e4468834888931adc2e087510e561cc4392804b0d5a2a5c55c8391156e1ba44da89f5089229a41e592170ec51ade2c5874d0f221b7c55786d70dba2acc46886d30f1e1df49b286b70b8e2aac55284d3266a50ac4fa477d95662ae43b8877c8f3305d42718a9e8f2b4b7c539478d91a61dc446045578356068c2ab458b80961d342c5878d0a922e4c122458b933a012c322874d0f1e3fc43c885c1277a162a3c8d2e9002a0e423c7c21d044215223c6c64511a21a5a3c3ca7b14e61dcc53b47859d823aec23e8ebc8db310242a4469784421a5c1c642678db23502060c1070181093e133824f04b63c6a133cedd04ce3d0a3b4cf4108fa3cfa086c6410021041e08681071b9118ee3b48d39020a33b21bbcedd1bd63c6c2228f2080971e147c68377009616fc3a8872b15721d7c7c1404b86ee11e43c28f8b1f1a1a04025821d0f0e1c1446885c70e9a1b7436b87510e1e1cbc892824d23b618ec7c486130cbe46445a2478786ee2adc3c38ab286ef1e147c58aa506ee012c3a686df23b23e142418b931b5d1aee3b891e515711a7649c895f0ee22552336c03926150dde3c2804b07222adc34e8ab30b8226d43a889f50e5a1cbc336837714f119b6468821d07de1c4c1048f890cda0a1c35d8d2c8d3b1e147c58ab711a22a94025821d0eda2ae4395874d0ed64d9431a90c90b2e171434e91d9068a3e142418dae8f1710ec7c2470f8b8e1d3438787508f13171c93a47678ee21d9a3c3c76d0ecf2ae438cc5c726c91c3e2d48cd727b91b1e5f28bed17c22db45f846b18b2e16a43a846a39cae356c2418e5287232a741c88ab68caf1daca374643a71651ba30fcce31a7a120c69b40c199c6042c060458b80e649d2080c10119c603f467641018202041c6a7436386c62ada248d017215a1c8429f8656811f023c049858110c90e463b9876f15661ac455c427384e609647a142fd93b2277c3b689e085e7043475e406f84e209bc69d404b85e6012c037839507b10bce179804b80de3bdc02582691a5901be02583d900220bf403786fb049e0e44179c3d9006a114c2a4406f8096004417e806f05e6190c1ec854905ba1e540968491282a162c5558deb096a3c62037c3d900ba0bcc321854900de04a4738824f0b16124437d458b84ce0af47e5449187b204a49758d3107d64dbc3af8bf4872304a4738426584ca34541398f1a84cb099c1328d3a85fb012c17e826f1a290bf6131804a85f7162c132824f1a41012e02587851f1a34b424883911f0e0bf417d439187b20e442a4449187b200d42a49289072b04a475142fd877a0f62067c2fd1e7901be0089289006a345415e8d3c80970f6402580cf0f0a3e1c7c6806f1d46046c17dcdf1282a1b1a037c4791dee3e2c7c6868100de0e547c586810a920b7417d8f34872b3e347c38df102061c64a0a92f6819f1e141ec87670a920f643c28ef70146465c19a8e3880df187c35183948097012c02e829314f1012e2a483d901461c3c06783d90e1e012c008804d0c864f9c3e9878d0f0e3f1c78e810d005601bc219843909223f023c3c0110d020bea025c3d90e1e1524051804b019f3e1c7c580cf154a010423e8f8480970f642a480a300221bec16e80cf0082012a3c2c3e10efb0f9c54e4769821a04046fb476582363a1a39cc11b07dd190e7e882bd1e3d0bee32192dd05f634c2387c0050e1e1d94025c54901461ce478b8deb005a012a37dc6fb1db901ae89289448097012c08083e106021f943c5806b033a) (ReplayFast.packedGroup 6 0xe8402582b5016201b40e7804d975e06fc0ec402f8da6012c07c80b100da1e545f2855b009a133c09884ef17d2480c20084031d8239c475182bd005d013605888c9009a046c3c2404d8ab610cc07c918517d2134c83e92031a723c6402682bd042908dea37872b0ea2171c038804b0b8a0ad4119c06d0f2a2f943aa8714833b1c4c7e584611b95061e0328d02829701c4148813881170d247c3407182720c140a580711e863d1409c824d030e366411980f900221ea41418d210e9a489c714819d0116452c79f4233830e052c0388f4302721d3474387130426073c7eb86f30dea1a7442b86dd0dbe44943a885c70e1247fc2828252830f01c41b2814b00e204e474382130e9a2e4c76e828f034a0cd4714407182720c1c09c830500e20b4c0c341cf8cba0e420c3c2330f2a1c5403882d50022061c6e680b907221aec54e4187827201c416a8233029609340c38613039e0a0c1dd41cf8e2a04e41268845009a098c0e7821108de51b20c3cdf9009e061a119c071029604e412682d50146114c5a3803505a6211402683211f96061e7e682371f6d01c609c83050272052c0388fcb1d821c4c1088fb907ae0d0c2e58bf280e304e403888c70506052c1268011030e013411941878022143c389868680e3061c0a5809f168e01c40084187829604e40c38dfb060a09347b58fcb0c7e40cc3e687fb06820a0c69e80cd08f2186c7e081471f8e040c38a43419f96013c190c8350bb5061e09c8305029604e421c8283030e013432c8283030e033401f80c70142029400e8a47043a37e46688ccf0e2a040c75f8fc50426084424d80e5133e16bc030834106423e7221cc14b087204e232cc6130bb709340e780cd0e3251b221cc5db0c26093400884390f85176e41280108873013c43d43bb80221fbc027883510f508ce67182b71a51061e69d818719d9052e09c8285029608cc00887df06cb04bc743423386ca0eec1698139050a052c11943658272052c14280110fbe0d943ea43bb8272052c1dd82d51e8e3cf41eb875f17ea3a1c237821087770a14119cf450d2600420a5c01102720c1c09c82850466231c0a58dcd051234f416982850fde03ec1828285118e0b5445587e707ae0d0c3af89a726de2722119c0110272052c1428f1d04661a1401e83351cad08ce0a58233058f04bc760423382720c140a58139051234f4142824d04663f447608fb904220f5c3af846f17e9052e0a5801084c735c407d8de4835306a46e480fb1bed06a608481031a9d052e09c814b050a231c16a82850512098c026824d115608dc3f3414b82720a24142814b0d0a00f40d482db05a60a14126804d0fe208dc1dd41a985a6207a0a5c14b026604e41448285049a06a4163830504670b5452387f107ae0d0c119865900c21c142ed86a50e990b1e09c824d050a0a240a5813303520bbc0519197009a0b1c1ddcf1f066a3962163c2371ca20cd478a41a99a2a207c0519197066a33d20a5c13905120a14126814b009a0b1c3428041007a0b4c402877d10b610e41dd929303510b1e09c824d050a0a240a587eb05aa20143e98103060a0b1c09787148fd704e412682850512052c026824d0fd63f2411b8fb48fd7013412687eb1bfa08dc6f947eb82060c14183871592fe01b44e2414b9a72207c16a8d3f0d02052c1698cec84c734541648ce2827304e4131871510f11f5e597806d162e1d3435986df23ca1b4c02f8b3702ca4574411882b0fd61ed42848ac10fae07f442e90811626448403047d7965e01b458b805f0ab616d43eb85c70676249c589487d80724d9a0c3c613030d21b665d8cb910d921ee38981ce90f3098c09c804b00da1c5e2fe8b1680573cd47a286fb00563b7238ac04b00da2c5c597874d0dbe1b4c59483ef02ca156c38a81fd20aa06e4560471580961d3436986df165e16d438a80b10fae1c3c1ec47158e9a1b7c369878716510c0e9c59468846f1a043af8236805700ac181454582523b02047c7150e2e023a12dc2511ded023e898808e84b3151412d82591a7511ae0948e8684df3cd41378d2084c7098c23588791a4204e479a827126063d0a43cc13908d609bc79a446b84c604e4235825690db155c751425784ae09746964263827221b479a82631db921b609c825104ae3bda224c2fb08923bda235c03926ce1d3209cc46b002a04e2235c40908d6231c09c80110fbe0b5418488ab0fce1d7c4364873899a140a436cb3713c22ae405c82511b1116762ce916a90cf3054609876d182d219673882511d0d04e62048138895701b44fa447d982e2f943b88c1284a71ecc432413b8276094a09cc46b061a1e9423e85c70ea216a409c84aa88fb11f4432c261154920de321825508e509860368be484ab098409a82548247048c250446b906e0c24235883706cb03342e3833b06c920de186812f0256188c43582528f4b2c5c0368a7888d70434235479597e201b4559478794f22cbc0b285b90ab60744806851a8c4716b4844847388e61e1a2d6c79508e701b458b446b90d60044066830d08d611cc01a85e1018e1f4c050947d1ede219c5b784e70f762192239c011103e1f5418683d109421fc42fe8705046701341a182330fa21fa41bc8199033a16b442d446b802203341868623006a178406387d328fa3dbca0f813f08d620dc432446b8c4600d406380cd08e6)))) (q (q (q (ReplayFast.packedGroup 6 0x3c7c7b6812b11ea373a015c005061a00b4008802b009648e409d404da1124e2a025c8530256369a016c625282e4e8c97e402b896a2fa2002c00507ce00b4002804b00da00ac5f8806b0206013437980cf04f610ac3a6908b1fae1c843698a390ae62fb40af863711da1b1c57280e927e9033e035804d0de6001401580cf048a0b7c3b540cf90d6040a026c10300d60014025806d0056073c3a686b30e561d442e385c523b22f9415a9029019e09ec0ce806d01620d141d0804c819f040c3a6802b000a335c0678244820700142a4806b00560b7c8f2802b000a1524067c2df010d01ae002804b00da2fc4016802b28de1d3436f86d317da05948ae882b0f6a1424572806b27fa091416f80cf049a09ec13c8531147205bca158e391cae396467a8d5b1caa170c240843d053d033e002804b00da2fc4a37874d0dbe2fb40b286d322ba20ac3da806b27fa1c3c9c4903d0d4611f2035d3fd07b100b600283e7000a012c081802d07b21d3431a806d0056087c49c90ca805b00141f38005005a00ac067827b04f2040c025806d138a01ac379842b1fae2f841098187147101ae002802b019e012c036874d0c6a24e401f8103021a1944058821f039e01ac9aa93630569033e0868005019e00aa081c00500960f9c03689c500da2fc4081946e821b04e4002804b00da04344e2402d805a001401582df0db101be0378f8904ea34b2016c86b005a04e600283e6825b099477b8d2d04da3e22086c06d17e2021c8f281038e9a094c36f847d01471d545f6402d800a012c0368939162e1524051802b043e00b43fe944d191e014c01a913d0346365c1088023035614440ab939f06260a5c84c8656805b0014025806d127200ac325821f005a0332067c2df0a91022e31d808b1a59001601582d10009023e0d4884680e3192c4d44005800a00ac46382770811001600282c700560b640668479002200147b5802b1fa201c4126827f04ee09f47e58d3d0c7a20d4389843b0cbe051c02088511f8e1a144198ff31bf501c6435802b043e001c16b829901c600147e88fb90ebe3c740388fcb04d62cda038c02b05ae087c14c80cd0c9600b2017c08f08a100b62e3883c800b00ac16c810d0056001413b886a800b00ac002802f043e0044066884f00e2207c919805304fa217c1de91f705321f0c09f80e3005901c600887bf0022213c34080cd08f20b5c3f880710f8a051c430877d109a186a017c02b05b200ba02cc0591a0500be01582d7005d021e3c1946e805f0434015808704fa09dc00880cd0c822064108807108de00ba064d0990d2a092a043c10d061901664858ebe805f1e54a3786b104a61d9c54e40058056087c16b827f260a00bc16c8299000a48cc095805310be1b9c09f80e31ffa00443e1884f005b212c3f84005802200bc982802b04fe207c02c8807260a213c34087f705ae1f0c1e8827f019a11e403880050fe21df43af861d005a021a02cca790fae0c0a016c02d0c9609a46428ee9013a019c20387f920861fcc419829d0bde0dec1c284b101aa3c1c28183cf052e115c19e8058810f08dc8f289e080e3213c3e186b7282a040c97b4007800e1e7a017c02f05b200aa017c02b05ae0a6413f864b043e190c4ce9125071a12643a8402b80e20f9c0158705005e3d140388f350272093404383d91b320b0c0648f43019e184c09640c9805e021c6cc807107b200ac7a2804b00da1e3c09c867304c608545f24087805600bc7a28071009601b409c824d0192052c3ca828d03ae021c12991e883af11ac041414b8296032601780710272032414386fb00210326017813900e2012c015878f051600fc119809f0eca02c438a81d7019108ce09c8071009600ac0178f45051601b449c866f0cd61e3c12680870f120d12096c7e50fc61f8441786650cbe10cc10a85ec805700ac03883e6810f3cd479882ab1bda1de414d402b810e00ac0178f4500e2012c036813928de1cac3a687510b8e17145f282b50c663cfc3b48533025a0224176402b8056021a10ac4790906412c79f402b805e3484038804b00da04e4126946f0e561d442e282150b8e0ad401580f9046500be03883e7005d0406080842c846f1c6417e408381462d1a017c071009604e401783d9010e08dc3ca82530e9a1e540368be50dbe2fb48ec81650eaa1a8c38a808302dd08de017808700e2012c3c78139046e0a44131c06d127219ac337878884a7094c3a64237805e021c03881390522012c0368be507b209143c7866b0ce6412c3d9861f09f612c4025806d12721d3436f8697071a2fb433f85331f0a0fec7e1408780e20f64025946f0e561d442e385c523b201b45f287b3099e1e5415a874d0da623b4a37872b0ea217140b282b4805f08dc0178071009601b409c824d12721e541318087023204b4094839517c215146f28ebd27ea13745f282ff282e1904360869684c701c4025802f0f2a1d3406682538da601b436f85c70ea22fb4398855b124e2eba11bc02f00e204e414582910cde48920ebc7950b6a01b449c866b0cde19cc5f0871110821eb40eb81bf175e4064873402f80e2012c036946f0e561d343a885c70b8a18cc11b802f025a04a43c28be4805f01c409c8291046e01c4a37872b0ea2171415a85c70e9a18cc2cb8139049a40fc7f8802f042b1acc39587510b8e0d142e2874d2052) (ReplayFast.packedGroup 6 0x13c0498fd711620472027c57d283e061c39040339dae36646c48dcb1b42353c6e38117009e18fc1a18619013a40cc1f880330f361f343e890af0ff61dec3f4840b080e056c1bc8179102103ee0d591bb08f2125c09a80fd033a03ec6f688991be9067669482af1a2904d66cc8dcb19c622646e34055800a012c085802b0d164a6c3dd8995035204d43bf8055080a507c7eb81878dea1b1209ac02b000a04d40d591ba826b11e4251849d1f7a34e4125879080ab3dbc01a80cb0946127402a41218216001494d830d04aa16b2085c00500561a2c312864521221b14a0f91ba80970014015804b00d70f9ca37404ba8de0c24a34934b05fa0b6c03587bb0c2e44dc07e825f009637b207ecd3b01f637e2035d3070f75010603580fd0081041e086809fa602027a07fcb4d246e043407f82b902161c3430a851f1be10156049913d0afa015422d4027813e3cd46d78f89004e34b2082cfb51b8a11fc7d940ff821a041c5a640cf87ee0fe41d4406b820a353a020cdf101fe3e1a015c78300820f9c035800500561a44110946f0d3a033a085c2bb06ed04166d781051b91041e08382b8808304840858305008104860858305021600ac00282d3053201ac3488221019e0f443dd8716821700ac00282d3053201ac348822128de033e0d580ce820f36642228d4e819f124438d406b8056001403580cf07ce1894a3781090cd64a6a067d49f00d704841f38121061200ac0838121000a0b4c14c87dd0c4a1a443e78289044201ac06782370c1e19a40498581073a0fa488c81a30952168c2ce40cf80560014083828905a61a443e7806b282a51a417e819d2946033c0c3875f186503f608580fd1bed0486a378107000a189401581090cd619a437a86490b5a04d4090883b10da024a09ad46f000a00ac31281090cd616b40838135061904e666a8ccd2906316a090c121027104ee597942b1421041e08383e7020e040c14585ac82131a4411086ab046e1a747f74107820e0014312802b0d22088416987cf053208dc30791db0cd21924084813b091a1334184850282770014015830905a6505425081a9132a332c7e48df71f6a023c3af9047092a2c949a18cd2821300ac11080050d22041c11b82d30532476c18685ad005a1ffc08494830276214a084c85519d9041e0838103051651a2083d46f060a1284a34403f807e04247c381071a710426084810b1a5900fe6d7810719c500ae0158005007e00e4837403f807e093c112830505210896127802b050a198401f411d91d242b201fc253005600fc112803902390896129803f23ca089404f82910b5909360608232813f09641318f34807f0894174825323ca00140158631043a0044981823704ae0934339866b013e03e401f80eb00e60e747f791d909f611f4132826907c2096a134cf8508fe3e1a132c4fb1b8e37245fb87ca807f087401f811f070e3fbc8bb409f813e0874119869d01823fbc282409f807e027a12bc22504a6479412b85ac844b094c8f28225060e093a112c2530056093c142908b0e36001400886170c620874112927308da452c007837309221a9c3478505098a409c68c8dc91f8a3d047de8899017a08ca04fc21d013e032c24e83871fdd098e12c8262826f04dc1f7426384e63482129c25305cd096e18087e50f020fcc154844284af095c13740c1818234b46d781091f0d094e1278305010d093e0158041a5360012015c24f0082165401582e902320a2a128c38b0021093e020802b05d2107c2ca404180560c1c0204245846e04fa020c783005600441828041039314a40e7875f07ae2fd2020c02b060a51bc1778005013e091424e85010a0a51c406584c10ce601040e4424585de00ac122802b077a0a3a125c8991f8909161c3830528de08dc1228004805300a41598c4c846750bc4ec40d1862e08cc2cb85a901a10916335813e846f1b5c18742338d561a3c18b4147938a277c3b989d8827f3e9c7f780cc8057051c09f859500561ce41744147827e051c4ca8595000a00440668595093a0a9c59784e3258647dc58c4215990a32e41528028835718b4875413f80560c240d5813f042906ae0d582158056004429481470bfa47940e7875f166d075e78d8dcb055e3da20e7cf151ec60abc6e241ab800a073c0eb8147005617f40d487051f8a06ac69c8f411f92184448341d7800a18940d581cf893a52020d5c3870056051c2fe870507a247940d48d391f6a3d0478c8fc925ba1d7c1a187d1166623ac3f4839d066e0de4a158b2c83532cbc56589952586138ca0f8b18828f0b9c0a384a1026b04d443241478f7600ac0a384a123ca1c141e8819d019e1d7c619875f13c21dd444088330bde12c426d92d92945051e3dd8005028e4e2c25093870cf600447ea85291b4e47dc17e818718661d7c0cecf3d04a23c520c3c4db25ce30920abd25514b1052e80b8646828f128409fc5e105dd04e6a3d8e70805700ac2d691e508e500ae015859505d2040c08c81239076096c79a407b9f0e01ec7a0410d849e3cd47978f888207112417d8f348057188c015812306190136026879481d3405c8c1404d89c211f2015c623005637b41288dea80571eec026802a80d718942a5806a809b1e540368771009a2ae2015c02b0f75033e7a382511e3d01ae36a8459091a21ca025c6e51b3100ae186802b0ffe)) (q (ReplayFast.packedGroup 6 0x8cc03d80e90116171ca3840b1804e09fc1f34097812e34b2037c08b00b312740684041811600ce24e8504805b00cc037812f0256001402093070612188c02c8005006601bc184802705b21e0c099812f008200b475e8ec329063792037c005008200cc983806f00e3175401380150e56494403881ef26de47943b584730c8615040968053273d01c63958015004e00143458055211241a44ce84730dfe4bcc096406f804e0104019806f000a4c1c33080ce80df001410f864b0c4a01c411b806f053202c4307406f8c4a192c345806f0d89033e2d6812d072a04a42188ebe80df194410f934b019e4242019c0330f0601ba07ecbf500da2ae2037c06f00660104013800501fa041ca374109843e192c33c857d00f5041e0d582d1002208b40e440fd861201ba07dcc871766329a037c0330f060f9c02085ad28de00cc14c8027043e00140d580fb0e3601bc3a1873d10fa16546478691009642b434a87210a76150c0088723169a463c138858a81f706ac14c821f0c9619e42be807b0d222dcc2ca403380660b640134033804e010400283e705be165431886510d16087c02a803328de033c84880f78d3a012a067c4ef230a15f40678597029501061838040813f067467140979a520a9468a404d83561102020c041009a1e0a02ac651043e1b0c4a0404d808201340138651000a1a2c10f823d0d86250401990890c5a2674231880c809b0054020c005009a1a3c34885f5004e0f9ca3782410082027c939821f053208dc7f78011073a108402a84c9054e025c07d405587ce0134013804100220014120809f24e61a4402a404d804e090402083e728de08dc14c821f0099027ea37809f0b2a06ac084409f843e0a6411b8fef0c6209ec13c860f02821a3c8a5809e81631a44175409f86e6422c99e404da02e266a020c3e70d3a009c12080050d161b1410f82df008216541f3946f046e004480b860f0b320134263805582620e2a026c53f0aa22682025d0170e35010613d86310482087c34583e728de1c6c3a1809e8057010422c8100804f01340258055061a0014015802700960134395805501ee02c441b40f78d1635bc8344055809a012c00280b10c860154239404d8056013416d80050056009c02680f701fa033c39581070d7e41a4085c6f9027d041e183804c81fb04cc24e80fc82072fcc0368ab681ef0134013872b009600ac00286c30d7e422418382db05aa051c834803300221bfc37c81cf01ee369c3d383d7068650445c140f780e614047f782231b760cfc482404d81ee0014013802b24e6040c844804d083d040e0818027000a00ac35482e50d8601cc11090ca8207001407b9273051a00ac84d800481ff0d6c5f940fd8d86140207dcbf71806304c2688c2081ef00ac01386c30d7e001434580330b2a08841708941133a18b407f801081634224013404f948e0732026c28d0516191433a404b802a009a019c68b043a18c44a04027809600cc013804d01f60a42026c04d00960f9a026c0f7000a00ac322802700661894025804d050e02c2026c0f7000a00ac027868b0c8a1b140758027006619cc02581410f9213ac114804d0de21b5c8888795020601b407e4103893e1b1a07ec771157103de002802b009e1a2c322804b0066009c07b8129050e0014312801102120e2a07bc7c9046e0132027c04b07ce013a060c60f215a1b5c888820c809f012c0198027000a00ac345823301ee0b840278595043a18c4060805100720a1c38d8743013e19343908fd7095d030634580c1098649643628503092e19142be842881ef012c119804f020200cc0138005005606ac07b80fb82920a3207bc6450ce61b84058c1090b2901ee80b80f6809f00ac00280270066012c03d868b046e0134306804e80f749cc146404f806608dc002802700561a2c42b91da809700ac16d8033004e00ac1828307009601ec008823305aa001434581ab0e3646ec3a1804f0162087430b809f011e1b0428140b1800a06ac119868b039e0f5ca0c8da70a061b0442b809f8d3a03a203dc027060a00cc11b802b000a1a2c42b804d8d3a476a025c02700660c1c015804b000a49cc183868b03560a3c84591bb006a125424e804f098e1b143268fd70f45012e11b80050c8a426c24e80cf027d00fe07d8722806701aca378305004f03f40138033005600142d6804b0c62027c00293070d16191436280eb098608cc981803e809716b4345810d0c8a1b140758122804f001494d81030b5a0134019802700ba012c09b8143165e080c0fe8a1114f22b042b3815d0e0d012e08185ad009a00cc22a4027809600140d581030b5a012c03d804d01f200cc0158005002246ec23c80b1099e127424b813d169a4734101805f026a009c15d8edd1bd6111409d4027804e1e2c69640b18b5a00140a084a3239a017c058871b0da61e1a081c07b00660154002404d809a03f601983e681f749fc2d7409d800a0404045849d237e21d4210407b800a00ac34586450d8a42447ff909a809b00cc00285ad009a01560868631020d0136119803300560014026930702021bbc020404d800a00ac34586450d8a42447ff82330b5a00cc0818761009a01ea019c02b05b6048418480050056012c08581210d164a6c3dd899500aa004416a81a91b4e03ec02e81cf07a20bc438281ab237611e424b80330172) (ReplayFast.packedGroup 6 0x6340c180d706a502c605880c101a2009c27985bf28ea202c2bd8a950bc6133c036872b0e2a2f845f480db01aa339c067806081b71c545f08be9082a2eba068c0b10182009c2bd8a9500e616fc866880b28ea0e941dc872b00da235c4c48b4f01724d8c2068ae28163030427985bf004e51d440590cd0af62a5405881b900da1c142f184cf0ba20e9438a8bf517c22fa4374856901aa162406c817700c2027c95388030f2e1eac15a90f7162e0ee4285806d0e622d3c023902f05464e6417892208183009c40580c11539033e21285690b9e061437583dd1035032637f837f0b4a41a2060c5bf004e15ec54a90cd101651d427980290e561c545348a9f15560dac2b480d50781009e0139245070208242bc80c1019227dc0368a3a8193030401383810af249140ff820909ee45441d280c900da0ad44f48a02819327d4060c02706e20e042bc92450412040a058c06d15c9023e06a809f0f2e0452013c5bf004e15e42f38013011d027e8e0875f2839023e047809d895628e2047c5bf004e15e42f3820b00e20e940368579152a13cc38a8be117d205741dc892321ca004406980b901b501c61b48a9c804f009c52c802712de01c404b808b011e01c204bc01322d1023e02f83a501072c340084027811601c42df84f306e2004c00885e922d205bc0ae89df0172354424e851d0ca633c40418027132e0c14331408b93ea0dc455b4087831e06c2038c07100f701b40254071953a27d41ba810280df15840af819e80d724b403688c480d32b8c0368a6480b726cc036897880af2624036897280ab26fc036897a809b0f2c6b9404b947201061b88bf2806b2b8c1e58baa8067063c076402f88221172016c0ad128d00ae03680298ede2ae2013c02700c6019c51f4027939a01a44b84005804e00a416b8005004e00a401582e305ba0f9c0168595010e046435c821f11e600d496b8033031a00bc84c403382321ae434a93e0800b012c013804100560014019930707ce00a4171936f0b5a0b74008883b081e025a025c005005600cc983802700520b7408d8250808300140158033260e009c01483e700ae087c9f092ed0be6180409690cb0b5900ce013802905ba1654016c005253600ae0148027043e001416e82e3048200b4015828104f216541f392d7006a23cc04391e50e361a7436b873d0e863fbc8ca402b8052009c17183e7010e009c01482e323ca0f9c01682dd000a00ac14985950ce600cc119838700820f54a0c8d3905e63e1a020c029004e0b742ca8005035600b412080410c0604fa020c241043e03a480b90ad0182166c87a911107b500ae013827b0e3600a417191e507ce00b4120821f000a1a7436f92730dae3fbc015824c805b009c01482dd008203ac039821f000a00b48658631270500b6013802905ba0104016806a8083046413c8594805b009c01482e323ca0f9c075807301ce090411e82dd043e00140d59125005a0a4c38d804b24e61b5c3538113229611f41df837309f60412016c0e701d608f416e83930ce6165408f811b07aa01845f88bf515ca4fd41e68fb48057106c8df40298056009c014827d008200b41864029800a00ac0148041004e0b6414c802d0f060c34a378241048900a6020802700560b64014802d000a1e0ca378233011e0c3416c8299043e090402586a701a10106013802b05b20a64014802d060a0104026802710be48cc2bf8005043e0334251849d08b6195402d8fef21c21b2c187404d804e00ac16c821f060a0a64020805301c6001430b801105a200a40eb81cf0a521d7c59b8713186e1d7c1e887050eea220411388331dd21a243e2404180560c14014800500824c1c02687fd0bf90136002802b060a010498380290ffa01040158305004e0b6414c8029005a087c00281a9019a1aa435384a3093a42b422f8d391fae2a3a020c01500560044182802705b20b4401480052536027c0eb81cf0a521d7c13a8b36805700a4002804100aa4c1c01583e708e601340964055805a00ac1f3814702020104026c00528de12940384041804e010413c8241005600b400283e728de01342ca80550532042c3b54055a8de1a2c02a85390bee04fa026c2df0f050106015802d000a0f9ca3781470116040424e85010d860342015c027005a00a4020802b00a60134064913c809b0014013802d0052010401584a5009a0a642ca8691043e06ac02590ad0df9013602982df25e2426489e866d0b29010601480270056422c38d8005035609e4120802d043e0f9c0208299009a012c89287430dae3fbc3488475002203442ca8139042a1a62020c1ab043e1a2c02a80f680570f9c014802d211202741194029808200b4015830d0056004401382d905320014020864b160e0b44312802d043e08dc2048fef01a201bc2a592eb080a1bdc1f48da701f600a42ab81a906da154a037c02700560b643258041000a189433c802d043e0a6458382371fde03447fe840900220b44066808f1b4e01662ef89d88057001402080270c962c1c3128679005a087c1f3806f05321104119802b00b2022c0e582ea80df192c58386250d16015434e8108808302c4013828104fe00b4002807b0082051c037810080830a64013828104fe0014312864b005a087c339844104660104080407b8162009c140827f000a1894325802d043e1a2c02a869d28de))) (q (q (ReplayFast.packedGroup 6 0x1b45f3815522c22f7a028c5d9004a0dec08540438b0207dc0c491d1035e01f401c8077038612ea01cc02107ea199a012c015004a0c14a2e80d6804b009408a80d703f206242eb8b6f031e07cc69785a70086014402e83ed05ae5194385803927a90176090867a8087035c0fc818903e6063c01285d9036606b480985750cf605cc02183ed05ae1c2ca34402581ae049402e904f02b200940fc81890b6a2dbc0f981b701a60fa41f683a505e207543d8879d0c42043a012c5d9004a047c17e412182e21c0c1cf411f9002035a012c02501ad045606b81f9031207cc0c7934507da0b5c1af40d781ae248c08f40d78242176406b811502f904862ec811528de047c491811f0bb2035c08a821300da41dc1198baf109250641b681e70b59047e04e8115802a045449185d9023604542ec811f02420014091c3ad034104862ec8013031e0db40d89468823f176429280130231045608a811d8bb2046e1db8119897a001208bc3b50a55045600a81150062055a08aca2f02ae17641d6800500be004c2928a5b022710d4030410d876a001206bc4b701ae12dc03685d920122ebc085c3ad07720012027c0a1009d04262de84fc820f0cbc4074081804e0202082c6f104cd040627381de81ff1bd488740fb84fa0ec207bc6730e6503b611a806081d72334036893481d3106424580de81cf0b5c97c40e38f5a32ba06cce3d1f2a14547cc40d18ab64b82064c22304420e8c48940698cf65132013c069002a009a034c027211201a2058c0ff00c101ae0dc91091a8a16ca034c02700af434c030835b0205015626a8aaa805305ec2b581b90b76173423484251062164c3ae87c1248d009e01384d7005100ae0dc84b8804f00ac013803580da2fd2013c029268e133c2e0802b004e02c4064805528ea13c413080350706035a01ac5bb00da0e9402b806b146e01a401a944880d716ec03680d915ca06e44bb8a350d062ea202bc5bb00da0e943988b4f017e038c5f64055819202c40149065004e082c02a844d0dbe111a02ac029005602c4064806b074a034402b89d700aa06e44c040d1805200ac05880c900d601b405d8ae517c20ab45f6406ba0ca082c0368027074a01ac5708bdb089a06e4606910926561eac369903108a248145c040c9816200ac01485c109f21c541d28027268e01b40648260816300a401590ff01a200c405890ff1106009c03683a5169e14bc5f6806d01b207ac5f040e380da03640f581d1146a2f743d787b108d2209c40a835c81a300ac01490ff01a2035e0368923147103460f3806d14720db458b40b1804e0982015ca9d005200ac8c0836913e9025e1fe81611abd00ae55c8a9d0e2a00ac4fa80290e0a0342015c02900560ee483281990416009c27a80cd002205bc55780bd05ee05846ab830d048635741e1806081070354a0e8797017a506a03dd1ff10d21c6a015c027154900a601383a50052035c03d802b0bd60824443805f083a141c04185c1076e458c10c8011099e02fc0b280b107fa2d6c414882b102a1ed48028097280902c66048bfd1776173423481bf0e4e4f942c94097837e17742f28bc48107009c014807b0056221c20e820901ae0e941db89b5218e21bc041402b80f600ac058809713ad02c601380d70056274403d8029074a17041db89b5002646a44dd801112e202c44e640d78052009c2e0807b076e26d40099163002245a48d484cf00be107487d8829102a035c05f81e90b1e06fc9e2848481af0dc4521407b8b8200a406b947500f5036e1b88a3881b3144c036849e81af00ac38a40b1837e0ff40af809b008340342c34029956e00a44da8b42805300a454e402b8056025c0204083983229145778683177d010601589b500560104041805f004e03e40b78013019a00442f881651aa1020e4da8027154e03e42e0801322c60334543805f13ee05bc8d485f102c22a8403283fd19ba08e46af4041805626d40158027074a01041db85c10026458c008805f2352133c05e85b706e227d487d81d91052163c0df8815059a1212020c027074a3034041802706e227c2015c10300562fd401580410af60e9487f94ad01ae2a7405880c915ca06e429187c70f621e741dc80270af6170486380d90a1652b426785d10e6240bc5a7804717c20184520818d162e4e641a840d9834a521a058c02b0161035e02090ff0056009c1d28a9d01ae02ec06c81b90a461ebc41390fb056903669b1806881af30344f48ae0819313b4572809917d103060dc87c68163009c5f24041816228e402080b18056040a013c5bf004e51d4405857b152a01cc05880d700da0304064888b2622271a064c0c101ae01b405880270af62a54039880b01922fac49893108193030484480d90182035c03680b10b7e009c2bd85e3099e2a54866880b09e617445d88be315ce03540648b87238a0f1c3dc87bd0fda20748bf858d03690366013880b0162035c060873700da41ac5f940c181ae01b405885bf004e15ec54a880b28ea13cc1d280db0372030402a89c31392222c4e38425089a275c283855d26560a542b640c181ae01b4013857b152a202c5f480db01ae06e403680b1004e202c2798bf317ea24dc5f080c100c203642ae844d17d9036e06b806d0b7e009c866880b15c9035e013880b153a02c4013880b01a3040c1b3835514f2060c03040c18dee) (ReplayFast.packedGroup 6 0x844ad803f011a003c2b785bd00e6174c27290cd002e1cac9418436802f005c49c408d8926003a01fc0210a7221c44aa4039889e031a00ec5c12779005e01083a6801f005c4a1800f003a23440368939006a255444880c70239005e23c803900e60fd4007801d002e25544a685c1277a24ec1fe88d100da24e40088219136a032c05f8895011a22dc45440398042176429c803511a1008608a80eb004201cc278934680430454007801d018e0fe4302850d004217e400b803f00724c240959343076e1aac0914039801e17e482686050bf200e401f80f3291e003c35580f50026001401083f5239a05b428683f92686182418f810081eb00fc30285f901e6003c03986ab16c603d400e80c70c0207cc2a1855502360c141e940f3801e007406380110bf203ca01fc00f003a031c00885f9007e04a4079c0f3060a0492094c03f001e0074063801100720fd430280210bf21aac8e6811d0b8e017c0b6820d02360c14117847700e6174c1fa83f90a1a008400e81cd086e45c439e82c50ce1046e008800f0bf2413420c403f801e00740638011007201cc2e983f90c0a143401085f9002e4c2408d812b02521aac1db87310b8e0fac08e803e8257003c2fc904c8253003c00e80c70246009c10680de824b08bc091811987c6251a079c011001e17e4826803a807300e4832811501d70fd48e680f311a100e601c896703f607e407580250f1900e608c820700e6174c990800f0c1200842fc8013063a413401c81010009046608c821082470044463811b11f9046608c811d00e64d1c27683f5239a2344036812303722362091c06d111a24bc49980dd1255047603983f507f22b1a08cc00f003a031a08ac8d100da24e2078c3f51e720e72077c5c50dc618a420b863881af24dc03cc06d119d01a6380818d0ced014e27d820509fd00b62ec801121a603bc03c83b70026035c97481a1006a065c2ba91f9023200b402983ed04fa51a41688309044e06ec6b34053a3f20634066855928d204ac38f8068805b004c2ba91f900a6436c0b385c5031a04540cb83b7023a1d1481c8521005a076c00080f11d8a0e1475b402d805a12b208ec57523f2436c75283ed04fa0c24a5d411980260edc088407981de063486985d9000a046401a805f25d21bdc06b909908a2080c46886d312fe01e41a985c70dba160410f869501ca522c80b4119a1a61764a18811925d103be2ec80ef000a004c869811d00ee0db495885fc823b17640778005002650c49588035024503be08e90d3002217640779431006a048208ec11d0bb2434c9748731076e43bc08e85d908ee2cfc106830b0247225c4fa412187562a5a08fc3ed04fa044208ac5750229046e16a82d3053104560b493be8227218c0f04111831a05441a5410f86c60dbc548410b86da2cc2083d27b24fa06441a7407d80fa2a4c1e38a6c8203041c19883231c3103ce01a895480f301e419888ec81df4ba409183ad179d03962d2859f22d64492071c5b921f6059480740d788ee078a068c36f06ae2e7a064c8af1a9622ca05ac66b284d02ae1ab8a8c8147009c1f7409583422f3a03fc01525d101f61e583c914c101e62708aa480ef055c529406b80c60442024c3271cdd00d6035804900be00942ec801500ba06e408d8123254e256461b85d90eaa219c0b2802500ba156c2da81230342142405a87770f6e1eb40ab80611846210401a8839180900d6273887f031a15fc01a405d80ba2c0a035c5d90236012402f801500d606e403b80790022016c3d5903100c247149028bd680f3017c2ad84510da612f442c407780d606e402f804901f2156c01285d9041a05bc0b283e900ee1e4a035c01500be009403586d300f21144581811315b901e602f804900d6059407c80250bb208340b780778da6198438d949f00a101ae2ad8025124e2b72024c11d009101763b68b008093005402f8025009206844dc816517ae2b7402e820303c601840088163030a0ed43ed405d804a2b7402f816f145e227c02e816300c1017602f855b0bb2017400283e9076a3cca02ec1b902ca0e9400988590156014619b8e008093017c02486d113c1012602481bf0a0e16d42e4872707961db4028812302ca4c7403587db0f561eb4069853710ee1fd4420876308ce48ac35684b3099e132461140518ab6014449384350a69014602485b50d361b444b74049804a1b444c540358b8e0402012c051004a035c2eb806d005e032403e81c70e6e00d428585750f0610fc8178735012900d60248035004a01b415a8bf321f620ac3da805b169d012606b807d004a17648978035028d010e2ec946e806b4224017c02f004a00d2017c02500da1db45f980d7005e17140218049004a01440c491cd19de0fd40b380770e620512021c06d004a01443b6802f17e601e45d7402f808600bc01280a2805f1db4012806d17e6055402e80430eae014401280d70bb201b45d78937127211f40e38731005e2d3ca3f84db01c6016a02ec025008601fc03680d123ae20fc40b84e100fa035c3aa80e50aca034c02e40a380da028a03fc04302aa00942ec806d283248ac4208b4f0f5a016a03ec051004a01de0368bae80871d5c012806d285e24dc021405b82ca045a021c0d7004a01442ec912f00da2eb4021805a805f109c2e384e71ffe437407980ef0a22008c03f802e80bb)) (q (ReplayFast.packedGroup 6 0x2c00983b701ca004400a801b128d00ee09387451e7601e4193808c8037004c00883b7004e40f43ec8059253641149f48577015e1c6c0e2803b00be0adc253816502c20a844f9400b876e004403a903d253608b411593e90fb214b405785f70016017c18f801b01b202ac0538471065a0aa40f64075876e004c03a80110152037a03ac01304350096009800d031e07c408581f30b3616ac0228543031203443a284ad00d50026050802727d200440048a7114ee29f40168d4b14de0c441e4802505a63c246de82af1eb1009603a80108013002c00480a1004e4fa400880251666264c05c80e9004e2c4407280eb07920b5c1af8b0a8143291c01e919723f605ac05094b881cb063c18c80e706bd003e00780e48067003c0194115801e1462089c00f0315042e00784648203003c89240fb801e405a07ac00f1fdd0326007860e8047003c01140a3861208240514019832e1b7ca1b8d4101921c6c00c86f5022503ce184884281a305ac0b78045202101460288335068d012606883350091034670483251c0101460288e12818f0c9419b8dc2817f3504888816e817b14f445d4077866e0c947b0401b80ee07b400d8515042d01de15582b70b0901ae00983ed003201ac1db805880d7004c00880010026006403592b10fb101ae009801900d602f41db802707da00ec7d4949f206a06b49b9871b21a601da05ec01307da006418293e8807700ec19c83271f5d02ae7be8dc105523d7a053c1931c6500ee73283291c9500661db8018807306b4088824701f5006601d803900e601ac0668019063e1a94367874b0b8a0afc184801103020ce4795403b807201cc11886030032525a01cc07300762d9401c802d0122009c0088305114500e601d80ad004e004404882d305aa00e201dc06b00760042046ce151c460adc6a9407380d60044039808d0077046401d408d80e601ac00891cb1c920c9419483271e56060415f8b510142029439f823f18f6324c1558c7e80f30cd49b882b1064a38b2039c01100d6023403c82d500e5023605680270022024416982d5239600e61848038810f516c6308327190100e69ad8317007201546c6407f99060c9c632407980f2279c03f8087059215c2043c3251ef901fe15d81f480f3053c52f4073802602b401382d306124d6c18b8039159101ae1db87410e921d140358691072e4f7c056848b0d56239c540902f014d01ae03c806b002600443a283b70d3e009c1d28073002a01fc228808d01220bc4043812725d22f3c0ac80bf037e0c14a0285fd0f62089c1674087802601cc03f808d0e8a00442289243076e00540358027063e4e0400c8527035a017c974811f02ca02fc2fe82271aa501fe1db9243063601cc00a807900d6004c00887450e921d04013808d024e021c06380bd00fe009c1a680ab01d643d405f92e8817b003c3a087490e8a01cc1db92430636004c0468087002a01e40068027150a0c1406894688157009c1a680eb017a02fc05592e912fa10bc53b40eb9b7a0c946c540c78a7a175c2a780c7069a06cc05f840518a5021e0088127002603ac04380cd057e153c86a8888811b4e14a00906e810f004409380eb00ff23dc4e94073802a01cc043807900261d144b6802700fe2c1c2b1810b14a901fe38d81ab204642fa039c087253601cc03c806b00221d141db9243004e0c6c1a6812700fe05bc85280bf006222742fe408780264ac203fc027010e27ca039c0790026009c03989f300fe1494043c359151901ce04683b70026021c0358011017e1d143a483b724860c6c0799273270a01cc02f8165094d03ce1db9243063602343a283050022049c85280ea811b023400a8013004e1494065c5fd06da01da046c07900c2009c1ac8a5280f3004c3a28079011a009c03f871b293e0fb2063c5d50a9a1c74974408d811a01e41db9243005a0c6c3a28749004e2a6c00b812712520054a3592e90356444435585470a9a1a32046c7490e8a1d0400880cb1112104c348852702b2031c039850b00f20edc921802d06362a5c0308311078e3d6478482af011903ae0d3847a819701e40168a7e818f01e40138a69002e00c403f4079805a01843a48745006a01cc03583b7248600b418d8078811b36f466289d31c8901e60098025006a004400a808d06220d6403c920f02b2149c504408d804a2f5c0b1832a80f300940df8311280a483c3d581bd160501ce9c293f680d7009c0358c13005a0182035caa50e8a0edc01383a518262ef401a802506b22bb45218185078e1a84293405580aa1b2202cc3050a59015605c86bc807300e402c84d509b6304a01ccc210bbe1384605401f804e424a00dcf4f1b49003603c893700aa00e400983ed001e009c3058607003e003400d85fb049223fc1ab830511c9015601c8013076e0874111802d00aa23ec45c802511aa005448783cb01c1015601c801307da0edc4908357002a01541e4830511d50156009821d0446038201cc0390442088c1cc892080730044110821d04460eac02a806b1b763c1c158837d26fe0014006801b007101ae02a8011075608841118399043a0e14551405580220eac110821d04462d547ab403f801e1d340d585c10af2191a010c011017a29a40bd81c1004e2aac02a80d523621ef43ce806b243229e200bc017156e003c4678a84802f1764382807e801f) (q (ReplayFast.packedGroup 6 0x1b401384f309d22a7c55580d5283a1e5c9168a79016a00fc07d872f2915003e9a384cf0af21704036802700362a7c1fe835500c2063484c84510c4e1b4c00782f50ea220a434f88150e52121a00dd347099e0f1403684ed1556020c0084009803601b400483690139006e54e8ae5003600743108027153a170487f809d004a057c2dc81d300461eba012c513036e06fc5d787310e9e1d44316936101d9008e54e8103104e43ea00ec01d21fe28e200ec579153a006c2dc850701fa17342b0815f00462f842798be5003a2fa426a8469004a19cc0f380610dda05fc01490af104e1e8403791a5013500a605d80270f5e204c86f8489037e1a7c5d785c12369009626a8a9d02be16e407c87a500c600943cd883b11dd00962b0882706c2168428d402382be15e42dc843300462fa454a8be50a6602ec31584df0896163c4098484804701940af85610a0e1364212802300c21bdc38e86d3033620a4404908f2225008e2e686ed02fe42a4408401b8016006c010d1510b7a009c67786df239a007c3a680450e5e125c209920a803716f4866804a8033009c79c86e32671004e003800300261c5407e801900362b940a6800a8037141c2e68019153a2b940ff85e522b249145f48be10a661094441810321fe027404d83ff10460e24030401980da1dbc53488830205004e07e8715003215e41c080130016141c0ee91810b824d1c04e80c509e201c4036889f17c22f945f4875b0051006608185c10ede51d406d401381020042005caaf00da2fb2004d0ff14d1001e00180a30022009c003800900aa03344da800b003235c4100801302ba356c0b7915106da2b0411480208027006400380a3001226d40058013019a009c00880551ae208044da815d06e2045c6ad87ab02de40c48b98031004600748154019897a001a009c0a300220ed44e78893004e170400c896d003615bc009862f02021d3a00dc01100aa009c06689b500be057c0b78d5a8033170400880270e9a0cec36989b9037e004c02f815f0082066a009c6df0025002e0518009019a004402a8007004e25bc521801900be17040058a09040202cc8d48a2f147a4e341d7839a8017290c00881b90016292400e80dd14790066521896f0022009c2de9169040228240058a49277a28f490c8a1101260424033822719c1002e1f28085013203543cb82c121f100260518027101613cc005801914b625bc51e8a59001215bc8a88a950e76133c5248a09013e200c90c90f714210026003880b0032002c15a8a590146009c00d80091411006e4b78011017206e40714019801613cc00380110032006c011c17b02ba045c1b887af07be301200dc011000e0064005880b02ba045c3d78827003615bc39d802186e22c0200dc011076a009c15a816f21f6382c1008b008033002c051801386e2277a005c0070146002c4f091b70402262c0dc84f3139628844ea8425101625bc2b5815d0022009c1da80130ea6075402f858328620a54030401392de05ec4e5856b0f5e42bc1f3819f060a0db4547400b8b7e45d426791b70402288440580070022009c00588a714b62824524809f0f56016c08a805e8017009c00384f3144246dc10085bf22ea133c00880b902ba002c03283b510421ad2005c011180e2ba45fd809f0f56045a003c0a31572001c4bf89b50b82523c9a389f514d2133c0058aa5002600745558021013e2a5c41190ab286e1b4c357805e802703340088055154a27d454f803100f6017c0b7809680174d1c267948f14d226d44fa8027144213cc5558a9f1042023a004c20107d1001e4da808a80071e540088ab3076a00140008091060a1e52000c091001a004c00080070012000c1a582d1048e01ac4a487410e8a4e8407a40038012001c1848001002a000c00983b70022009c070834d001600641138e6f067e0ca473f86df006a01f45454019804e0edc009801500020c2400380090016000c070834d003200d453c400b81c200442fe82271cde359c19f836f0abe043a004c00700260edc00486cb0016352c028400b80121b2c2ff80070612000400a8003002600441db8027005a002c08881e305a22524583856317a22ad457e89db186a02e4026400b80121b343658007002a004c0138051017e032a004c0070002004c1db8011063e4e0418d815300a21d1439f8747128e02b4456854d1f2d001e0008015076e08b411593f300350006184823b00260edc5238001007a014435280488003000c1db804f000e291c03585c7047600340098011004e076c01180a500160c640128001003205cc03c80870011006600c8030800300442fe8227000239ea012c7410e8a128c473812720224a62005c00d148e001c01180a500060edc027806b0b8e08ec009800b0e821d1425188e7202205cc028400b801a291c0038023076e076c03585c70476004c008800b11f2000425f8e7a801708ec006803902224a6412382d90aea03bc080874b286a1b6c0644009824e01fc39f85ae8007000c00983b701220034019803d04760394024400380260edc0058003002a002c00983b701ca006c02c8745001201dc77383291de500260058013076e03940088015003601643a2803b004a01d4046830901ca003401982d7006e002476d825d1a25023615780c680eb002c00983b701ca005400d80590e8a0c941948e7e80b3) (ReplayFast.packedGroup 5 0x400a908900ad000600180070bb200b4030800b1572002402f800d01e6005c4bf8a69030a0f3497492c11556003c00283b700022a5c00981c10f31003e079897f002e29a40168061079a4b0455581850dda00440908731001e004c1ab8a7880270224339949d01ee1c6c2738708801f25fc9608aab0b62156c28385d90b922a7c41c84e3107e05d48188877105a06dc2c881e50ec6108c06986ad09960be4282400d8006001c0168061001627aa004c003000e00b400588cf0bb24ba4082857319de4734a1b80471fb203c40048072801700441da8003000e17640028003000e0034035802f006a00b403085d9076e002402e8095091e0d6c3938c368013142c36f857310c602f487a810501fe044a001c0fd00062a740048baf0e4e0eb40df800f0bb216d40178ae5091e1a6ca378061147211441d986d329a22fb2004c003153a03f4398800900c200640178ae5037206147f183cd0eda1ee45f987ad00162fb42ad906706664422005c5c519de1b7c0ac874f074a196a004c00301fa002400c86f700062a7400585d9005e083c57280130b8a1b7c2b98106802728e454e85b50bb21bdc0ae8bed02de00441da810d0c6e00ac1b686d301a61c6c87a838f162e0144a4f936a8017000c54e80130da6002c36f8bed003205948ae802f10562b943da81b9097a4422009c01908a2010a005d46f0bb2002a004cbf30eda0062001c0fd00061dc4009400381fa1dc400480028033001c007c0030017004c004c00901fa003c54e81dd01f2009c06184cf00362f942748be9013e1eac4118019003e1d343988497175e004499c867d0b72002a00cc0f903ba030c2748be901aa13cc5f084cf0b82035c013801d001645a436f82cb0032082c0818023019e1d44030806901e900763698a9d0b72157450a401b81f200240ee80c3099e170407e800f153a06e401380bb0b76006c369801d0016141c010869f0ea21c943278be909da48245f040218176133c042851727862fa200ec1dd153a06e4369801d01f2030c2e080d7004e1b7c00c80230ea21a7c0108085275d008e0808069016100860ee8a9d03721b4c00e85c108f2435c07c80c300a61b7c081857b004e174439e81950dbe142c25e80bb01821c4c0308dcb031a0c547f8401d81f2027410580b70039006e07c81dd01862a74013801f0e9a1cc434f8baf010a2fa42768be1003602741058759003b45a4005401b953a02ec00d8103003e1cc45d780270e9a1cb42d285d10af602c449e83ad031a49cc31893992519006e06b8027007d003e0ee80d701f201b43b783c502064194010820b0016006c0078aa480374d1c26785790b82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32692 : (runProg 6 (evenMask 217) (s32692,get4 s32692 0) p32692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 17] [40] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h28 h56 h64 h78 h86 h87 h90 h92 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z813,Z4926,Z813,Z813⟩,⟨Z1748,Z5806,Z1748,Z1748⟩,⟨(R u113 Z2513 113),(R Z7173 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z183,Z3887,Z183,Z183⟩,⟨Z1025,(R (R Z5091 u78 78) u86 86),Z1025,Z1025⟩,⟨Z1959,Z6306,Z1959,Z1959⟩,⟨(R u49 Z2682 49),(R Z7307 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z359,Z4496,Z359,Z359⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z5307 u56 56) u120 120),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R Z2099 u120 120),(R Z6767 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u107 Z3045 107),Z7430,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4765 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1471,Z5664,Z1471,Z1471⟩,⟨(R u107 Z2278 107),Z6932,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3322,Z7641,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4998 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,(R (R Z5843 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u49 Z2530 49),Z7196,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4092,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1084 87),(R Z5162 u78 78),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1987,Z6406,Z1987,Z1987⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z7332 u16 16),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z384,(R (R Z4538 u56 56) u120 120),Z384,Z384⟩,⟨Z1306,Z5396,Z1306,Z1306⟩,⟨Z2201,Z6797,Z2201,Z2201⟩,⟨(R (R Z3103 u92 92) u128 128),Z7459,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z592,(R Z4810 u86 86),Z592,Z592⟩,⟨Z1517,Z5701,Z1517,Z1517⟩,⟨(R u109 Z2321 109),Z6962,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3405,Z7703,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z969 87),Z5030,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1859,Z6006,Z1859,Z1859⟩,⟨(R u49 Z2586 49),Z7236,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z272,(R Z4152 u78 78),Z272,Z272⟩,⟨Z1110,(R (R Z5204 u56 56) u120 120),Z1110,Z1110⟩,⟨Z2029,Z6486,Z2029,Z2029⟩,⟨(R u87 Z2832 87),(R Z7366 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z402,Z4632,Z402,Z402⟩,⟨(R u28 Z1362 28),(R Z5449 u86 86),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2229 107),(R Z6857 u95 95),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3193 126),Z7533,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4860,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1578,Z5732,Z1578,Z1578⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6988,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3467,Z7778,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z152,Z3821,Z152,Z152⟩,⟨Z999,(R Z5061 u78 78),Z999,Z999⟩,⟨Z1887,Z6174,Z1887,Z1887⟩,⟨(R Z2651 u56 56),(R Z7270 u95 95),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z331,Z4252,Z331,Z331⟩,⟨(R u87 Z1190 87),Z5269,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2064,Z6716,Z2064,Z2064⟩,⟨Z2986,Z7406,Z2986,Z2986⟩⟩,⟨⟨(R u26 Z475 26),(R Z4733 u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u28 Z1421 28),(R (R (R Z5490 u56 56) u86 86) u120 120),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u43 Z2246 43),Z6911,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3222,Z7586,Z3222,Z3222⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4900 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u64 (R u28 Z1643 28) 64),(R (R Z5757 u56 56) u120 120),(R u64 (R u28 Z1643 28) 64),(R u64 (R u28 Z1643 28) 64)⟩,⟨Z2479,(R Z7055 u16 16),Z2479,Z2479⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z823,(R (R Z4933 u56 56) u120 120),Z823,Z823⟩,⟨Z1755,Z5815,Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z7177 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z187,Z4008,Z187,Z187⟩,⟨Z1034,(R (R Z5101 u78 78) u86 86),Z1034,Z1034⟩,⟨Z1967,(R Z6318 u95 95),Z1967,Z1967⟩,⟨(R u49 Z2694 49),(R Z7313 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z366,(R (R Z4500 u56 56) u120 120),Z366,Z366⟩,⟨(R u87 Z1235 87),(R (R (R Z5323 u56 56) u86 86) u120 120),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6774 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u64 (R u28 Z3059 28) 64),(R Z7436 u95 95),(R u64 (R u28 Z3059 28) 64),(R u64 (R u28 Z3059 28) 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4774,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1489,(R (R Z5676 u56 56) u120 120),Z1489,Z1489⟩,⟨(R u45 Z2306 45),Z6937,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3351,Z7655,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z906,Z5004,Z906,Z906⟩,⟨(R u107 Z1818 107),Z5856,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),Z7206,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4108 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1098,(R Z5172 u78 78),Z1098,Z1098⟩,⟨Z1991,Z6422,Z1991,Z1991⟩,⟨(R u126 Z2777 126),(R Z7337 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z390,Z4552,Z390,Z390⟩,⟨(R u28 (R u26 Z1311 26) 28),(R (R Z5404 u56 56) u120 120),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2205,Z6809,Z2205,Z2205⟩,⟨(R Z3127 u62 62),Z7483,(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩,⟨⟨Z606,Z4841,Z606,Z606⟩,⟨Z1522,Z5708,Z1522,Z1522⟩,⟨(R u109 Z2325 109),Z6967,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3439,Z7723,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,⟨Z982,(R (R Z5038 u56 56) u120 120),Z982,Z982⟩,⟨Z1869,Z6044,Z1869,Z1869⟩,⟨(R u113 Z2604 113),Z7243,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4166 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1114,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1114,Z1114⟩,⟨Z2046,Z6520,Z2046,Z2046⟩,⟨(R u49 Z2902 49),(R Z7377 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4676,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R Z5459 u86 86),Z1401,Z1401⟩,⟨(R u107 Z2234 107),Z6871,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3204 126),Z7567,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4867,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1585,(R (R Z5739 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7003,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3495,Z7784,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z161,Z3852,Z161,Z161⟩,⟨(R u28 Z1003 28),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u45 Z1892 45),Z6186,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2662,(R Z7293 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z335,(R (R Z4300 u56 56) u120 120),Z335,Z335⟩,⟨(R u87 Z1197 87),(R (R Z5281 u56 56) u120 120),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2077,Z6727,Z2077,Z2077⟩,⟨(R u43 Z3005 43),Z7414,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z500,Z4739,Z500,Z500⟩,⟨(R u28 (R u26 Z1425 26) 28),(R (R (R Z5495 u56 56) u86 86) u120 120),(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u43 Z2250 43),(R Z6918 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3261 u95 95) u128 128),Z7600,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z752,(R (R Z4906 u78 78) u86 86),Z752,Z752⟩,⟨(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R Z5770 u56 56) u120 120),(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z1674 u92 92) u95 95) u128 128)⟩,⟨(R Z2485 u128 128),Z7070,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z827 u78 78),(R (R Z4948 u56 56) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1770,Z5827,Z1770,Z1770⟩,⟨Z2522,(R Z7184 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z191,Z4032,Z191,Z191⟩,⟨(R Z1040 u92 92),(R Z5135 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1975,Z6334,Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R Z7320 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4512,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1255 26),Z5368,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6781,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u28 Z3067 28),Z7441,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u107 Z554 107),Z4793,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1498,Z5686,Z1498,Z1498⟩,⟨(R u45 Z2311 45),Z6942,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3372,(R Z7663 u95 95),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z934 u86 86) u90 90),Z5009,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1833,(R (R Z5863 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R Z7219 u95 95),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,(R Z4126 u78 78),Z247,Z247⟩,⟨Z1102,(R Z5180 u78 78),Z1102,Z1102⟩,⟨Z1996,Z6442,Z1996,Z1996⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7345 u16 16) u95 95),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z394,Z4562,Z394,Z394⟩,⟨(R u28 (R u26 Z1319 26) 28),Z5409,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u43 Z2216 43),(R Z6831 u95 95),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7492,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z615 u92 92),Z4848,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u26 Z1531 26),Z5714,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u45 Z2330 45),(R Z6974 u95 95),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3455,Z7730,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z991 28),Z5046,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1876,(R Z6070 u95 95),Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R Z7257 u95 95),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (R Z4176 u56 56) u78 78) u120 120),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u87 Z1175 87),Z5252,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2050,Z6584,Z2050,Z2050⟩,⟨Z2942,(R Z7388 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),Z4692,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1410 u92 92),(R Z5472 u86 86),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2238 107),(R Z6901 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u126 Z3208 126) u128 128),Z7572,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4880,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1625,Z5744,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7007,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3503,Z7791,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z165,Z3867,Z165,Z165⟩,⟨(R u28 Z1007 28),(R Z5077 u78 78),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u109 Z1924 109),(R Z6236 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2670,(R Z7298 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u87 Z343 87),(R Z4352 u86 86),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1201,(R (R Z5294 u56 56) u120 120),Z1201,Z1201⟩,⟨Z2084,(R Z6748 u16 16),Z2084,Z2084⟩,⟨(R u107 Z3028 107),Z7420,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z509 u90 90),Z4748,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u28 (R u26 Z1429 26) 28),(R Z5502 u86 86),(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u107 Z2270 107),(R Z6923 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3274 64),(R Z7608 u95 95),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z774 u95 95),(R Z4913 u78 78),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5779 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),Z7109,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4961 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1778,Z5836,Z1778,Z1778⟩,⟨(R u49 Z2526 49),Z7191,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4052 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1064 u23 23),(R Z5145 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1982,Z6342,Z1982,Z1982⟩,⟨(R u113 Z2725 113),(R Z7326 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z380,Z4524,Z380,Z380⟩,⟨(R Z1301 u90 90),(R (R Z5386 u56 56) u120 120),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2177,Z6787,Z2177,Z2177⟩,⟨(R Z3099 u128 128),Z7455,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z565,Z4798,Z565,Z565⟩,⟨(R Z1513 u95 95),Z5695,(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u109 Z2316 109),Z6950,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3393,Z7683,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z960,(R (R Z5017 u56 56) u120 120),Z960,Z960⟩,⟨Z1850,(R Z5966 u16 16),Z1850,Z1850⟩,⟨Z2574,Z7229,Z2574,Z2574⟩⟩,⟨⟨Z261,(R Z4142 u78 78),Z261,Z261⟩,⟨Z1106,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1106,Z1106⟩,⟨Z2017,Z6458,Z2017,Z2017⟩,⟨(R u87 Z2828 87),(R (R Z7362 u16 16) u95 95),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z398,(R (R Z4576 u56 56) u120 120),Z398,Z398⟩,⟨(R u28 (R u26 Z1323 26) 28),Z5416,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u43 Z2225 43),Z6850,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3150 109),Z7516,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4855 u56 56) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R Z5721 u56 56) u120 120),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R u45 Z2336 45),Z6980,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3462,(R Z7772 u95 95),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z995,(R (R Z5051 u56 56) u120 120),Z995,Z995⟩,⟨Z1882,Z6118,Z1882,Z1882⟩,⟨Z2628,Z7262,Z2628,Z2628⟩⟩,⟨⟨(R Z323 u23 23),Z4216,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1181 87),Z5262,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2056,(R Z6624 u95 95),Z2056,Z2056⟩,⟨Z2975,Z7399,Z2975,Z2975⟩⟩,⟨⟨Z459,(R (R Z4710 u56 56) u120 120),Z459,Z459⟩,⟨(R u28 (R u26 Z1416 26) 28),(R (R (R Z5484 u56 56) u86 86) u120 120),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨Z2242,Z6906,Z2242,Z2242⟩,⟨(R u64 Z3213 64),(R Z7580 u95 95),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z696,(R (R Z4894 u56 56) u120 120),Z696,Z696⟩,⟨(R u64 Z1634 64),Z5751,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2435,Z7032,Z2435,Z2435⟩,Z3519⟩⟩,⟨⟨⟨Z174,Z3881,Z174,Z174⟩,⟨Z1018,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1018,Z1018⟩,⟨Z1943,Z6298,Z1943,Z1943⟩,⟨(R Z2677 u120 120),(R Z7302 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z353,(R Z4368 u86 86),Z353,Z353⟩,⟨Z1218,Z5302,Z1218,Z1218⟩,⟨Z2093,Z6758,Z2093,Z2093⟩,⟨(R u107 Z3037 107),(R Z7426 u95 95),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4757 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u28 Z1438 28),Z5658,(R u28 Z1438 28),(R u28 Z1438 28)⟩,⟨(R u107 Z2274 107),(R Z6927 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3318,Z7628,Z3318,Z3318⟩⟩,⟨⟨Z809,(R Z4920 u78 78),Z809,Z809⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5793,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),Z7140,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3652,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z820,Z4927,Z820,Z820⟩,⟨Z1749,(R (R Z5807 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2515 113),(R Z7174 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z184,Z3976,Z184,Z184⟩,⟨Z1027,(R (R Z5097 u78 78) u86 86),Z1027,Z1027⟩,⟨Z1962,Z6308,Z1962,Z1962⟩,⟨(R u49 Z2688 49),(R Z7308 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z360,(R (R Z4497 u56 56) u120 120),Z360,Z360⟩,⟨(R Z1227 u56 56),(R (R Z5309 u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z2100 u120 120),(R Z6770 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3047,Z7431,Z3047,Z3047⟩⟩,⟨⟨(R u43 Z530 43),Z4768,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1473,Z5667,Z1473,Z1473⟩,⟨(R u45 Z2298 45),Z6933,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,(R Z7652 u95 95),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4999,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,(R (R Z5847 u56 56) u120 120),Z1784,Z1784⟩,⟨(R u49 Z2532 49),Z7198,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4100,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1093 u86 86),(R Z5166 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1988,Z6408,Z1988,Z1988⟩,⟨(R Z2757 u56 56),(R Z7334 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z385,(R (R Z4540 u56 56) u120 120),Z385,Z385⟩,⟨(R u28 (R u26 Z1308 26) 28),(R (R Z5399 u56 56) u120 120),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2202,(R Z6798 u95 95),Z2202,Z2202⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7464 u95 95),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z596,(R Z4812 u86 86),Z596,Z596⟩,⟨(R Z1518 u95 95),(R (R Z5702 u56 56) u120 120),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2322 109),(R Z6963 u95 95),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3432,(R Z7708 u95 95),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z970,(R (R Z5032 u56 56) u120 120),Z970,Z970⟩,⟨Z1862,Z6008,Z1862,Z1862⟩,⟨(R u49 Z2588 49),Z7239,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z277,(R Z4156 u78 78),Z277,Z277⟩,⟨Z1111,Z5205,Z1111,Z1111⟩,⟨Z2032,Z6488,Z2032,Z2032⟩,⟨(R u87 Z2833 87),(R Z7367 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z403,(R (R Z4636 u56 56) u120 120),Z403,Z403⟩,⟨(R u28 Z1365 28),(R (R (R Z5450 u56 56) u86 86) u120 120),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u107 Z2230 107),Z6863,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3201 126),Z7534,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4861,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1579,Z5733,Z1579,Z1579⟩,⟨(R u109 Z2360 109),Z6990,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3488,Z7779,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z158,Z3823,Z158,Z158⟩,⟨(R u28 Z1000 28),(R Z5065 u78 78),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1888,Z6175,Z1888,Z1888⟩,⟨Z2652,Z7285,Z2652,Z2652⟩⟩,⟨⟨(R u87 Z332 87),Z4266,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1193 87),Z5271,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2067,Z6722,Z2067,Z2067⟩,⟨(R u126 Z2989 126),Z7407,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u26 Z476 26),Z4734,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u28 Z1422 28),(R Z5491 u86 86),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u43 Z2247 43),Z6913,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3237,(R Z7597 u95 95),Z3237,Z3237⟩⟩,⟨⟨(R Z748 u16 16),Z4902,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1665,Z5758,Z1665,Z1665⟩,⟨(R Z2482 u128 128),(R Z7056 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3660,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z824 u78 78),Z4934,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1756,(R (R Z5819 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R Z7179 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z188,Z4010,Z188,Z188⟩,⟨(R Z1036 u92 92),(R Z5127 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1969,(R Z6320 u95 95),Z1969,Z1969⟩,⟨(R u113 Z2708 113),(R Z7315 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z369,Z4502,Z369,Z369⟩,⟨Z1244,Z5358,Z1244,Z1244⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6775 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u28 Z3061 28),Z7438,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4780 u56 56) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1490,Z5679,Z1490,Z1490⟩,⟨(R u45 Z2308 45),(R Z6938 u95 95),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3353,Z7656,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z930 u86 86) u90 90),Z5006,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u107 Z1819 107),(R (R Z5857 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),Z7215,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4120,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1099,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1099,Z1099⟩,⟨Z1993,Z6430,Z1993,Z1993⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7338 u16 16),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z391,Z4556,Z391,Z391⟩,⟨(R u26 Z1316 26),Z5405,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2206,Z6812,Z2206,Z2206⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7484,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z609,Z4844,Z609,Z609⟩,⟨(R u26 Z1524 26),Z5711,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2326 109),Z6969,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,Z7725,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z986,Z5042,Z986,Z986⟩,⟨Z1870,Z6050,Z1870,Z1870⟩,⟨(R u113 Z2605 113),Z7244,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4168 u78 78),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1115,(R Z5219 u86 86),Z1115,Z1115⟩,⟨Z2047,Z6578,Z2047,Z2047⟩,⟨(R u113 Z2928 113),(R Z7378 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z429,(R (R Z4678 u56 56) u120 120),Z429,Z429⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R (R Z5460 u56 56) u86 86) u120 120),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u107 Z2235 107),Z6872,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u126 Z3205 126) u128 128),Z7569,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4872 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1588,Z5740,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7004,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3498,Z7787,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z162,Z3854,Z162,Z162⟩,⟨(R u28 Z1004 28),(R Z5070 u78 78),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u45 Z1905 45),Z6188,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2663,(R Z7294 u16 16),Z2663,Z2663⟩⟩,⟨⟨(R u87 Z336 87),Z4310,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u87 Z1198 87) u95 95),Z5286,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2079,(R Z6732 u16 16),Z2079,Z2079⟩,⟨(R u43 Z3009 43),(R Z7415 u95 95),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4740,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1426 26) 28),(R Z5498 u86 86),(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u43 Z2251 43),(R Z6919 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3262 u95 95) u128 128),Z7601,(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩,⟨⟨Z755,(R Z4909 u78 78),Z755,Z755⟩,⟨(R (R Z1675 u95 95) u128 128),Z5771,(R (R Z1675 u95 95) u128 128),(R (R Z1675 u95 95) u128 128)⟩,⟨(R Z2486 u128 128),Z7073,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z829 u78 78),Z4951,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1771,(R (R Z5828 u56 56) u120 120),Z1771,Z1771⟩,⟨(R u49 Z2523 49),(R Z7186 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z192,(R (R Z4034 u56 56) u120 120),Z192,Z192⟩,⟨(R Z1041 u92 92),(R Z5137 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1976,Z6336,Z1976,Z1976⟩,⟨(R u113 Z2718 113),(R Z7321 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4514,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1292,(R (R Z5369 u56 56) u120 120),Z1292,Z1292⟩,⟨Z2155,Z6782,Z2155,Z2155⟩,⟨(R u64 (R u28 Z3070 28) 64),Z7442,(R u64 (R u28 Z3070 28) 64),(R u64 (R u28 Z3070 28) 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4794,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1499,(R (R Z5689 u56 56) u120 120),Z1499,Z1499⟩,⟨(R u45 Z2312 45),Z6943,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3385,(R Z7665 u95 95),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z957 u23 23),Z5011,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1837,(R (R Z5865 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z7223,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z249,(R Z4128 u78 78),Z249,Z249⟩,⟨Z1103,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1103,Z1103⟩,⟨Z1999,Z6444,Z1999,Z1999⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z7347 u16 16),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z395,Z4568,Z395,Z395⟩,⟨(R u28 (R u26 Z1320 26) 28),Z5411,(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u43 Z2218 43),Z6833,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3143 109),Z7501,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z616 u92 92),Z4849,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1533,Z5716,Z1533,Z1533⟩,⟨(R u45 Z2331 45),Z6975,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3456,(R Z7769 u95 95),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R (R Z5047 u56 56) u120 120),Z992,Z992⟩,⟨Z1877,(R Z6072 u95 95),Z1877,Z1877⟩,⟨(R u113 Z2616 113),Z7258,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,(R Z4188 u78 78),Z300,Z300⟩,⟨(R u87 Z1177 87),Z5253,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2051,Z6588,Z2051,Z2051⟩,⟨Z2946,(R Z7390 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4694 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R (R Z5477 u56 56) u86 86) u120 120),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u107 Z2239 107),Z6902,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3209 126),Z7574,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z693 u16 16),Z4882,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u28 Z1626 28),Z5746,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7010 u95 95),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3505,(R Z7813 u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z166,Z3868,Z166,Z166⟩,⟨Z1008,(R Z5078 u78 78),Z1008,Z1008⟩,⟨(R u109 Z1925 109),(R Z6242 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2674,(R (R Z7299 u16 16) u95 95),Z2674,Z2674⟩⟩,⟨⟨Z344,(R (R (R Z4354 u56 56) u86 86) u120 120),Z344,Z344⟩,⟨Z1212,Z5298,Z1212,Z1212⟩,⟨Z2086,Z6749,Z2086,Z2086⟩,⟨(R u107 Z3031 107),Z7421,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4751 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u28 Z1430 28),(R (R (R Z5503 u56 56) u86 86) u120 120),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2271 107),(R (R Z6924 u16 16) u95 95),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3283 64),(R Z7610 u95 95),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z775 u95 95),(R Z4916 u78 78),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5783 u56 56) u120 120),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2506 113),(R Z7137 u95 95),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4962 u56 56) u86 86) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1779,(R (R Z5839 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u49 Z2527 49),Z7193,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z205 1),Z4056,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1065 u23 23),(R Z5151 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1984,Z6344,Z1984,Z1984⟩,⟨(R u113 Z2726 113),(R Z7327 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z381,Z4532,Z381,Z381⟩,⟨(R Z1302 u90 90),Z5387,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2178,Z6789,Z2178,Z2178⟩,⟨(R (R Z3100 u92 92) u128 128),Z7456,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u28 Z573 28),(R Z4801 u86 86),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R Z1514 u95 95),Z5697,(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u109 Z2317 109),(R Z6951 u95 95),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3394,(R Z7697 u95 95),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z962 u23 23),Z5018,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1853,Z5972,Z1853,Z1853⟩,⟨Z2575,(R Z7230 u95 95),Z2575,Z2575⟩⟩,⟨⟨Z262,(R Z4144 u78 78),Z262,Z262⟩,⟨Z1107,Z5196,Z1107,Z1107⟩,⟨Z2018,Z6460,Z2018,Z2018⟩,⟨(R u87 Z2829 87),(R Z7363 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z399,(R (R Z4608 u56 56) u120 120),Z399,Z399⟩,⟨(R u26 Z1332 26),(R Z5445 u86 86),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u107 Z2226 107),Z6851,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3151 109),Z7517,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u45 Z625 45),Z4856,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1573,Z5722,Z1573,Z1573⟩,⟨(R u45 Z2338 45),Z6983,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3463,(R Z7774 u95 95),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z996,(R (R Z5053 u56 56) u120 120),Z996,Z996⟩,⟨Z1884,Z6136,Z1884,Z1884⟩,⟨Z2648,Z7263,Z2648,Z2648⟩⟩,⟨⟨Z328,Z4224,Z328,Z328⟩,⟨(R u87 Z1184 87),Z5263,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2058,Z6704,Z2058,Z2058⟩,⟨(R u126 Z2978 126),Z7400,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4712 u56 56) u120 120),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u28 (R u26 Z1417 26) 28),(R Z5485 u86 86),(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u43 Z2243 43),Z6908,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3215 64),Z7581,(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R Z697 u16 16),Z4895,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u28 Z1636 28),Z5753,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u64 Z2449 64),Z7038,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3521⟩⟩,⟨⟨⟨Z176,Z3882,Z176,Z176⟩,⟨Z1019,(R Z5085 u78 78),Z1019,Z1019⟩,⟨Z1944,Z6300,Z1944,Z1944⟩,⟨(R Z2679 u120 120),(R Z7303 u16 16),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z354,Z4470,Z354,Z354⟩,⟨(R Z1222 u23 23),(R (R Z5303 u56 56) u120 120),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R Z2096 u120 120),(R Z6764 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u107 Z3041 107),Z7427,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4759 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1466,(R (R Z5659 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2275 107),(R Z6928 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3319,(R Z7635 u95 95),Z3319,Z3319⟩⟩,⟨⟨Z810,Z4921,Z810,Z810⟩,⟨Z1731,(R (R Z5798 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z7141,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z821,Z4931,Z821,Z821⟩,⟨Z1752,(R (R Z5811 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u113 Z2516 113),(R Z7175 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z185,(R Z3980 u78 78),Z185,Z185⟩,⟨Z1028,(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),Z1028,Z1028⟩,⟨Z1965,Z6314,Z1965,Z1965⟩,⟨(R u49 Z2692 49),(R Z7309 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z363,(R (R Z4498 u56 56) u120 120),Z363,Z363⟩,⟨(R u87 Z1232 87),Z5311,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z2101 u120 120),(R Z6772 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3052,Z7432,Z3052,Z3052⟩⟩,⟨⟨(R u43 Z531 43),Z4772,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1477,(R (R Z5668 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u45 Z2299 45),Z6934,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,Z7653,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z883,Z5001,Z883,Z883⟩,⟨(R u43 Z1789 43),(R (R Z5849 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),Z7199,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4104,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1096,Z1096⟩,⟨Z1989,Z6414,Z1989,Z1989⟩,⟨(R Z2759 u62 62),(R (R Z7335 u16 16) u95 95),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z387,Z4542,Z387,Z387⟩,⟨(R u28 (R u26 Z1309 26) 28),Z5402,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2203,Z6800,Z2203,Z2203⟩,⟨Z3105,(R Z7466 u95 95),Z3105,Z3105⟩⟩,⟨⟨Z602,Z4838,Z602,Z602⟩,⟨Z1519,(R (R Z5704 u56 56) u120 120),Z1519,Z1519⟩,⟨(R u109 Z2323 109),Z6964,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3433,(R Z7710 u95 95),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,Z5033,Z971,Z971⟩,⟨Z1863,Z6036,Z1863,Z1863⟩,⟨(R u113 Z2602 113),(R Z7240 u95 95),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z286,(R Z4158 u78 78),Z286,Z286⟩,⟨Z1112,Z5207,Z1112,Z1112⟩,⟨Z2043,(R Z6504 u95 95),Z2043,Z2043⟩,⟨(R Z2834 u120 120),(R (R Z7373 u16 16) u95 95),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z405,Z4648,Z405,Z405⟩,⟨Z1371,(R Z5451 u86 86),Z1371,Z1371⟩,⟨(R u107 Z2232 107),Z6869,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3202 126),Z7535,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4864 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1582,Z5735,Z1582,Z1582⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7001 u95 95),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3489,Z7782,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z159,Z3825,Z159,Z159⟩,⟨Z1001,(R Z5067 u78 78),Z1001,Z1001⟩,⟨Z1889,Z6176,Z1889,Z1889⟩,⟨(R Z2653 u56 56),Z7288,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z333,Z4294,Z333,Z333⟩,⟨(R (R u87 Z1195 87) u95 95),(R (R Z5273 u56 56) u120 120),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R Z2072 u56 56),Z6724,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z2996 u90 90),Z7411,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u26 Z478 26),Z4735,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u28 Z1423 28),(R Z5493 u86 86),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u43 Z2248 43),Z6915,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3258 u128 128),Z7598,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4904 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1672 u92 92) u95 95),(R (R Z5764 u56 56) u120 120),(R (R Z1672 u92 92) u95 95),(R (R Z1672 u92 92) u95 95)⟩,⟨Z2483,(R Z7059 u16 16),Z2483,Z2483⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z825 u78 78),Z4946,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1768,(R (R Z5824 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u113 Z2520 113),(R Z7181 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z189,Z4012,Z189,Z189⟩,⟨(R Z1037 u92 92),(R Z5133 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1972,Z6324,Z1972,Z1972⟩,⟨(R u113 Z2712 113),(R Z7316 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z372,Z4504,Z372,Z372⟩,⟨(R (R Z1253 u86 86) u120 120),(R (R Z5359 u56 56) u120 120),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6777 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z3063 64),Z7439,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4781,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1491,(R (R Z5683 u56 56) u120 120),Z1491,Z1491⟩,⟨(R u45 Z2309 45),Z6940,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3357,Z7657,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z931 u86 86) u90 90),Z5007,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u107 Z1827 107),(R (R Z5859 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),Z7216,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4122 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1100,(R Z5178 u78 78),Z1100,Z1100⟩,⟨Z1994,Z6434,Z1994,Z1994⟩,⟨Z2787,(R Z7339 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z392,Z4558,Z392,Z392⟩,⟨(R u26 Z1317 26),Z5407,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2212 43),Z6820,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7486,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4845 u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u26 Z1525 26),Z5712,(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u109 Z2327 109),Z6971,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3452,Z7727,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,(R (R Z5043 u56 56) u120 120),Z989,Z989⟩,⟨Z1873,Z6066,Z1873,Z1873⟩,⟨(R u113 Z2612 113),Z7245,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4172 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1120,(R Z5221 u86 86),Z1120,Z1120⟩,⟨Z2048,Z6580,Z2048,Z2048⟩,⟨(R u113 Z2934 113),(R Z7379 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4680 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z5461 u86 86),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u107 Z2236 107),Z6886,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u126 Z3206 126) u128 128),(R Z7570 u95 95),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R Z665 u78 78),Z4873,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1591,Z5742,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7005,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3500,Z7788,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z163,Z3861,Z163,Z163⟩,⟨Z1005,(R Z5072 u78 78),Z1005,Z1005⟩,⟨Z1913,(R Z6202 u95 95),Z1913,Z1913⟩,⟨Z2664,(R Z7295 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u87 Z340 87),(R Z4322 u86 86),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u87 Z1199 87) u95 95),(R (R Z5288 u56 56) u120 120),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2080,Z6739,Z2080,Z2080⟩,⟨(R u43 Z3018 43),Z7417,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z507 u78 78),Z4743,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u28 (R u26 Z1427 26) 28),(R (R (R Z5499 u56 56) u86 86) u120 120),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u43 Z2252 43),(R Z6920 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 Z3270 64),Z7602,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z772,(R Z4910 u78 78),Z772,Z772⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R Z5775 u56 56) u120 120),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨(R u49 Z2490 49),Z7086,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4955 u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1772,(R (R Z5832 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u49 Z2524 49),Z7189,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z193,(R (R Z4036 u56 56) u120 120),Z193,Z193⟩,⟨Z1042,(R Z5140 u78 78),Z1042,Z1042⟩,⟨Z1979,Z6338,Z1979,Z1979⟩,⟨(R u113 Z2719 113),(R Z7323 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4516,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1293,Z5370,Z1293,Z1293⟩,⟨Z2175,Z6784,Z2175,Z2175⟩,⟨Z3080,(R Z7453 u95 95),Z3080,Z3080⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4795 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1500,Z5693,Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z6944,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3388,Z7669,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z958 u23 23),Z5012,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1844,Z5867,Z1844,Z1844⟩,⟨(R u113 Z2557 113),Z7225,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z255,(R (R Z4130 u78 78) u86 86),Z255,Z255⟩,⟨Z1104,(R Z5184 u78 78),Z1104,Z1104⟩,⟨Z2006,Z6450,Z2006,Z2006⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z7348 u16 16),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z396,Z4572,Z396,Z396⟩,⟨(R u28 (R u26 Z1321 26) 28),(R (R Z5412 u56 56) u120 120),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u43 Z2223 43),(R Z6848 u95 95),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3145 109),Z7503,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z617 u92 92),Z4851,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u26 Z1536 26),Z5719,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u45 Z2333 45),Z6977,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3458,(R Z7770 u95 95),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z5048,Z993,Z993⟩,⟨Z1879,Z6088,Z1879,Z1879⟩,⟨(R u113 Z2617 113),Z7260,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z309,Z4206,Z309,Z309⟩,⟨(R u87 Z1178 87),(R (R Z5254 u56 56) u120 120),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2053,Z6592,Z2053,Z2053⟩,⟨(R u26 Z2962 26),(R Z7393 u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4696 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 (R u26 Z1414 26) 28),(R Z5478 u86 86),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u107 Z2240 107),Z6904,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7576,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4885 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u28 Z1630 28),(R (R Z5747 u56 56) u120 120),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7012 u95 95),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3506,Z7844,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z167,Z3875,Z167,Z167⟩,⟨(R u28 Z1009 28),(R Z5082 u78 78),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u109 Z1930 109),(R Z6244 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2675 u120 120),(R Z7300 u16 16),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4356 u56 56) u86 86) u120 120),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1213,(R (R Z5299 u56 56) u120 120),Z1213,Z1213⟩,⟨Z2088,Z6755,Z2088,Z2088⟩,⟨(R u107 Z3033 107),Z7423,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4752 u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u28 Z1432 28),(R (R (R Z5505 u56 56) u86 86) u120 120),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u107 Z2272 107),(R Z6925 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),Z7614,(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z776 u95 95),(R (R (R Z4917 u56 56) u78 78) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5785 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),Z7138,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4963 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,Z5840,Z1780,Z1780⟩,⟨(R u49 Z2528 49),(R Z7194 u95 95),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4076,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1068 u23 23),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1985,Z6350,Z1985,Z1985⟩,⟨Z2731,(R Z7328 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z382,Z4534,Z382,Z382⟩,⟨(R Z1304 u90 90),Z5389,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2197,Z6791,Z2197,Z2197⟩,⟨(R (R Z3101 u92 92) u128 128),Z7457,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4802 u86 86),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R Z1515 u95 95),(R (R Z5698 u56 56) u120 120),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u109 Z2319 109),Z6959,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3395,Z7700,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z967 87),(R (R Z5025 u56 56) u120 120),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1856,Z5978,Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z7234,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z263,(R Z4146 u78 78),Z263,Z263⟩,⟨Z1108,Z5202,Z1108,Z1108⟩,⟨Z2020,(R Z6462 u95 95),Z2020,Z2020⟩,⟨Z2830,(R Z7364 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z400,Z4626,Z400,Z400⟩,⟨Z1360,(R Z5446 u86 86),Z1360,Z1360⟩,⟨(R u107 Z2227 107),Z6852,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z3189 126),(R Z7531 u95 95),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u45 Z627 45),Z4858,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1575,(R (R Z5728 u56 56) u120 120),Z1575,Z1575⟩,⟨(R u109 Z2356 109),(R Z6984 u95 95),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,Z7776,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨(R u28 Z997 28),Z5055,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1885,(R Z6170 u16 16),Z1885,Z1885⟩,⟨(R Z2649 u56 56),(R Z7265 u95 95),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u87 Z329 87),Z4232,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1186 87),(R (R Z5264 u56 56) u120 120),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2060,Z6714,Z2060,Z2060⟩,⟨(R u126 Z2983 126),Z7402,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4718 u56 56) u120 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u28 Z1419 28),(R Z5487 u86 86),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2244 43),(R Z6909 u95 95),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3218 64),Z7583,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z724,Z4897,Z724,Z724⟩,⟨(R u64 (R u28 Z1638 28) 64),Z5754,(R u64 (R u28 Z1638 28) 64),(R u64 (R u28 Z1638 28) 64)⟩,⟨(R Z2457 u16 16),(R Z7053 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3524⟩⟩,⟨⟨⟨Z178,Z3885,Z178,Z178⟩,⟨Z1021,(R Z5087 u78 78),Z1021,Z1021⟩,⟨Z1955,Z6302,Z1955,Z1955⟩,⟨(R Z2680 u120 120),(R Z7304 u16 16),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z356,Z4472,Z356,Z356⟩,⟨(R (R Z1223 u23 23) u56 56),Z5304,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2097,(R Z6765 u16 16),Z2097,Z2097⟩,⟨(R u107 Z3042 107),Z7428,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4763 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1467,Z5660,Z1467,Z1467⟩,⟨(R u107 Z2276 107),(R Z6929 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3320,Z7639,Z3320,Z3320⟩⟩,⟨⟨Z811,(R Z4922 u86 86),Z811,Z811⟩,⟨Z1742,Z5799,Z1742,Z1742⟩,⟨(R u113 Z2511 113),Z7142,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z822,Z4932,Z822,Z822⟩,⟨Z1754,(R (R Z5813 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z7176 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z186,Z3984,Z186,Z186⟩,⟨Z1031,(R (R Z5099 u78 78) u86 86),Z1031,Z1031⟩,⟨Z1966,Z6316,Z1966,Z1966⟩,⟨(R u49 Z2693 49),(R Z7311 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z365,(R (R Z4499 u56 56) u120 120),Z365,Z365⟩,⟨(R u87 Z1233 87),(R Z5317 u86 86),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6773 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u28 Z3056 28),Z7435,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R u107 Z542 107),Z4773,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1481,Z5669,Z1481,Z1481⟩,⟨(R u45 Z2301 45),Z6935,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3339,Z7654,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z894 26),Z5003,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u107 Z1815 107),(R (R Z5853 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),Z7200,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4106 u56 56) u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1097,(R Z5169 u78 78),Z1097,Z1097⟩,⟨Z1990,Z6416,Z1990,Z1990⟩,⟨(R u126 Z2768 126),(R Z7336 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z388,Z4544,Z388,Z388⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5403,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2204,Z6807,Z2204,Z2204⟩,⟨(R u45 Z3121 45),Z7481,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z604,Z4839,Z604,Z604⟩,⟨(R u26 Z1520 26),Z5706,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2324 109),Z6965,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,Z7718,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z980 87),Z5035,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1866,Z6042,Z1866,Z1866⟩,⟨(R u113 Z2603 113),Z7242,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4160 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1113,(R Z5210 u86 86),Z1113,Z1113⟩,⟨Z2044,Z6518,Z2044,Z2044⟩,⟨(R u49 Z2898 49),(R (R Z7375 u16 16) u95 95),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z406,(R (R Z4660 u56 56) u120 120),Z406,Z406⟩,⟨Z1400,(R Z5455 u86 86),Z1400,Z1400⟩,⟨(R u107 Z2233 107),Z6870,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3203 126),Z7536,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4865,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1584,Z5738,Z1584,Z1584⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7002,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3491,Z7783,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z160,Z3830,Z160,Z160⟩,⟨Z1002,(R Z5068 u78 78),Z1002,Z1002⟩,⟨Z1890,Z6182,Z1890,Z1890⟩,⟨(R Z2654 u56 56),Z7290,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u87 Z334 87),Z4296,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u87 Z1196 87) u95 95),Z5274,(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2076,Z6725,Z2076,Z2076⟩,⟨Z2999,Z7412,Z2999,Z2999⟩⟩,⟨⟨Z489,(R Z4736 u86 86),Z489,Z489⟩,⟨(R u28 (R u26 Z1424 26) 28),(R Z5494 u86 86),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u43 Z2249 43),(R Z6917 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7599,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z750,(R Z4905 u78 78),Z750,Z750⟩,⟨(R (R (R Z1673 u92 92) u95 95) u128 128),Z5768,(R (R (R Z1673 u92 92) u95 95) u128 128),(R (R (R Z1673 u92 92) u95 95) u128 128)⟩,⟨(R Z2484 u128 128),Z7069,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z826 u78 78),Z4947,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1769,Z5825,Z1769,Z1769⟩,⟨(R u113 Z2521 113),(R Z7183 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z190,Z4020,Z190,Z190⟩,⟨(R Z1039 u92 92),(R (R (R Z5134 u56 56) u78 78) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1973,Z6332,Z1973,Z1973⟩,⟨(R u113 Z2713 113),(R Z7318 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4510,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1254,Z5362,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6779,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 (R u28 Z3065 28) 64),Z7440,(R u64 (R u28 Z3065 28) 64),(R u64 (R u28 Z3065 28) 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4783,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1497,Z5684,Z1497,Z1497⟩,⟨(R u45 Z2310 45),Z6941,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3359,Z7658,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z932 u86 86),(R (R Z5008 u56 56) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u107 Z1828 107),Z5861,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),Z7218,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,(R Z4124 u78 78),Z244,Z244⟩,⟨Z1101,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1101,Z1101⟩,⟨Z1995,Z6436,Z1995,Z1995⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7341 u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z393,Z4560,Z393,Z393⟩,⟨(R u28 (R u26 Z1318 26) 28),(R (R Z5408 u56 56) u120 120),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u43 Z2214 43),Z6823,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7490,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z614 u92 92),Z4846,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1527,(R (R Z5713 u56 56) u120 120),Z1527,Z1527⟩,⟨(R u109 Z2328 109),Z6973,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3454,Z7728,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z990,Z5044,Z990,Z990⟩,⟨Z1875,Z6068,Z1875,Z1875⟩,⟨(R u113 Z2613 113),Z7246,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z4174 u56 56) u78 78) u120 120),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1121,Z5249,Z1121,Z1121⟩,⟨Z2049,Z6582,Z2049,Z2049⟩,⟨(R u113 Z2937 113),(R Z7381 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4690,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R (R Z5469 u56 56) u86 86) u120 120),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u107 Z2237 107),Z6892,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u126 Z3207 126) u128 128),Z7571,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨Z688,(R (R Z4879 u56 56) u120 120),Z688,Z688⟩,⟨(R Z1597 u23 23),(R (R Z5743 u56 56) u120 120),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7006,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3501,Z7789,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z164,Z3866,Z164,Z164⟩,⟨(R u28 Z1006 28),(R Z5076 u78 78),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u109 Z1918 109),(R Z6234 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2669,(R Z7296 u16 16),Z2669,Z2669⟩⟩,⟨⟨Z341,(R Z4326 u86 86),Z341,Z341⟩,⟨(R (R u87 Z1200 87) u95 95),Z5289,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2082,Z6742,Z2082,Z2082⟩,⟨Z3021,Z7419,Z3021,Z3021⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4747 u56 56) u120 120),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1428 26) 28),(R Z5500 u86 86),(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u107 Z2269 107),(R Z6921 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 Z3271 64),(R Z7607 u95 95),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z773 u95 95),(R Z4911 u78 78),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5778,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2495 49),Z7098,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4960 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,(R (R Z5834 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u49 Z2525 49),Z7190,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4048,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1063 u23 23),(R (R (R Z5144 u56 56) u78 78) u120 120),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1981,Z6340,Z1981,Z1981⟩,⟨(R u113 Z2720 113),(R Z7325 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4520,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1296,(R (R Z5378 u56 56) u120 120),Z1296,Z1296⟩,⟨Z2176,(R Z6785 u95 95),Z2176,Z2176⟩,⟨Z3092,Z7454,Z3092,Z3092⟩⟩,⟨⟨(R u107 Z558 107),Z4796,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1509,(R (R Z5694 u56 56) u120 120),Z1509,Z1509⟩,⟨(R u109 Z2315 109),Z6948,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3392,Z7680,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z959 u23 23),Z5015,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1849,(R (R Z5870 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u113 Z2558 113),Z7227,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z258,(R (R Z4132 u78 78) u86 86),Z258,Z258⟩,⟨Z1105,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1105,Z1105⟩,⟨Z2008,Z6452,Z2008,Z2008⟩,⟨Z2827,(R Z7349 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z397,(R (R Z4574 u56 56) u120 120),Z397,Z397⟩,⟨(R u28 (R u26 Z1322 26) 28),(R (R Z5414 u56 56) u120 120),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u43 Z2224 43),Z6849,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3147 109),Z7507,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z618,Z4854,Z618,Z618⟩,⟨(R u126 Z1549 126),Z5720,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u45 Z2334 45),Z6978,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,(R Z7771 u95 95),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z994 28),Z5050,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1880,Z6094,Z1880,Z1880⟩,⟨Z2626,Z7261,Z2626,Z2626⟩⟩,⟨⟨(R Z321 u23 23),Z4214,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1180 87),Z5255,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2054,(R Z6616 u95 95),Z2054,Z2054⟩,⟨(R u126 Z2973 126),Z7398,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z455,Z4708,Z455,Z455⟩,⟨(R u28 (R u26 Z1415 26) 28),(R Z5480 u86 86),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u107 Z2241 107),Z6905,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3211,Z7579,Z3211,Z3211⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4890 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u64 (R u28 Z1632 28) 64),(R (R Z5749 u56 56) u120 120),(R u64 (R u28 Z1632 28) 64),(R u64 (R u28 Z1632 28) 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7014 u95 95),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3517⟩⟩,⟨⟨⟨Z172,Z3880,Z172,Z172⟩,⟨Z1016,(R Z5083 u78 78),Z1016,Z1016⟩,⟨(R u109 Z1931 109),(R Z6278 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2676 u120 120),(R Z7301 u16 16),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z348,(R Z4366 u86 86),Z348,Z348⟩,⟨Z1215,Z5300,Z1215,Z1215⟩,⟨Z2090,(R Z6756 u95 95),Z2090,Z2090⟩,⟨(R u107 Z3035 107),Z7425,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z512,(R Z4756 u78 78),Z512,Z512⟩,⟨(R u28 Z1433 28),Z5657,(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u107 Z2273 107),(R Z6926 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3317,Z7625,Z3317,Z3317⟩⟩,⟨⟨Z808,(R Z4918 u78 78),Z808,Z808⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5792 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),Z7139,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3688,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4991,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,Z5842,Z1781,Z1781⟩,⟨(R u49 Z2529 49),Z7195,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4080,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1083 87),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1986,Z6402,Z1986,Z1986⟩,⟨Z2734,(R Z7330 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z383,Z4536,Z383,Z383⟩,⟨(R Z1305 u90 90),(R (R Z5393 u56 56) u120 120),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2200,Z6795,Z2200,Z2200⟩,⟨(R Z3102 u92 92),Z7458,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4809 u56 56) u86 86) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1516 u95 95),Z5699,(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u109 Z2320 109),Z6960,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3399,Z7701,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z968 87),Z5026,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1858,Z5984,Z1858,Z1858⟩,⟨(R u49 Z2579 49),Z7235,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,(R Z4148 u78 78),Z267,Z267⟩,⟨Z1109,Z5203,Z1109,Z1109⟩,⟨Z2021,Z6476,Z2021,Z2021⟩,⟨(R u87 Z2831 87),(R Z7365 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z401,Z4628,Z401,Z401⟩,⟨(R u28 Z1361 28),(R Z5447 u86 86),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u107 Z2228 107),Z6853,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3191 126),Z7532,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u45 Z628 45),Z4859,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1576,Z5729,Z1576,Z1576⟩,⟨(R u109 Z2357 109),Z6986,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3465,Z7777,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z146,Z3818,Z146,Z146⟩,⟨(R u28 Z998 28),(R Z5057 u78 78),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1886,Z6173,Z1886,Z1886⟩,⟨(R Z2650 u56 56),(R Z7268 u95 95),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z330,(R (R Z4240 u56 56) u120 120),Z330,Z330⟩,⟨(R u87 Z1187 87),Z5265,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2062,(R Z6715 u16 16),Z2062,Z2062⟩,⟨(R u126 Z2984 126),(R Z7403 u95 95),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z472,(R (R Z4720 u56 56) u120 120),Z472,Z472⟩,⟨(R u28 Z1420 28),(R Z5488 u86 86),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u43 Z2245 43),Z6910,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3220 64),Z7584,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4898 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u64 Z1640 64),Z5755,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2476,(R Z7054 u16 16),Z2476,Z2476⟩,Z3531⟩⟩,⟨⟨⟨Z182,Z3886,Z182,Z182⟩,⟨Z1022,(R (R Z5090 u78 78) u86 86),Z1022,Z1022⟩,⟨Z1956,Z6304,Z1956,Z1956⟩,⟨Z2681,(R Z7305 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z357,Z4494,Z357,Z357⟩,⟨(R (R Z1224 u23 23) u56 56),Z5306,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R Z2098 u120 120),(R Z6766 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u107 Z3044 107),Z7429,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1468,Z5662,Z1468,Z1468⟩,⟨(R u107 Z2277 107),(R Z6930 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3321,Z7640,Z3321,Z3321⟩⟩,⟨⟨Z812,Z4925,Z812,Z812⟩,⟨Z1746,(R (R Z5803 u56 56) u120 120),Z1746,Z1746⟩,⟨(R u113 Z2512 113),Z7160,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32692 ok32692)
