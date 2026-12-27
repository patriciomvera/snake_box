import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s10996 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315431437) (lf 3318163) (lf 801734202898137130)) (node (lf 711647915559436422) (lf 15101272265) (lf 774708755769425936) (lf 711647915559436422)) (node (lf 57727649128457) (lf 16443580645) (lf 16912728188) (lf 57727649128457)) (node (lf 12685090981) (lf 1144046262788341966) (lf 139654083772444) (lf 12685090981))) (node (node (lf 1409359877) (lf 7583965263) (lf 3162407) (lf 8707628904894762926116)) (node (lf 1220629) (lf 2056347) (lf 94568940027948) (lf 1220629)) (node (lf 1053936882281627786) (lf 108807456308923179341512744) (lf 16107618416) (lf 1053936882281627786)) (node (lf 16711622839) (lf 66528306045013) (lf 1117009268706312276) (lf 16711622839))) (node (node (lf 11208302727) (lf 8855446076609906933904) (lf 3375445) (lf 8707664936990316838954)) (node (lf 8191075032088930599054) (lf 778319) (lf 136349106503696) (lf 8191075032088930599054)) (node (lf 130304812884139) (lf 16040960235) (lf 138552693194836) (lf 130304812884139)) (node (lf 12953518240) (lf 16577781943) (lf 10738565132) (lf 12953518240))) (node (node (lf 11476885643) (lf 1777863) (lf 3506545) (lf 8707800059272789360708)) (node (lf 1466531) (lf 942183) (lf 1144052853481898000) (lf 1466531)) (node (lf 352295) (lf 139104127590573) (lf 131951999451164) (lf 352295)) (node (lf 4899528711) (lf 1711436586065756252) (lf 12617613324) (lf 4899528711)))) (node (node (node (lf 1138821) (lf 12249124504285802479628) (lf 3227913) (lf 936842191719497770)) (node (lf 927828394321764486) (lf 1007709) (lf 1597598) (lf 927828394321764486)) (node (lf 101716168335497) (lf 15906676933) (lf 12215222316) (lf 101716168335497)) (node (lf 12684927125) (lf 13577312605488510795824) (lf 113262583857230) (lf 12684927125))) (node (node (lf 13221568645) (lf 7584096337) (lf 3547567) (lf 8707664933691781955620)) (node (lf 14295408773) (lf 794717) (lf 107214598897704) (lf 14295408773)) (node (lf 26941055131685) (lf 136904835915977) (lf 14228652116) (lf 26941055131685)) (node (lf 12953526441) (lf 16980582645) (lf 1728700) (lf 12953526441))) (node (node (lf 40134926016521) (lf 1990867) (lf 3490133) (lf 129753781469226)) (node (lf 999886538786652302) (lf 1826975) (lf 774698303697944592) (lf 999886538786652302)) (node (lf 1062952877763674252) (lf 16846250155) (lf 138553498501216) (lf 1062952877763674252)) (node (lf 1663171) (lf 1121531563521933528) (lf 8707601870102859120652) (lf 1663171))) (node (node (lf 24740957921293) (lf 1630359) (lf 3252619) (lf 24740957921293)) (node (lf 10847144904496058220550) (lf 1876163) (lf 1572892) (lf 10847144904496058220550)) (node (lf 7583703057) (lf 1135039063399415980) (lf 139649519812636) (lf 7583703057)) (node (lf 57729259970569) (lf 139104664527037) (lf 134149814779916) (lf 57729259970569)))) (node (node (node (lf 1335431) (lf 100949364644900102929465358) (lf 3293461) (lf 11409817642)) (node (lf 26939175837705) (lf 1007643) (lf 1597622) (lf 26939175837705)) (node (lf 828755251310133384) (lf 7047274535) (lf 123156845821996) (lf 828755251310133384)) (node (lf 1098981675118133396) (lf 1085498367919587536) (lf 138551351296124) (lf 1098981675118133396))) (node (node (lf 11074183301) (lf 132505178595529) (lf 3457353) (lf 846770199574429734)) (node (lf 12282159239) (lf 6241820701) (lf 116561320345684) (lf 12282159239)) (node (lf 59926403964965) (lf 136904835899561) (lf 16913006716) (lf 59926403964965)) (node (lf 1414197356559417370) (lf 16980549861) (lf 639585917098639368) (lf 1414197356559417370))) (node (node (lf 9740205152083120300036) (lf 102762089264516544363790356) (lf 3375457) (lf 16375513136)) (node (lf 123708011454609) (lf 1585320401457315920) (lf 1116979578671136784) (lf 123708011454609)) (node (lf 3288686607) (lf 8389533805) (lf 138555109113976) (lf 3288686607)) (node (lf 117111478853765) (lf 1121530463204868280) (lf 8707628891700623392780) (lf 117111478853765))) (node (node (lf 774698310208405636) (lf 5973385289) (lf 3375485) (lf 774698310208405636)) (node (lf 8486322021408760414342) (lf 1990891) (lf 2080796) (lf 8486322021408760414342)) (node (lf 1378164161560985618) (lf 7584211023) (lf 131954281152540) (lf 1378164161560985618)) (node (lf 128107132035209) (lf 1139548160517701820) (lf 12617629710) (lf 128107132035209)))) (node (node (node (lf 1335443) (lf 8781650092016033906830) (lf 3440925) (lf 16375873652)) (node (lf 114908697059469) (lf 1810587) (lf 15033983072) (lf 114908697059469)) (node (lf 1400875) (lf 15638257831) (lf 17047060524) (lf 1400875)) (node (lf 1107986675685179542) (lf 9224480056519836713138) (lf 1135043456143425656) (lf 1107986675685179542))) (node (node (lf 1006706695) (lf 132506252353737) (lf 3490125) (lf 801734195516145706)) (node (lf 1279038238836817932) (lf 15101305045) (lf 94567664025616) (lf 1279038238836817932)) (node (lf 59926672416781) (lf 9150666052579048063144) (lf 136352864600136) (lf 59926672416781)) (node (lf 138551351550124) (lf 16712130743) (lf 78074720927756) (lf 138551351550124))) (node (node (lf 900812294115631236) (lf 9003002017000365523092) (lf 3178857) (lf 13960183888)) (node (lf 417827) (lf 1013431976714764448) (lf 9150359758868735950864) (lf 417827)) (node (lf 7449485351) (lf 139104396091627) (lf 12886196252) (lf 7449485351)) (node (lf 8412670170696942895236) (lf 17114816755) (lf 882782497342357516) (lf 8412670170696942895236))) (node (node (lf 94567664820356) (lf 8120901705) (lf 3506557) (lf 94567664820356)) (node (lf 57727649128487) (lf 7315726437) (lf 13423067208) (lf 57727649128487)) (node (lf 16443187379) (lf 140203773485263) (lf 139651399090204) (lf 16443187379)) (node (lf 8560262142083443769480) (lf 140204511707358) (lf 9932505108) (lf 8560262142083443769480))))) (node (node (node (node (lf 155655) (lf 12249124504285802479684) (lf 3350935) (lf 828755800662409258)) (node (lf 7600770206283894702214) (lf 16711950553) (lf 107215269789712) (lf 7600770206283894702214)) (node (lf 101716168335525) (lf 15638241477) (lf 2080926) (lf 101716168335525)) (node (lf 12685090965) (lf 1974385) (lf 139654889177116) (lf 12685090965))) (node (node (lf 4630683653) (lf 5436465169) (lf 3244337) (lf 801730896981262372)) (node (lf 46731190509587) (lf 9224371956932425629850) (lf 12886196259) (lf 46731190509587)) (node (lf 1053936882281627786) (lf 108807751488355205487591464) (lf 16912924796) (lf 1053936882281627786)) (node (lf 106115288719529) (lf 13724918087124272316500) (lf 1117024661869101168) (lf 106115288719529))) (node (node (lf 11208351879) (lf 696403) (lf 3391829) (lf 1044938479052324906)) (node (lf 999887088878043286) (lf 1843423) (lf 138548129792016) (lf 999887088878043286)) (node (lf 103915460010125) (lf 16846266603) (lf 17047388244) (lf 103915460010125)) (node (lf 565315) (lf 2039929) (lf 6272631652368769122316) (lf 565315))) (node (node (lf 13624500363) (lf 2023641) (lf 3277173) (lf 129755526299716)) (node (lf 11611218085) (lf 106994141370981130044981282) (lf 1294364) (lf 11611218085)) (node (lf 7449436199) (lf 1135039063399416036) (lf 136350046027804) (lf 7449436199)) (node (lf 13893181639) (lf 1711436586065690716) (lf 8707800028486463782924) (lf 13893181639)))) (node (node (node (lf 1335429) (lf 12249124504285802430476) (lf 3293449) (lf 1044928582776586282)) (node (lf 1187857) (lf 761883) (lf 13087604776) (lf 1187857)) (node (lf 128105521160359) (lf 15906676901) (lf 12886310956) (lf 128105521160359)) (node (lf 16443220133) (lf 132507192107241) (lf 116561118740564) (lf 16443220133))) (node (node (lf 10000375941) (lf 6510223377) (lf 3260741) (lf 12617809956)) (node (lf 116558232961156) (lf 8389402717) (lf 109964049014856) (lf 116558232961156)) (node (lf 26941055131661) (lf 136904835915945) (lf 15033958496) (lf 26941055131661)) (node (lf 16711688377) (lf 16712114405) (lf 1827004) (lf 16711688377))) (node (node (lf 79791760605864921497911300) (lf 1744981) (lf 3359067) (lf 1062947375842476080)) (node (lf 106113677910161) (lf 12986944728738600517712) (lf 105562780172304) (lf 106113677910161)) (node (lf 1062952877763625100) (lf 15772246187) (lf 136355548954736) (lf 1062952877763625100)) (node (lf 1613893) (lf 1121531563521933496) (lf 90169349013516) (lf 1613893))) (node (node (lf 1946296333) (lf 2023575) (lf 3408249) (lf 1946296333)) (node (lf 127005875314855) (lf 1876131) (lf 14227767324) (lf 127005875314855)) (node (lf 62125695672337) (lf 1135037413930598572) (lf 109964048269340) (lf 62125695672337)) (node (lf 99135754527527676485877828) (lf 1139548161054703836) (lf 765699907113009166) (lf 99135754527527676485877828)))) (node (node (node (lf 1597575) (lf 131405666967695) (lf 3326229) (lf 1540256)) (node (lf 44533509398537) (lf 104576584825608356753915930) (lf 1597632) (lf 44533509398537)) (node (lf 1044936279962468516) (lf 16040927463) (lf 131952938975276) (lf 1044936279962468516)) (node (lf 828762948696850582) (lf 132507124990184) (lf 1117002669354844232) (lf 828762948696850582))) (node (node (lf 13221666949) (lf 132506252353743) (lf 3375437) (lf 93469628776486)) (node (lf 819742003734659206) (lf 1024093) (lf 131954483134576) (lf 819742003734659206)) (node (lf 59926403964941) (lf 136905372803273) (lf 2080960) (lf 59926403964941)) (node (lf 12953559213) (lf 16980549845) (lf 765699906710355976) (lf 12953559213))) (node (node (lf 756683911430455428) (lf 9003002018649834406084) (lf 3408225) (lf 12617924658)) (node (lf 105563922088080) (lf 123709622460577) (lf 7379472327789397770256) (lf 105563922088080)) (node (lf 7449485355) (lf 68727060930605) (lf 17047683192) (lf 7449485355)) (node (lf 1026937276696404162) (lf 2056315) (lf 9002776796880513089548) (lf 1026937276696404162))) (node (node (lf 774698310208405636) (lf 8120901717) (lf 3391869) (lf 774698310208405636)) (node (lf 1035927981061849222) (lf 1925315) (lf 11544018988) (lf 1035927981061849222)) (node (lf 16308953267) (lf 140203907735787) (lf 136352327729180) (lf 16308953267)) (node (lf 8560262142083443769540) (lf 1139544861982818492) (lf 8781587005880947834894) (lf 8560262142083443769540)))) (node (node (node (lf 1597587) (lf 1712209) (lf 3473693) (lf 765702099828031524)) (node (lf 114908697043081) (lf 2056403) (lf 16644595832) (lf 114908697043081)) (node (lf 368683) (lf 16040911015) (lf 1573046) (lf 368683)) (node (lf 1107986125593821334) (lf 2007157) (lf 109964049170504) (lf 1107986125593821334))) (node (node (lf 2617319431) (lf 123709085524113) (lf 3359055) (lf 103365501911082)) (node (lf 1279072873654468628) (lf 16980386013) (lf 12886081552) (lf 1279072873654468628)) (node (lf 59926403915789) (lf 8855486620552901755048) (lf 17047289928) (lf 59926403915789)) (node (lf 106115557171361) (lf 17114783987) (lf 765699906978791436) (lf 106115557171361))) (node (node (lf 9597722763) (lf 729171) (lf 3309929) (lf 15570796648)) (node (lf 1351843) (lf 1013431976714698912) (lf 9297933711458680799248) (lf 1351843)) (node (lf 401423) (lf 139104127639725) (lf 109961766567964) (lf 401423)) (node (lf 1026937276495052932) (lf 17114816747) (lf 1062926485121531916) (lf 1026937276495052932))) (node (node (lf 5301739535) (lf 15101272277) (lf 3539325) (lf 5301739535)) (node (lf 57728185999399) (lf 7852630117) (lf 13825720398) (lf 57728185999399)) (node (lf 12685041829) (lf 140203773452495) (lf 139651801792540) (lf 12685041829)) (node (lf 1663051) (lf 140204243271902) (lf 765702107344224292) (lf 1663051))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12249052440094292082700) (lf 3514795) (lf 103365502828586)) (node (lf 927820697673220230) (lf 16711885001) (lf 1597468) (lf 927820697673220230)) (node (lf 92919941079177) (lf 15638241445) (lf 94569274638376) (lf 92919941079177)) (node (lf 16443220153) (lf 62129722695729) (lf 1116987276192055340) (lf 16443220153))) (node (node (lf 10000343173) (lf 53331750412305) (lf 3162419) (lf 103365099257892)) (node (lf 46731190509573) (lf 1810525) (lf 12886196291) (lf 46731190509573)) (node (lf 128654337392778) (lf 108807751488355205353373736) (lf 13423345736) (lf 128654337392778)) (node (lf 136902151184567) (lf 13724936101522781798484) (lf 1135043458425127032) (lf 136902151184567))) (node (node (lf 11208417415) (lf 1745107) (lf 3424597) (lf 12617859114)) (node (lf 999887088878043278) (lf 1827023) (lf 17046831120) (lf 999887088878043278)) (node (lf 1062952877763674276) (lf 15906726059) (lf 131956428636256) (lf 1062952877763674276)) (node (lf 1614019) (lf 66528306077753) (lf 738667307924226060) (lf 1614019))) (node (node (lf 7453250302387237781643) (lf 1777815) (lf 3309941) (lf 7453250302387237781643)) (node (lf 15369314469) (lf 1892581) (lf 11543085084) (lf 15369314469)) (node (lf 3288702993) (lf 9298240007368016167084) (lf 138549069316124) (lf 3288702993)) (node (lf 1646665) (lf 14020088513050675347548) (lf 127552744914956) (lf 1646665)))) (node (node (node (lf 1597573) (lf 100949364644900102929465414) (lf 3178773) (lf 1062942981286101034)) (node (lf 9346855575561) (lf 1007691) (lf 11544059948) (lf 9346855575561)) (node (lf 128104447402121) (lf 16443547845) (lf 109962706092076) (lf 128104447402121)) (node (lf 16443220117) (lf 132507192107217) (lf 131954281529456) (lf 16443220117))) (node (node (lf 11074117765) (lf 7583965201) (lf 3408201) (lf 129753378816036)) (node (lf 12282159251) (lf 6510321693) (lf 113262583898190) (lf 12282159251)) (node (lf 59926672416811) (lf 136905372803301) (lf 16107700336) (lf 59926672416811)) (node (lf 136902151184553) (lf 16712114389) (lf 13154017348) (lf 136902151184553))) (node (node (lf 9740205152082650513412) (lf 64327135043605) (lf 3391835) (lf 1540144)) (node (lf 123705863954577) (lf 1585320401457348696) (lf 774706006990356496) (lf 123705863954577)) (node (lf 3288686631) (lf 1941613) (lf 138554572243056) (lf 3288686631)) (node (lf 5704851525) (lf 1121531563521802424) (lf 765688905688498188) (lf 5704851525))) (node (node (lf 3020038157) (lf 9076798002143725928598) (lf 3449251) (lf 3020038157)) (node (lf 1035927981128999074) (lf 1925351) (lf 16643981340) (lf 1035927981128999074)) (node (lf 11216124826914660876304) (lf 1135039063399366828) (lf 113262583201820) (lf 11216124826914660876304)) (node (lf 99135164195684672269221896) (lf 1139548161054703804) (lf 7674593210272011567118) (lf 99135164195684672269221896)))) (node (node (node (lf 1335435) (lf 8781650092566125297862) (lf 3375389) (lf 13154648132)) (node (lf 79724190736521) (lf 1810635) (lf 13423370312) (lf 79724190736521)) (node (lf 1044936279962468488) (lf 16577798375) (lf 136350985551916) (lf 1044936279962468488)) (node (lf 1107986675685277862) (lf 132506990739664) (lf 1117005967889727566) (lf 1107986675685277862))) (node (node (lf 13221798021) (lf 123709085573265) (lf 3391821) (lf 801731996492890150)) (node (lf 1269787) (lf 761885) (lf 138551351337084) (lf 1269787)) (node (lf 26941055082509) (lf 136905372803241) (lf 116561655005256) (lf 26941055082509)) (node (lf 16980123837) (lf 9298276040563618513108) (lf 12617580552) (lf 16980123837))) (node (node (lf 900799099506311300) (lf 8117540287063797563540) (lf 3514795) (lf 12617973816)) (node (lf 123156108132496) (lf 1013431976714764496) (lf 7600833256674315042832) (lf 123156108132496)) (node (lf 401447) (lf 7584194605) (lf 17047715964) (lf 401447)) (node (lf 954873085387358340) (lf 1024123) (lf 93467883945996) (lf 954873085387358340))) (node (node (lf 94567664820362) (lf 6510288969) (lf 3416479) (lf 94567664820362)) (node (lf 1384489) (lf 1990819) (lf 1491102) (lf 1384489)) (node (lf 1089971177395601554) (lf 140203907735783) (lf 138551351017500) (lf 1089971177395601554)) (node (lf 7969930299079227113608) (lf 1148555360443678942) (lf 765699907515662356) (lf 7969930299079227113608)))) (node (node (node (lf 7158066364012550996100) (lf 5436465225) (lf 3490077) (lf 6567806592340562624548)) (node (lf 114909770817677) (lf 2056395) (lf 16913031292) (lf 114909770817677)) (node (lf 94569476931722) (lf 1908841) (lf 14228570196) (lf 94569476931722)) (node (lf 12953526455) (lf 66528306159701) (lf 1117002671636545608) (lf 12953526455))) (node (node (lf 9597689991) (lf 132506252353681) (lf 3457359) (lf 1098971775351783466)) (node (lf 1279072873654468620) (lf 16980353237) (lf 123154966773776) (lf 1279072873654468620)) (node (lf 95119232770189) (lf 9150666052579047833768) (lf 136353267253326) (lf 95119232770189)) (node (lf 12953551032) (lf 17114783975) (lf 87970325856268) (lf 12953551032))) (node (node (lf 11476770955) (lf 974919) (lf 3285391) (lf 15839232108)) (node (lf 1368227) (lf 1013431976446263456) (lf 1144008873016131600) (lf 1368227)) (node (lf 909361) (lf 139104396091621) (lf 113260301500444) (lf 909361)) (node (lf 5302198343) (lf 2072701) (lf 9395634188) (lf 5302198343))) (node (node (lf 113810124972175) (lf 14564368585) (lf 3383707) (lf 113810124972175)) (node (lf 31339370061861) (lf 7315693637) (lf 16107421808) (lf 31339370061861)) (node (lf 12685041813) (lf 1080995317913796814) (lf 139652204494876) (lf 12685041813)) (node (lf 647243) (lf 3285391) (lf 765703206855852070) (lf 647243))))) (node (node (node (node (lf 1106053) (lf 12249124497688330010636) (lf 3178761) (lf 882798996190953514)) (node (lf 927828394321764490) (lf 761931) (lf 1335454) (lf 927828394321764490)) (node (lf 128104447402149) (lf 16443613413) (lf 109962437656616) (lf 128104447402149)) (node (lf 16443187365) (lf 62129722499121) (lf 109964048973896) (lf 16443187365))) (node (node (lf 11074084997) (lf 7583965257) (lf 3359035) (lf 11006246948)) (node (lf 1243039678052057092) (lf 6510321749) (lf 100066833752104) (lf 1243039678052057092)) (node (lf 1417261) (lf 136905372803303) (lf 13825998926) (lf 1417261)) (node (lf 136901614297257) (lf 16712114419) (lf 9298276037806919712880) (lf 136901614297257))) (node (node (lf 13356032135) (lf 1728707) (lf 3473749) (lf 9003074050948594499626)) (node (lf 999887088878010510) (lf 2089183) (lf 86871082500112) (lf 999887088878010510)) (node (lf 1062944631225090188) (lf 16040943787) (lf 136354475212896) (lf 1062944631225090188)) (node (lf 1630403) (lf 13872496543863466164312) (lf 846766899294666764) (lf 1630403))) (node (node (lf 1155085) (lf 2023623) (lf 3342709) (lf 1155085)) (node (lf 8412490009117514285188) (lf 1925349) (lf 1490972) (lf 8412490009117514285188)) (node (lf 3288670225) (lf 1080994218402152620) (lf 1080958476085461020) (lf 3288670225)) (node (lf 57729796874309) (lf 139104664527069) (lf 129751768203276) (lf 57729796874309)))) (node (node (node (lf 1138823) (lf 100948774286038799349235726) (lf 3277077) (lf 1098971778305130538)) (node (lf 26939175854089) (lf 614427) (lf 13087637548) (lf 26939175854089)) (node (lf 128104447385737) (lf 15369543845) (lf 116559775957036) (lf 128104447385737)) (node (lf 1098979476094877844) (lf 132507192074449) (lf 136352328040568) (lf 1098979476094877844))) (node (node (lf 13221601413) (lf 123709085573321) (lf 3424585) (lf 6567806593440074252326)) (node (lf 12282224791) (lf 761941) (lf 116561118781524) (lf 12282224791)) (node (lf 24741897609229) (lf 132506789388489) (lf 16644571256) (lf 24741897609229)) (node (lf 417835) (lf 139104664461525) (lf 76974940848136) (lf 417835))) (node (node (lf 9740205152083120300038) (lf 102762974726248130400632900) (lf 3318163) (lf 13153894448)) (node (lf 123708011454623) (lf 1585320401457348688) (lf 105563720646672) (lf 123708011454623)) (node (lf 401451) (lf 7584194667) (lf 17047617648) (lf 401451)) (node (lf 97926681115941660810297348) (lf 1121531562716496056) (lf 846770197829599244) (lf 97926681115941660810297348))) (node (node (lf 3020136461) (lf 6510288981) (lf 3187075) (lf 3020136461)) (node (lf 1035920284480454790) (lf 1892547) (lf 16912449564) (lf 1035920284480454790)) (node (lf 1466419) (lf 1957999) (lf 116561118134300) (lf 1466419)) (node (lf 128107132035269) (lf 1139548161054572732) (lf 7674611224670521081870) (lf 128107132035269)))) (node (node (node (lf 1597579) (lf 8191291231262545068174) (lf 3391773) (lf 15839002732)) (node (lf 88520417992845) (lf 2056413) (lf 13826023502) (lf 88520417992845)) (node (lf 1044936279962452104) (lf 15638257863) (lf 138550008840236) (lf 1044936279962452104)) (node (lf 1107986675685277846) (lf 7852679219) (lf 1117024659587399792) (lf 1107986675685277846))) (node (node (lf 7231862348606289805445) (lf 132505178595473) (lf 3457357) (lf 12617826342)) (node (lf 237595) (lf 8389369885) (lf 9663905808) (lf 237595)) (node (lf 59926672416805) (lf 9150666052579048063176) (lf 131954818023496) (lf 59926672416805)) (node (lf 16980091053) (lf 17114800375) (lf 114358336749576) (lf 16980091053))) (node (node (lf 900812294115631238) (lf 9003002018649834406036) (lf 3309923) (lf 13154877508)) (node (lf 319523) (lf 8302034753247350751392) (lf 8855211853688846254096) (lf 319523)) (node (lf 3288653839) (lf 8389500973) (lf 94568603549724) (lf 3288653839)) (node (lf 1026930679425286276) (lf 17114833147) (lf 103363488645132) (lf 1026930679425286276))) (node (node (lf 94567463469188) (lf 8120967257) (lf 3441021) (lf 94567463469188)) (node (lf 57727112241189) (lf 8929278100447367282850) (lf 1573022) (lf 57727112241189)) (node (lf 12685090995) (lf 140203907735759) (lf 17047224348) (lf 12685090995)) (node (lf 8560262138234951729288) (lf 140204511772894) (lf 10738630676) (lf 8560262138234951729288)))) (node (node (node (lf 872488965) (lf 6510223439) (lf 3522845) (lf 846770199440212004)) (node (lf 3422724115) (lf 1663131) (lf 2080963) (lf 3422724115)) (node (lf 128654404575394) (lf 66528037642313) (lf 15033876576) (lf 128654404575394)) (node (lf 12416639145) (lf 68727597867093) (lf 1117005970171428942) (lf 12416639145))) (node (node (lf 10134560903) (lf 1080978823360086160) (lf 3490127) (lf 11408900138)) (node (lf 1279072873654419468) (lf 794719) (lf 131951059927056) (lf 1279072873654419468)) (node (lf 130303739125925) (lf 9150666052578913616040) (lf 17047339086) (lf 130303739125925)) (node (lf 12953551008) (lf 17114783927) (lf 1062937482385784844) (lf 12953551008))) (node (node (lf 11476787339) (lf 1777875) (lf 3482023) (lf 15973449838)) (node (lf 1400995) (lf 843877) (lf 1080969473349779472) (lf 1400995)) (node (lf 7449485327) (lf 139104396091565) (lf 116558836432924) (lf 7449485327)) (node (lf 6912811079) (lf 14020088513050675347548) (lf 101164465455116) (lf 6912811079))) (node (node (lf 113810124955787) (lf 16711885013) (lf 13087408144) (lf 113810124955787)) (node (lf 26940786647049) (lf 15906709733) (lf 16644292728) (lf 26940786647049)) (node (lf 16443220147) (lf 1144046262788374734) (lf 1135039055815114780) (lf 16443220147)) (node (lf 614411) (lf 3293443) (lf 93469226172458) (lf 614411))))))
set_option maxRecDepth 524288 in
private def p10996 : Prog := (q (q (ReplayFast.packedGroup 6 0x58431a44bf8032006c343428b8016003434340bf86361a5205cc0b9051602fa114c22b045212fa047c08f0b7100c6018803504a900be17782f306f900ae015802f04a9175e34383fa8a6b017c16d421183fa084223ec14b00bb0174092441184e609e429a42d788fa0b5c1318265082111f614c829708fa0fda2e7c26307ed08ee140823b05b9118615781cd08c1171e1ab83e2862f0c5c2e785c70c75173e09481350b9d171e09785d6862f189430f812b0b8d0c5618b831504d909460e682508a27073434c448f84660b62246c0b7056e02f2137c50f0a1609bc06784f284df1a8c137850b0a22145c28985190d3e123c24681ab06eb0edc1fb837507f511a60d583ca84df1a8c28584e504de034425c851707060da4234426f84de1a8e28486a18d16146234fc46d0a2909be28784e50562144428b826f08a611cc1ea835107c51a7614a82c48d37068c0de464f86ee085217bc3f707f619dc1e783db07b20c4c18082f68bf3193c12685f886f70dec1bc82f688c3093c230820a8d330abc21f8461049d0c3618681d288ef11dc22a435d83c60852146c28d04110d661ae83588d2f07f414941d5805e0752106c1dd04191a5602180f2841f01ec1074693876e0f3a1e6c3b707991a4604b82168d1f0f5c33dc3b707e919ce19882f686cf0d041b3402984f600a2089c041022519c6140823905b9199619a83ca87bf11241ef407380b601ca23ec26b018511d605783bf032d11a603a835100d6179a221c443049d118e0ee820e803b02c400e44618856111a22fc453059510162028460886b07ac21a820287130d441c441d7861a075a22ec28305b9115e0fe820e85c70f5c1644005800a0b8a227c3bf07ed0f1e18181d684bb09741e3444d857209ec162425d84ba07aa225c3d707e908360fe820c886f00cc0eb40ad8606074a014c2b905ad0096012802904a90076056801c844308841a88203041a10ec2194431855619c2118c23108c50b4615f867a82e30afc16840d981b205c2107c2c1041d093e121824e859f0afc167420d85820832108c2c10421102623484088857117c21b40e988ea03a2149c47d0525109e23e84268817113c20542e388ae0b8a149c44b052503a6226829281af035c07442cb857e0b2a1f4c0dd07d1100606e840087f3037c215437f81be10c216dc0df06fd074e0e281d283b307140ec406181be0182073c0db01cd03c606e80f081e70374079411d81be047216cc2c305b50b5e16182d885ab0b0c16b42c585860b52077c0dd01dd03b606e80ec84b3091412c4255848a09520eac1c503a9075e0e281d6842f0b1410b42dd85860b72092c0df0249047e06f811e8243037c0904215858a085210cc2c504310fd616383f485930b1c1fc417581c205d2063c2c9018d030616480c081870b2406140c5859203121fbc2c707ed0fee16383fa87570f5c22e424987760922031c0df00c50dd61ed83d906ea0c9c1d583ca81930b24064447987ae10921acc3590d0d115615b83e080b30adc02c443988f2115421c4449889211e221ac67308690f361e683cf074e0c9a166c2bf059911b61cf842f87aa1992214c46d085d107e214841e8cf30aec33c468d85761a12232c2c308c919e616180cd0cf1105e2298475082e02f2212c2c908490946121825081a708f40694677876e0f321ffc1cd03d50016002844f07fd118e0f1867688931154224443b88fa10ea0cac26508c5064e0c9826b0329107620e845508f11a2e1df8683858e1a0a05dc0a10175199615f827705561992344c243039a093a343c3bb077a0bda342c2c304720a0416a443d88be10f2341c3d707ed1a061d982bd07dd19fe03585c08cfb01ac2df467b84ee0ab41664679847a0b6a0e7c245039d19de1bb821488230b1c06182a107ed0e661ed83d905ed092612483d90731095e122825684a70914129432d86820e2c2084059816e02ea02bc057000e0162193c32d064d0eae1d383ab05ed0f861ea83e086e70dcc1ba82f68ceb0a1419983ce88e711d42394443888619ce23a842c8ce30f84337c46f04dd111623684448ccb0f84166846f8cca11ca193c3b7058e0c9c17b83db06e60fd2233c475082d119615d82d888c709ac1e6445d858e0edc1fb436d85860db21d6c3b704ff0eb413f83cc885701743374425877e0fda210c2ff0671104617f836687d30c64208407987d20c1c1b5407580ea002403c4403850a09b2169c26104c60b4a0e7c2b904ad070e0e1824d039d0f46201846687970f2c13183d08823010c07943f388de109207dc0fb08c90fb61f6829707e5076e0e281da881f10ac22e846287fb027c21583fd081e029a200c04301dd0d2e2378420864b071401a830f03ad03ee20084108007036407d8325000605c2091c0db006a0c3c07340638696018c091466f868e04821b6c2b904f60b5a1b4c36905ce0db2336c303066d022618483ea810f021c00780888863017c1a2812485a70b0c16983f5053a085219fc45f08610cf619f82e5067919ae161828305b119a61a3837c864b0c44074432388ea110a16fc32505be0c8a333c44508da1062332c47508a510fe0fe8204880b101421f438185020b0c1178381052a0b521c0c1e3058608bc10b437f868e0492176c38105da0dfa030c06102450d6e1808336854f0d6c1b082f684df0afc13782a70599) (q (ReplayFast.packedGroup 6 0xb407381230c16181c0f481010a0d00b61b185fb0c0a062407a83630bf60d340318359005a18140c5860f05f6009c2d985f50042014c30381d9049605ec0c086010c06027c1cb80a7081a104c06b83d10bfa0e8c083835c80e70ff40bd860080a700841b185fb0c0a062c30782fb06ae05ec06c8600804f0d8c2fd834d024e009c086860b05f2018c2ff83590c0a014c08285fd02ae17ac04a807280a7049c0c5860f00c60d64086860b0246181c0bd8189030218042fa8603072e008c1e2827d03ce182404d835a807300fc0294001809a000401c808b00e617aa1b1c1310c210d86126861486bf01b403784b686bb0f14305435b824e018c03a83598b7a16fc09685ba859f0ab405b8069082e0b3a1a9c281045e1a741ae404380860212108c1fd04210d260688028868710e41f140a9835619da015c0a900550cf614180cf05b90ce60678464862b0ad403582f685db02dc14942e784f20e7c28942e186060f22169c3b705a619aa00ac0e101ba064a008c011002a0212099c1330c350af608f861d07e909a619d83390772100a0ffc2b703fd087e15c802503ad05c610f817104d21142154c3b707f509f612681c3081e0e8a0a1c2a1019103ee066823a818308d406040e78286039a06cc09f049a0e5c05380fb0749021e05f831b010e00bc176837d084a0b9c1cc40d786960fcc06b82e101b1012e159806b08be123200fc039003e0234025402b84fa00aa14ac41508e2016422a80a10629047e1a4811e84d30b04154869684630af41eb83ea818301f411880cd052a0a6410b826901810cde11e845c816302c40cb432380220054040425985560962118c0cd04610476138811c861f11bc1f1425987aa07fe1a983e2800b07fc002425784ae096413e832484ab09541fb41d9861e076205dc0bb04ad0c561cd81ce83db077410e81ec85e30c7c0fe82f08613111423b430786120c1c12942d3852e0fda153c2b706ae074420e83e284bb0e7c12e41d1856a01bc05e403780d202f2018c1cd054e0832015c1d1004a00ac0188036842b0b4c1bb8233052a0a5c10a826707e907d61a882b700d608b405e841b083e10ac23d81f4841b087410642cd84ee0aac16641cb883a02f20b7c1cb02dd0976113825c854f0a9c18a4317839a0c5212ec2af039a0c7c12e431584e60abc127425d84f20972185c22707fd0b16140822f05890976127844706460cfc235825c85ef088c21f42f183ba10d2172c35106aa136a16bc2e506f9073e13d81ce82df02840b741f386120bfc0f942d5845a01b41aa820885a70ddc119848f05a60b12028c1fd00a1091e1598246854f10f42234287862a0cda0f8c1f10679075e13d81cf03ae05ba0b5c35502d601b42ed420b86aa185a103c207050e082a14fc11702220c641ad428d83de0f1a145c26304ca065a01ec03d00a50a262a181cd0a7509b617382f1076909461df83fa8227044c08b424787aa171a089c11300a908461ab806d041106461168371042210140c8421186e208420fcc007001202020fac3e305120a320edc1c7048e09b2074c1f903ea0c0c0ed405184860abc074404f888607aa000c04f00020142118c23505aa09841328217053e030208ec2af04a104560d6811480bf017c08e41b1850619da061c0af0185061e163823082df09ec0c34147819e0b5a08cc16f036204640a4817b028d09561de83bb07320dcc164422183fa0acc110423784f60ae41294115866a04520dfc2370392071c32741af815e0662090c12106c60d0c1fa4191845a0e220c3c2b904a905e6195867282eb0a0c1db82f681cf0c1401680e6821f0c64076410d860a043c01380e68083043402040f18b1607342c34041863201040784161863203ba06bc03b01ad04fe18d840082430d041b140f984e2118207bc2ff060e0f2203fc47d023d017634183bb036a03dc03f801b00ba1a2c0ba865281ef017406f80dd01c2058431781550c7101c6005801500e101fe1eb81b502f20b9c164868307760ef40de81af035203dc0df826704d60ec41f783ed052a0a6415d82a706b20df407c807f027e0fe4326862b026a178203fc0d50322032403f812082f31a0c1eb82c9036a06f40d781a901ee01743438341068e0fb40a280f902f216e207bc3bd0776061c1f68341054e03da0d7c1b507ae1a020c8c075062d04fe0df8317013a1a4202ec05d07ae0b240da861d0c4501de00b800d00ed03e613781be81ef0c2c14580e680bb06d434183bd07760f5c345805d07e203dc06f8491054d03de345868307760ef40da83d700ba0fc407c819107560d7c21083ef027e06bc31883f1075e187c07b84a709520a9a0c8c0dd01e2004c15340f9835206f202ec16f036a1a0c1de83bb0c4a017407c82a7027e0fb207cc05d036a03e409fc187037903e602e80e30d161a0c1de801301e206d41d583ed027e0d7c21083af035e18ec31880f90951017615e816f036a0f5c164868300ba0d041f38361051612fc0c8405d836a0f5c164814502960d1c02e4625857a036c06f862507ce0512312c0db0032002c0c8c0ab0321188e0d78644875f06bc3214089857a0ebc044825288bf119c22f42a38c4e172c09c862c80c7185c099861080c3018c1a38061054518761a3811e8b7316e430e864b025218a230ec12d0262188a2dcc6410c7204dc30e4161829e) (ReplayFast.packedGroup 6 0xe4c3268385008e17c4071850b022a04e426f80970bc1011e32f815f0c99010e0208043068e01fa021c15d0c99003e32680410246003c0ae40418cba16ac2d4812300860e0c020864d070a196c08380928083010c1c186450cba048c31581310c9a05141c383850a16196432d80c70a16141407e80ff0caa16d402081a503e1010e0918043008e02fc08181bc817f011c0218645024619340a9865f017e031e08581bc817f02fc08481bc817f045c0ab81a3017e17c2049c305008b011408740438c8a048c0238141020e041432680c70b6a142c0ab81490be2079c02183950cb2024c04b84de82831974322862b0262051428540478c8a048c3268047027e0502023c20f0c99011618c8161008e0112091c6370c9a048c0a6864c82af0664326412382ae056409185f0808b0114134411f823e0b2209ec13d07f105360a6864482bb057432f41e783ce19320a6c14d0c6d025e04b8612841f079c322414b80ce19740a58201064a195a103c11b09c9053e0a7864482430a0409041ff8ab607342af41f7839a15e20fac10d0ab907ce1a8859083d307a42b383570afd07a61a883550135079e0a9865e8313062c0c4825683b714a41cf852e83ab08d42f181d50cc107661aa83570a9905462248098828305442f841238a6a197a075c3c101d5038605783bf01c102d62e780b481c3048c07040f3828203ca0e9c19d0add072e10e82e6825b04b414341c982fa05fc0e741c7830606140e7418183fa087423140bb80d606040fa40b5853202d405d41af819a00a20d0c3b9034209fa08ec06b023a02e20d3c1a70cc9066e0ee821d0876115a0c7c0cd0185048e0bb819a81c30efc0d740198392048a005c0e10016006406d80ab031d06fe0ce8528824308bc16e40f7876e03dc090419d833a15042a1868b0a390676275851d016e06741ea82a7037e143a0b3c16704a906c630e811f0cf500de1ea82b703fe107401b40c38362030a000c11b0001046608c818e838702dc01b41bf836606f20d8c2a1084906b605b83d5054d05560aa814f0c6506660a8864482870b2c09dc45308ce02dc0e84137855e050a028c2c100a1034e11381cd040d0006000860c802f005c069413582ca18fa099c63d0ba604e432340ef877206540cc40d381a603bc09d813281df171409885cc81db0a8c09b81350bcd031606284648163064c18d80ed01de0efc0584181845a0d440c04191846e10dc0e7411d8cce04720c0c28f05220d0c1044171816e07d20b4c0b7056e072c22a416787b20f6c1b985d681d703ac0cc4123838e00bc091801306ee08620b1c307072604b6181830104a504ae1db828303620c041e74081827e0942007c31b01de003c16d4017802e04d409c812b0c41005e00b85c90252174200bc12d026e170a009c013002e02020a1c2710d1103760e9830d05c102661cf831680b712cc0b484828087016c04c82130085021e06e8086809708ac025410d82d2043206bc2b301ad013e157804e825f09ec10f4125877e0af2053c3b7014d000e1a08002824706fc017411582ca142a086c07b032104062fc865081e70d1403c40e7845212f4116854481b302dc15340d784460842062c26308950176068823a805f00bc24d80c50932124c24b848501ae017424f40d7893a09dc0e282cd08a611cc23382ad016e0f54246817107c608042d640d38c5a179c0978648818f1914326812d0cb9021610e81fd03ba083a024c23d019a0db201cc425015e050a017c493092e031c045800d002e004c01c8055092a00bc2458049010a01ec0b385b0805f035c063808b001a004c01c8055092e034c112849f018a0bcc00b82ef024a00bc03d80f301b100be0d683b704a2065c017869b02fe199206cc0170026021417982ef022a09041be85ef0bda058c2f940d7818e00e424f80d3076e09941fd81ab079e125c11282f305de035c19a837c81af1254045800d0026015417782e90676122c1c780d68073127c1db83fb093e0edc163828503b6031c045802f050a071400681c70cea0ccc0d6803903ed035e02485b681a7031424c40c7892611fc24881a5009a1222062c4930912051c24f40b3813a01d2053c2830791027e0ee81cd0441025616081fd0526025204dc5090d42145a04ac433041101ce286828100e611941c183690a2e0d4411d84e500ea19f425c407380e619c42b340738ce208ec03a867f09ad018e066833680a70d0416b8366809f09c40e6821d03ba013a019c0330519013606581c080770ecc11840358026006c05981da805b031c062826b05420fda013c1f30729008e01480d30899008611c844c80070bfc1c583648003046c30283630bf6000430382fd004e07940168189004617d2000c02703ca0d8c2fd8127024603d40108603000216cc08681050c1617fc2fe82f9070a0c44190860508b2062c0bd834b07e6183c300839700050006010860306c617ec000860f03161812010c3630bf60604302400186c617ec01a8127024603d401381e5069a00ec2fe810700c617fc3058359070a0f1430282df0312116c2fa840b0042000201dc3630bf6049c09180f5004e079401d80530bea0084026840700e618040bd860480e7027c06b405386c617ec0c48604805b06240c585f50c1e070c0c5860f049a01ca013c0270b660d8c2fd834d024e018c2ff83590c0a))) (q (q (ReplayFast.packedGroup 6 0x13a002c005037e13dc0108007008206dc01d404180520334013c02100620ad4298852d017612ea002c00509ee03ec003818f019a03040108031004e0f7415d83d7036e031416c809b00a6086c1f5839b00de14b41aa80f90b35009e296853104ba1492002c03105620084013858d094a128c267822d00820f7415d81b70136070c20c841b08521114215800505aa161c0fe808a80830ac405d8590804f009c00384790a35009e25d80310562008429680bb0a6100860208007004206cc013805704de0222013c041004206cc0038147004e161402080210366026c0038215005e00c4023819d089a00a413d82b90692071c0598033052a10ec03584d309aa1204106816706de058a023c041004206cc018802381360e7c125826f00e60c2404c40218082001c10a80310a1606dc01080a700ae011c18e8333096a12ac25684af03ba073410e8271016e0f54028842d03d500862978007042a00c403681bf0042008c02485270a4a12ec03180b880db00c4020850b036e0ad400382150486092c13985310a4e076c16081fd07aa01e420a844108e2093c1f282010919010e29e855100f614e2020c0070082051c0218487008d010e03680410062010c0ce8243036a001c0a3806f056a085405b8599004e16542c9807b87aa0d5c10e809480db01040188043036a001c1e18027033a051c037821509f614040e584f8808701040da8043000d009e0da80270ce10106093800703720f5c346806d037e049c01881b9000e01bc15a868d042a13dc29385250cf2073425d82f700f60102021c127089a00a413d82b9031202cc0214047800e08540178283008e029a045c2c50b110226003866b014e117414b838f0cf5020e058825080c3187408f403d802e062c08d813280270a04162838106a6078c1178379052e0ae40fc832300be004c07483f704de00f434380e5002d010e02182c9023e058c1ed836b002d010e1c6861d002d009e3428297000e008411c8281042a00bc0dd809707ee059c133832f004d00c6003808900620aec16c8043047a08d4232825f07ae06dc16180c500c20f7404d8053000100c60448031009f0b4c0034031811200a40038031009e08ec041855f0aca158c2b0825d0ab5020e11d8029028e15cc2ba81d30ae209742b5404f80620224014804f0abe15942b18561098e09742ad812103e9013e0148007028e15cc2ba84cb03a615c412e810d0ad604842b64031811200a400382150ce2020c2af85650ac615742ad81ff055e09cc1cf81fd043a02640e5804f00621104223831d06de10ec19f842b030207b4101808d069a131c11e83908113010c06684e2810b029c34783a9065a0faa021c043036a13a201dc3d704f600ec044836705c501b613d83b3017d010e00384ef0106156426381b300ea155c03680a3042a010c2ae4083800e051c274406388760212023c3cd064e06140bb8248800f001c2814041833610ca00fc07506d205ac04d4007800e14cc14180cf067200a40ce801f00ba030403185550a7614fc023854e803f020c0038533019e00a40d581b3003e01d428c84c505120102041c4f10a66001c0678029033a090c33582a5067a086c14183390ce208bc2a7853f0aaa13141a882c103fa01ac104843300f30f54176406983b2179a020c06d02ca176200fc30d015a0f2a003c007036a14ca003c0070a6606cc2aa834900ba0102004c29f0121001e0048007003e06cc27081ad09b9007e00384ba801313b4003800909d206d40d984ef098e01741a4801e80ab0f541ef8098803f074c2b4801f0af1002600380090052033425b400980120acc2bb81b303a6033c003805500ba0e7c2bc83e108920c5a02ac07509920d7c2e04009801206d42c14009800e15d40db809b057612dc07d80cd018219e420882d9043615f42c085790af60abc0fb835505e1001e003853300aa00a406784fe800f001c2998055005206ec04581b300ea002403580338bbe00cc0b440098a66015401481b30572062400381bb013601a404d808b00ea177c2e585dd006604a407680a501e61752003c4ed0a66015401481b50376033c226808b036601d403c80a3047208cc04585df0bba00cc2f4818d03ae04bc00380090b5e020c0474033889a0e6c1e28237039e00cc2f2407980da139202ac53300f2022c0d9807500d6170402a853300f206cc0d6826e818f17dc1b0861880f301e427640558a6601e402a40a5811601d404d806d0bd101e629981b5037e14cc04581b300ea15541cf851900da01e2051c36903d2179a002c31f04f201ac15a81cd023a0c2c09b80d3040a029405181df03c20e841ce834f000902e60358415086602e40b7831480f30d5c2f485e704da01e205fc0890321029e1db8283014e06141e74057838e0eb202ac1b50aa100fe06f8016804b0094122805700aa044c01f812c813f05c426c409785d60bd41da800a808301042a94037816e00da049c5a10b3a011c2cf4091846e045c08881ef063219b203fc18302fa065a023c371013d010e123843901ad010629d85190a86007e0a88246801f007c007837f029e193200fc64d02b617c2007c1230cba0104021864d001e03d408381050cb616d41c28047027a178409c809102da108c20485350be2187400f81e50295011e0218123001e040c0de80430246003c083865b0cba) (ReplayFast.packedGroup 5 0xeb40ce83b707ee148c009c3d30861002e00e800703520eb400983cb032a002c195833109ea06741db83f705420e64064801b001a071402f83e901560554080401d8372004e0d9851a80130f0c0038009000a14aa004c0090786001c298400980120f0c00384f680130f0c00384e9078611b40df82ab016e0b342298467017a019c02c80a108a2109c1ea8009069a10bc1cd80070026142c00f80af01c20084040801d01910086071819f0231007e1e180070a35007615080b48027049c0dc80078366001c272800709c600740658012803b030c2734013896e06cc10380610269001e0d98007002613cc06580c30a11004e0d680070a02032c061852280130c3c16640078366001400385170a22145425c82770095001e15a800500de004c2a385510982012c05b83d5057e08ac1ab800904b609d40e880950a721054003853c80270ad400281ad0a92130c13b822b0285002600280e7006e0b3c2a2400780f207ec0c34005800a06d40098009000a001c06882d2802700240028283000e02a41d3839b035604ac0d9802101ee0edc0a382c300ea007401a801f0cd611740098297047e19ec30e837b007a128200fc009000a0a0c00380a9031606ac02b81b304de00fc0ba40138012001c002866b052e19ec0d98075050602a40c580a700420794009832900e619a400b401d800a06cc03a80090506001c054839b00ae094430e82d3007a09ba004c005036a001401880090692067402e80210366007c28a801d0a2a0da42a580b7056a01bc12185390086073411381d4803f00140d98031001200841b48349033a0ad402e8023003e15341ab839f00aa14da00fc0d10415002600281b5001100761ab83550b4d00260028007028e008401881b3003e001c0028027005206ec0e4801d089a08bc01082b903120b0c13d80250012020c019401d806200140d98021000e051c00e801f89a2165c03a836902d6027c00f401d800e00840028027005206ec0d981c900ea0ae4226823f00560074019c521000a06cc0138007028e00c4019803b00de133201dc0050366009c01982e500ea00841b485e6806700c400281b300ea008401481bb00d600cc00f401d805e094422783bf002a065c0c9829d0542007430e808700c9009e002819d036600c4010807506d2009c01d4013800a06cc03a8007028e004c090403b80461452013c06f00d1001600280270a5e06dc00383d705760212013c027000a001c020804700ae00ec2c540478b1e06bc0df4041804e001401080070496010414183b701ee011c06e803b0b1a03c40f98662808f009c07d84f68083168c2c785a501f60304049403b819a)) (q (ReplayFast.packedGroup 4 0x40da84e9000600040da81b70a1614bc09d82d0800700040da83ab0a6500060008555000214cc00181b300021462001c00107aa03642784001801a001c0008003000e00640d5848706e9000e0d981b103560eb41db83f7009a0a841548377005e0dd406d801100e200b4064826f04ca005c1c586928003003400381ab075a06740d98009058e00540098251089e002c001831305360a741ed812501060df40be817f02f619dc0778261008a04fc1818217003e000400280d5013a005a00ac01d001a001c0d583ad033a06cc00482c70036004c227800b0536020c0be817f01de0114181801f0a02005427e401f84de031a00dc00d000e06ac1d6819d0366070413785210a4600563378258801b13dc28d800900170384128813f00710026002800b077e067c0048007002a0fdc1ec83db002605e4006849880270efc23483cf02fe0a2a006c00b077e002400383f707b60f640cf801503420aa40d9800302f20674006839b00261272006c01b001a02ac0e2819d01de041c0e0810104de01dc076400989ee002c004801f033e11d40bf819f0795007e27b800b033e0efc057847500fe03ac00a817f02e60944212803907b600240d381a102f20df40e284b100fa016c0804009801214ba005c00b003b001428f400b803a001c005839b0352) (ReplayFast.packedGroup 0 0x78005000600040da852a8007))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10996 : (runProg 5 (evenMask 217) (s10996,get4 s10996 0) p10996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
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
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h30 h31 h38 h64 h76 h78 h87 h88 h90 h93 h102 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u95 := (R u31 Z1572 31)
  have u32 := (R u31 (R u29 (R u23 Z1574 23) 29) 31)
  have u27 := (R u31 (R u29 (R u23 Z1583 23) 29) 31)
  have u15 := (R u31 (R u29 (R u23 Z1586 23) 29) 31)
  have u63 := (R u31 (R u29 (R u23 Z1587 23) 29) 31)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s10996 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u38 Z1962 38),Z3326,(R Z7321 u16 16)⟩,⟨(R Z347 u87 87),(R u107 Z2273 107),Z3990,(R Z347 u87 87)⟩,⟨Z1008,(R u113 Z2550 113),(R (R (R Z4935 u12 12) u15 15) u76 76),Z1008⟩,⟨(R u90 Z1344 90),(R Z2838 u87 87),(R (R Z5189 u63 63) u78 78),(R u90 Z1344 90)⟩⟩,⟨⟨(R u1 Z37 1),(R u38 Z2052 38),Z3498,Z7419⟩,⟨Z459,(R u109 Z2327 109),(R Z4194 u15 15),Z459⟩,⟨(R Z1091 u87 87),Z2651,(R (R (R Z4998 u12 12) u27 27) u76 76),(R Z1091 u87 87)⟩,⟨(R u90 Z1443 90),Z2960,(R Z5776 u32 32),(R u90 Z1443 90)⟩⟩,⟨⟨(R u65 Z117 65),Z2100,Z3707,Z7584⟩,⟨Z772,(R u45 (R u43 Z2393 43) 45),(R (R Z4748 u12 12) u76 76),Z772⟩,⟨Z1130,(R u113 Z2708 113),(R (R Z5045 u12 12) u76 76),Z1130⟩,⟨(R (R (R Z1676 u88 88) u95 95) u128 128),(R u107 Z3045 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R (R Z1676 u88 88) u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z237 65),(R u107 Z2228 107),Z3831,Z7819⟩,⟨(R u113 (R u65 Z876 65) 113),(R u49 Z2496 49),(R Z4903 u63 63),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u31 (R u23 Z1159 23) 31),Z2778,(R (R Z5069 u15 15) u78 78),(R u31 (R u23 Z1159 23) 31)⟩,⟨(R u43 Z1793 43),(R (R Z3181 u30 30) u64 64),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u43 Z1793 43)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u38 Z1967 38),Z3353,(R Z7326 u16 16)⟩,⟨(R Z351 u87 87),(R u45 Z2300 45),(R (R (R Z4056 u12 12) u15 15) u76 76),(R Z351 u87 87)⟩,⟨Z1023,(R u113 Z2554 113),(R (R (R Z4954 u12 12) u27 27) u76 76),Z1023⟩,⟨(R u90 Z1350 90),(R Z2864 u64 64),(R (R Z5270 u15 15) u32 32),(R u90 Z1350 90)⟩⟩,⟨⟨(R u65 Z65 65),(R u38 Z2063 38),Z3620,Z7440⟩,⟨(R u90 Z505 90),(R u45 (R u38 Z2331 38) 45),(R Z4268 u27 27),(R u90 Z505 90)⟩,⟨Z1096,Z2662,(R (R (R Z5015 u12 12) u32 32) u76 76),Z1096⟩,⟨(R u90 Z1450 90),(R u90 Z2985 90),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u90 Z1450 90)⟩⟩,⟨⟨Z160,(R u109 (R u107 Z2140 107) 109),Z3713,(R (R Z7629 u64 64) u128 128)⟩,⟨(R Z776 u95 95),(R u109 (R u107 Z2421 107) 109),(R Z4753 u78 78),(R Z776 u95 95)⟩,⟨(R Z1145 u88 88),(R u113 Z2725 113),(R (R Z5049 u12 12) u76 76),(R Z1145 u88 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z3099 u128 128),Z6942,(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨Z261,(R u107 Z2239 107),Z3854,Z261⟩,⟨(R Z960 u27 27),(R u113 Z2509 113),(R (R (R (R Z4911 u12 12) u32 32) u76 76) u78 78),(R Z960 u27 27)⟩,⟨(R u23 Z1211 23),(R Z2784 u102 102),(R (R Z5101 u63 63) u78 78),(R u23 Z1211 23)⟩,⟨Z1853,Z3202,(R (R Z7036 u64 64) u128 128),Z1853⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2020,Z3418,(R (R (R Z7331 u16 16) u64 64) u128 128)⟩,⟨Z365,(R u45 Z2311 45),(R (R (R Z4076 u12 12) u27 27) u76 76),Z365⟩,⟨(R Z1036 u88 88),(R u49 Z2579 49),(R (R Z4961 u12 12) u76 76),(R Z1036 u88 88)⟩,⟨(R u90 Z1358 90),(R Z2887 u128 128),(R (R Z5275 u15 15) u32 32),(R u90 Z1358 90)⟩⟩,⟨⟨(R u65 Z69 65),Z2081,Z3656,(R Z7492 u30 30)⟩,⟨(R u107 Z558 107),(R u45 Z2336 45),(R Z4568 u32 32),(R u107 Z558 107)⟩,⟨Z1102,Z2669,(R (R (R Z5019 u12 12) u32 32) u76 76),Z1102⟩,⟨(R (R u29 Z1491 29) u30 30),(R u90 Z2990 90),(R Z6736 u88 88),(R (R u29 Z1491 29) u30 30)⟩⟩,⟨⟨(R Z167 u12 12),Z2177,Z3758,(R (R (R Z7687 u64 64) u88 88) u128 128)⟩,⟨Z823,(R (R Z2460 u16 16) u64 64),(R Z4781 u15 15),Z823⟩,⟨(R u23 Z1151 23),(R u38 Z2748 38),(R (R Z5054 u12 12) u76 76),(R u23 Z1151 23)⟩,⟨Z1772,(R Z3104 u128 128),Z6967,Z1772⟩⟩,⟨⟨(R Z294 u78 78),(R u43 Z2244 43),Z3873,(R Z294 u78 78)⟩,⟨Z986,(R u113 Z2515 113),(R (R (R (R Z4920 u12 12) u63 63) u76 76) u78 78),Z986⟩,⟨(R (R Z1278 u26 26) u27 27),(R u23 Z2797 23),(R (R Z5153 u32 32) u78 78),(R (R Z1278 u26 26) u27 27)⟩,⟨Z1882,(R Z3208 u128 128),(R (R (R Z7144 u30 30) u64 64) u128 128),Z1882⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2048,Z3454,(R (R (R Z7397 u16 16) u64 64) u128 128)⟩,⟨Z383,(R u109 Z2317 109),(R (R Z4104 u12 12) u76 76),Z383⟩,⟨Z1042,(R u113 Z2605 113),(R (R (R Z4965 u12 12) u63 63) u76 76),Z1042⟩,⟨(R Z1411 u95 95),Z2942,(R Z5310 u15 15),(R Z1411 u95 95)⟩⟩,⟨⟨(R u1 Z89 1),Z2092,Z3677,(R Z7567 u88 88)⟩,⟨(R (R Z692 u16 16) u30 30),(R u109 Z2356 109),(R (R Z4736 u12 12) u76 76),(R (R Z692 u16 16) u30 30)⟩,⟨Z1111,Z2676,(R (R Z5026 u12 12) u76 76),Z1111⟩,⟨(R (R Z1569 u78 78) u93 93),(R u107 Z3035 107),(R (R Z6900 u64 64) u128 128),(R (R Z1569 u78 78) u93 93)⟩⟩,⟨⟨(R Z193 u76 76),Z2206,Z3793,(R (R (R Z7786 u30 30) u64 64) u128 128)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z2484 u128 128),Z4810,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1155 23),Z2762,(R (R (R Z5063 u15 15) u32 32) u78 78),(R u23 Z1155 23)⟩,⟨Z1781,(R u109 Z3143 109),(R Z6975 u88 88),Z1781⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R u43 Z2250 43),Z3878,(R (R Z299 u78 78) u102 102)⟩,⟨Z996,(R u49 Z2523 49),(R (R (R Z4928 u12 12) u15 15) u76 76),Z996⟩,⟨(R u90 Z1337 90),Z2827,(R (R Z5164 u63 63) u78 78),(R u90 Z1337 90)⟩,⟨Z1888,(R (R Z3261 u95 95) u128 128),(R (R (R Z7237 u64 64) u88 88) u128 128),Z1888⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u38 Z1964 38),Z3328,(R Z7322 u16 16)⟩,⟨Z348,(R u107 Z2274 107),(R Z4012 u32 32),Z348⟩,⟨Z1017,(R u113 Z2551 113),(R (R (R (R Z4936 u12 12) u15 15) u63 63) u76 76),Z1017⟩,⟨(R u90 Z1345 90),Z2840,(R (R Z5192 u63 63) u78 78),(R u90 Z1345 90)⟩⟩,⟨⟨(R u1 Z44 1),(R u38 Z2053 38),Z3547,(R Z7423 u88 88)⟩,⟨Z466,(R u109 Z2328 109),(R (R Z4213 u15 15) u32 32),Z466⟩,⟨(R Z1093 u93 93),Z2653,(R (R (R Z5000 u12 12) u27 27) u76 76),(R Z1093 u93 93)⟩,⟨Z1444,(R Z2970 u26 26),(R Z5783 u32 32),Z1444⟩⟩,⟨⟨(R u65 Z126 65),(R u45 (R u43 Z2103 43) 45),Z3708,(R Z7600 u30 30)⟩,⟨(R Z773 u95 95),(R u109 (R u107 Z2409 107) 109),(R (R Z4749 u12 12) u76 76),(R Z773 u95 95)⟩,⟨Z1138,(R u113 Z2712 113),(R (R (R Z5046 u12 12) u63 63) u76 76),Z1138⟩,⟨(R u49 (R u1 Z1688 1) 49),Z3052,Z6933,(R u49 (R u1 Z1688 1) 49)⟩⟩,⟨⟨(R u65 Z239 65),(R u107 Z2229 107),Z3847,(R (R Z7829 u64 64) u128 128)⟩,⟨(R u90 Z920 90),(R u49 Z2505 49),(R (R (R (R Z4904 u12 12) u15 15) u76 76) u78 78),(R u90 Z920 90)⟩,⟨(R u23 Z1161 23),(R Z2781 u102 102),(R (R Z5070 u15 15) u78 78),(R u23 Z1161 23)⟩,⟨(R u107 Z1815 107),(R (R Z3182 u30 30) u64 64),Z7023,(R u107 Z1815 107)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u38 Z1969 38),Z3357,(R Z7327 u16 16)⟩,⟨Z353,(R u45 Z2301 45),(R (R Z4060 u12 12) u76 76),Z353⟩,⟨Z1024,(R u113 Z2555 113),(R (R (R Z4956 u12 12) u32 32) u76 76),Z1024⟩,⟨(R u90 Z1351 90),Z2867,(R (R Z5271 u15 15) u32 32),(R u90 Z1351 90)⟩⟩,⟨⟨(R u65 Z66 65),(R u38 Z2064 38),Z3637,(R (R (R Z7460 u30 30) u64 64) u128 128)⟩,⟨(R (R Z507 u76 76) u78 78),(R u45 Z2332 45),(R Z4554 u32 32),(R (R Z507 u76 76) u78 78)⟩,⟨Z1098,Z2663,(R (R (R Z5016 u12 12) u32 32) u76 76),Z1098⟩,⟨(R u90 Z1452 90),(R u90 Z2987 90),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u90 Z1452 90)⟩⟩,⟨⟨Z164,Z2155,Z3733,(R Z7639 u88 88)⟩,⟨Z811,(R Z2457 u16 16),(R (R Z4758 u32 32) u78 78),Z811⟩,⟨(R Z1147 u88 88),(R u113 Z2726 113),(R (R Z5051 u12 12) u76 76),(R Z1147 u88 88)⟩,⟨Z1731,(R Z3100 u128 128),(R (R Z6945 u64 64) u128 128),Z1731⟩⟩,⟨⟨(R u38 Z262 38),(R u107 Z2240 107),Z3859,(R u38 Z262 38)⟩,⟨Z971,(R u113 Z2510 113),(R (R (R Z4915 u12 12) u76 76) u78 78),Z971⟩,⟨Z1217,(R Z2785 u102 102),(R (R Z5148 u32 32) u78 78),Z1217⟩,⟨Z1858,(R Z3205 u128 128),(R Z7055 u16 16),Z1858⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2032,Z3420,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128)⟩,⟨Z372,(R u45 Z2312 45),(R (R (R Z4084 u12 12) u32 32) u76 76),Z372⟩,⟨(R Z1037 u88 88),(R u113 Z2602 113),(R (R Z4962 u12 12) u76 76),(R Z1037 u88 88)⟩,⟨(R Z1407 u95 95),(R (R Z2888 u88 88) u128 128),(R Z5282 u15 15),(R Z1407 u95 95)⟩⟩,⟨⟨(R u65 Z70 65),Z2083,Z3671,(R (R Z7500 u64 64) u128 128)⟩,⟨(R Z559 u76 76),(R u45 (R u38 Z2337 38) 45),(R Z4576 u32 32),(R Z559 u76 76)⟩,⟨Z1105,Z2671,(R (R (R (R Z5020 u12 12) u32 32) u63 63) u76 76),Z1105⟩,⟨(R u90 Z1556 90),(R u90 Z2991 90),(R Z6766 u16 16),(R u90 Z1556 90)⟩⟩,⟨⟨(R Z188 u76 76),Z2202,Z3759,(R (R (R Z7704 u30 30) u64 64) u128 128)⟩,⟨(R (R Z824 u76 76) u78 78),Z2479,Z4804,(R (R Z824 u76 76) u78 78)⟩,⟨(R u23 Z1152 23),Z2749,(R (R (R Z5055 u12 12) u63 63) u76 76),(R u23 Z1152 23)⟩,⟨(R Z1778 u102 102),Z3105,Z6969,(R Z1778 u102 102)⟩⟩,⟨⟨(R Z296 u102 102),(R u43 Z2245 43),Z3874,(R Z296 u102 102)⟩,⟨(R Z988 u87 87),(R u113 Z2516 113),(R (R (R Z4922 u12 12) u15 15) u76 76),(R Z988 u87 87)⟩,⟨(R u90 Z1284 90),Z2815,(R (R Z5154 u32 32) u78 78),(R u90 Z1284 90)⟩,⟨Z1884,(R Z3210 u128 128),Z7160,Z1884⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2049,Z3455,(R Z7411 u88 88)⟩,⟨Z392,(R u109 Z2323 109),(R (R Z4112 u12 12) u76 76),Z392⟩,⟨(R u29 (R u23 Z1044 23) 29),(R u113 Z2614 113),(R (R (R (R Z4992 u12 12) u27 27) u32 32) u76 76),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R Z1412 u95 95),Z2946,(R (R Z5663 u27 27) u32 32),(R Z1412 u95 95)⟩⟩,⟨⟨(R u1 Z91 1),Z2093,Z3680,(R (R Z7569 u30 30) u88 88)⟩,⟨(R (R Z694 u16 16) u30 30),(R u109 Z2358 109),(R (R (R Z4741 u12 12) u32 32) u76 76),(R (R Z694 u16 16) u30 30)⟩,⟨Z1114,Z2677,(R (R (R Z5028 u12 12) u63 63) u76 76),Z1114⟩,⟨Z1663,(R u107 Z3037 107),(R Z6919 u16 16),Z1663⟩⟩,⟨⟨(R u65 Z221 65),(R u43 Z2210 43),Z3799,(R (R (R Z7790 u30 30) u64 64) u128 128)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z2485 u128 128),Z4811,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u31 (R u23 Z1156 23) 31),Z2769,(R (R Z5064 u15 15) u78 78),(R u31 (R u23 Z1156 23) 31)⟩,⟨(R Z1782 u102 102),(R u109 Z3145 109),(R Z6978 u88 88),(R Z1782 u102 102)⟩⟩,⟨⟨(R u23 Z310 23),(R u107 Z2269 107),Z3879,(R u23 Z310 23)⟩,⟨Z998,(R u49 Z2527 49),(R (R (R Z4930 u12 12) u15 15) u76 76),Z998⟩,⟨(R u90 Z1338 90),Z2830,(R (R Z5177 u63 63) u78 78),(R u90 Z1338 90)⟩,⟨Z1890,(R (R Z3262 u95 95) u128 128),(R Z7294 u16 16),Z1890⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u38 Z1965 38),Z3337,(R (R Z7323 u16 16) u30 30)⟩,⟨(R Z349 u87 87),(R u107 Z2276 107),(R (R (R Z4052 u12 12) u76 76) u78 78),(R Z349 u87 87)⟩,⟨Z1018,(R u113 Z2552 113),(R (R Z4937 u12 12) u76 76),Z1018⟩,⟨(R u90 Z1346 90),Z2853,(R Z5219 u15 15),(R u90 Z1346 90)⟩⟩,⟨⟨(R u65 Z63 65),Z2058,Z3553,(R (R Z7425 u30 30) u88 88)⟩,⟨Z477,Z2329,(R (R Z4215 u15 15) u32 32),Z477⟩,⟨(R (R Z1094 u87 87) u93 93),Z2654,(R (R (R Z5012 u12 12) u32 32) u76 76),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1446,(R Z2971 u26 26),(R Z5786 u32 32),Z1446⟩⟩,⟨⟨(R u65 Z128 65),(R u109 (R u107 Z2129 107) 109),Z3710,(R (R (R Z7604 u30 30) u64 64) u128 128)⟩,⟨(R Z774 u95 95),(R u109 (R u107 Z2419 107) 109),(R (R (R Z4750 u12 12) u63 63) u76 76),(R Z774 u95 95)⟩,⟨(R Z1143 u88 88),(R u113 Z2714 113),(R (R Z5047 u12 12) u76 76),(R Z1143 u88 88)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3067,(R Z6934 u88 88),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨Z244,(R u107 Z2230 107),Z3848,Z244⟩,⟨(R u90 Z924 90),(R u113 Z2506 113),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u90 Z924 90)⟩,⟨(R u23 Z1204 23),Z2782,(R (R Z5071 u15 15) u78 78),(R u23 Z1204 23)⟩,⟨Z1837,(R Z3183 u30 30),(R (R Z7030 u64 64) u128 128),Z1837⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2017,Z3412,(R Z7328 u16 16)⟩,⟨Z354,(R u45 Z2309 45),(R (R Z4062 u12 12) u76 76),Z354⟩,⟨Z1025,(R u113 Z2556 113),(R (R Z4957 u12 12) u76 76),Z1025⟩,⟨(R u90 Z1352 90),Z2869,(R (R Z5273 u15 15) u32 32),(R u90 Z1352 90)⟩⟩,⟨⟨(R u65 Z67 65),(R u38 Z2065 38),Z3653,(R (R Z7485 u64 64) u128 128)⟩,⟨(R u107 Z554 107),(R u45 Z2333 45),(R Z4562 u32 32),(R u107 Z554 107)⟩,⟨Z1099,Z2665,(R (R (R Z5017 u12 12) u32 32) u76 76),Z1099⟩,⟨Z1457,(R u90 Z2988 90),(R (R Z6649 u64 64) u128 128),Z1457⟩⟩,⟨⟨(R Z165 u12 12),Z2175,Z3735,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128)⟩,⟨Z812,(R (R Z2458 u16 16) u64 64),(R Z4769 u15 15),Z812⟩,⟨(R u23 Z1149 23),Z2734,(R (R Z5052 u12 12) u76 76),(R u23 Z1149 23)⟩,⟨(R u38 Z1742 38),(R Z3101 u128 128),(R Z6959 u88 88),(R u38 Z1742 38)⟩⟩,⟨⟨(R u38 Z263 38),(R u107 Z2241 107),Z3861,(R u38 Z263 38)⟩,⟨(R Z984 u87 87),(R u113 Z2511 113),(R (R (R Z4918 u12 12) u76 76) u78 78),(R Z984 u87 87)⟩,⟨(R Z1227 u32 32),(R Z2786 u102 102),(R (R Z5150 u32 32) u78 78),(R Z1227 u32 32)⟩,⟨Z1859,(R Z3206 u128 128),Z7089,Z1859⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2043,Z3451,(R (R (R Z7382 u16 16) u64 64) u128 128)⟩,⟨Z380,(R u109 Z2315 109),(R (R Z4088 u12 12) u76 76),Z380⟩,⟨(R Z1040 u88 88),(R u113 Z2603 113),(R (R Z4963 u12 12) u76 76),(R Z1040 u88 88)⟩,⟨(R Z1408 u95 95),(R (R Z2892 u88 88) u128 128),(R Z5295 u15 15),(R Z1408 u95 95)⟩⟩,⟨⟨(R u65 Z71 65),Z2084,Z3672,(R Z7501 u88 88)⟩,⟨Z618,(R u45 (R u38 Z2338 38) 45),(R Z4582 u32 32),Z618⟩,⟨Z1107,Z2672,(R (R Z5023 u12 12) u76 76),Z1107⟩,⟨(R u90 Z1558 90),Z2993,(R (R (R Z6855 u30 30) u64 64) u128 128),(R u90 Z1558 90)⟩⟩,⟨⟨(R Z189 u76 76),Z2203,Z3763,(R (R (R Z7740 u30 30) u64 64) u128 128)⟩,⟨(R (R Z825 u76 76) u78 78),(R Z2482 u128 128),Z4806,(R (R Z825 u76 76) u78 78)⟩,⟨(R u31 (R u23 Z1153 23) 31),(R u38 Z2750 38),(R (R (R Z5056 u12 12) u63 63) u76 76),(R u31 (R u23 Z1153 23) 31)⟩,⟨(R Z1779 u102 102),(R u45 (R u29 Z3115 29) 45),(R (R Z6970 u64 64) u128 128),(R Z1779 u102 102)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R u43 Z2247 43),Z3875,(R (R Z297 u78 78) u102 102)⟩,⟨Z989,(R u113 Z2519 113),(R (R (R (R Z4925 u12 12) u15 15) u27 27) u76 76),Z989⟩,⟨(R Z1306 u93 93),Z2818,(R (R Z5155 u32 32) u78 78),(R Z1306 u93 93)⟩,⟨Z1885,(R Z3258 u128 128),(R Z7175 u16 16),Z1885⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u38 Z2050 38),Z3456,Z7412⟩,⟨Z394,(R u109 Z2325 109),(R (R Z4116 u12 12) u76 76),Z394⟩,⟨(R (R Z1089 u87 87) u93 93),Z2628,(R (R (R Z4996 u12 12) u27 27) u76 76),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u90 Z1440 90),Z2949,(R Z5758 u32 32),(R u90 Z1440 90)⟩⟩,⟨⟨(R u65 Z115 65),Z2095,Z3684,(R Z7576 u88 88)⟩,⟨(R (R Z695 u16 16) u30 30),(R u109 Z2361 109),(R (R Z4746 u12 12) u76 76),(R (R Z695 u16 16) u30 30)⟩,⟨Z1127,Z2679,(R (R Z5039 u12 12) u76 76),Z1127⟩,⟨(R (R (R Z1673 u88 88) u95 95) u128 128),(R u107 Z3042 107),(R (R Z6920 u16 16) u88 88),(R (R (R Z1673 u88 88) u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),(R u43 Z2222 43),Z3823,(R (R (R Z7793 u30 30) u64 64) u128 128)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z2486 u128 128),(R Z4812 u63 63),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u31 (R u23 Z1157 23) 31),Z2771,(R (R Z5066 u15 15) u78 78),(R u31 (R u23 Z1157 23) 31)⟩,⟨(R u43 Z1789 43),Z3158,(R (R (R Z6981 u64 64) u88 88) u128 128),(R u43 Z1789 43)⟩⟩,⟨⟨Z335,(R u107 Z2270 107),Z3881,Z335⟩,⟨Z1000,(R u49 Z2528 49),(R (R (R Z4933 u12 12) u15 15) u76 76),Z1000⟩,⟨(R u90 Z1339 90),(R Z2836 u87 87),(R (R Z5182 u63 63) u78 78),(R u90 Z1339 90)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z3324,(R Z7307 u16 16),(R u45 (R u38 Z1892 38) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u38 Z1966 38),Z3351,(R Z7325 u16 16)⟩,⟨(R Z350 u87 87),(R u45 Z2299 45),(R (R (R Z4054 u12 12) u15 15) u76 76),(R Z350 u87 87)⟩,⟨Z1019,(R u113 Z2553 113),(R (R Z4943 u12 12) u76 76),Z1019⟩,⟨(R u90 Z1348 90),Z2856,(R (R Z5268 u15 15) u32 32),(R u90 Z1348 90)⟩⟩,⟨⟨(R u65 Z64 65),(R u38 Z2061 38),Z3589,(R (R (R Z7433 u64 64) u88 88) u128 128)⟩,⟨(R (R Z483 u12 12) u26 26),(R u45 Z2330 45),(R Z4266 u27 27),(R (R Z483 u12 12) u26 26)⟩,⟨Z1095,Z2659,(R (R (R Z5014 u12 12) u32 32) u76 76),Z1095⟩,⟨Z1448,(R u90 Z2976 90),Z5869,Z1448⟩⟩,⟨⟨(R u65 Z130 65),(R u109 (R u107 Z2139 107) 109),Z3712,Z7628⟩,⟨(R Z775 u95 95),(R u109 (R u107 Z2420 107) 109),(R (R Z4751 u15 15) u78 78),(R Z775 u95 95)⟩,⟨(R Z1144 u88 88),(R u113 Z2720 113),(R (R Z5048 u12 12) u76 76),(R Z1144 u88 88)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z3073 u64 64),(R Z6937 u30 30),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨Z247,(R u107 Z2238 107),Z3849,Z247⟩,⟨Z932,(R u113 Z2507 113),(R (R (R (R Z4909 u12 12) u27 27) u76 76) u78 78),Z932⟩,⟨(R u23 Z1207 23),(R Z2783 u102 102),(R Z5098 u78 78),(R u23 Z1207 23)⟩,⟨Z1849,Z3201,(R (R Z7033 u64 64) u128 128),Z1849⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2018,Z3417,(R Z7330 u16 16)⟩,⟨Z359,(R u45 Z2310 45),(R (R Z4064 u12 12) u76 76),Z359⟩,⟨Z1031,(R u113 Z2558 113),(R (R Z4960 u12 12) u76 76),Z1031⟩,⟨(R u90 Z1357 90),Z2872,(R (R Z5274 u15 15) u32 32),(R u90 Z1357 90)⟩⟩,⟨⟨(R u65 Z68 65),Z2080,Z3654,Z7490⟩,⟨(R u107 Z557 107),(R u45 (R u38 Z2334 38) 45),(R Z4566 u32 32),(R u107 Z557 107)⟩,⟨Z1101,Z2666,(R (R (R Z5018 u12 12) u32 32) u76 76),Z1101⟩,⟨(R u31 (R u29 Z1477 29) 31),Z2989,(R (R Z6730 u64 64) u128 128),(R u31 (R u29 Z1477 29) 31)⟩⟩,⟨⟨(R Z166 u12 12),Z2176,Z3756,(R (R (R Z7672 u64 64) u88 88) u128 128)⟩,⟨Z813,(R (R Z2459 u16 16) u64 64),(R (R Z4774 u15 15) u32 32),Z813⟩,⟨(R u31 (R u23 Z1150 23) 31),(R u38 Z2737 38),(R (R (R Z5053 u12 12) u63 63) u76 76),(R u31 (R u23 Z1150 23) 31)⟩,⟨Z1755,(R Z3103 u128 128),(R Z6962 u30 30),Z1755⟩⟩,⟨⟨(R u38 Z267 38),(R u43 Z2243 43),Z3866,(R u38 Z267 38)⟩,⟨(R Z985 u87 87),(R u113 Z2513 113),(R (R (R Z4919 u12 12) u76 76) u78 78),(R Z985 u87 87)⟩,⟨Z1254,Z2787,(R (R Z5151 u32 32) u78 78),Z1254⟩,⟨Z1875,(R Z3207 u128 128),Z7101,Z1875⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2044,Z3452,(R (R (R Z7394 u16 16) u64 64) u128 128)⟩,⟨Z381,(R u109 Z2316 109),(R (R Z4096 u12 12) u76 76),Z381⟩,⟨(R Z1041 u88 88),(R u113 Z2604 113),(R (R Z4964 u12 12) u76 76),(R Z1041 u88 88)⟩,⟨(R Z1409 u95 95),(R u49 Z2902 49),(R Z5307 u15 15),(R Z1409 u95 95)⟩⟩,⟨⟨Z87,Z2085,Z3675,(R (R (R Z7538 u30 30) u64 64) u128 128)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u45 Z2339 45),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1108,Z2675,(R (R Z5025 u12 12) u76 76),Z1108⟩,⟨(R u90 Z1563 90),(R u107 Z3031 107),(R (R Z6873 u64 64) u128 128),(R u90 Z1563 90)⟩⟩,⟨⟨(R Z192 u76 76),Z2204,Z3773,(R (R (R Z7781 u30 30) u64 64) u128 128)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2483,Z4809,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1154 23),(R u38 Z2754 38),(R (R Z5058 u15 15) u78 78),(R u23 Z1154 23)⟩,⟨(R Z1780 u102 102),(R u109 Z3134 109),(R (R Z6973 u30 30) u88 88),(R Z1780 u102 102)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R u43 Z2248 43),Z3876,(R (R Z298 u78 78) u102 102)⟩,⟨Z993,(R u113 Z2521 113),(R (R (R (R Z4927 u12 12) u15 15) u32 32) u76 76),Z993⟩,⟨(R u90 Z1334 90),Z2821,(R (R (R Z5156 u32 32) u63 63) u78 78),(R u90 Z1334 90)⟩,⟨Z1887,(R (R Z3260 u95 95) u128 128),(R (R (R Z7187 u16 16) u64 64) u128 128),Z1887⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u38 Z2051 38),Z3458,(R Z7414 u30 30)⟩,⟨(R u1 Z414 1),(R u109 Z2326 109),(R (R (R Z4120 u12 12) u63 63) u76 76),(R u1 Z414 1)⟩,⟨(R (R Z1090 u87 87) u93 93),Z2645,(R (R (R Z4997 u12 12) u27 27) u76 76),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u90 Z1441 90),Z2958,(R Z5771 u32 32),(R u90 Z1441 90)⟩⟩,⟨⟨(R u65 Z116 65),(R Z2098 u102 102),Z3686,(R (R (R Z7577 u64 64) u88 88) u128 128)⟩,⟨(R (R Z697 u16 16) u30 30),(R u45 (R u43 Z2383 43) 45),(R (R Z4747 u12 12) u76 76),(R (R Z697 u16 16) u30 30)⟩,⟨Z1128,Z2680,(R (R (R Z5041 u12 12) u63 63) u76 76),Z1128⟩,⟨(R (R (R Z1675 u88 88) u95 95) u128 128),(R u107 Z3044 107),(R Z6928 u16 16),(R (R (R Z1675 u88 88) u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),(R u107 Z2226 107),Z3830,(R (R (R Z7795 u30 30) u64 64) u128 128)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u49 Z2490 49),(R Z4864 u32 32),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u23 Z1158 23),Z2775,(R (R Z5067 u15 15) u78 78),(R u23 Z1158 23)⟩,⟨(R u43 Z1792 43),(R Z3179 u64 64),(R (R Z7000 u64 64) u128 128),(R u43 Z1792 43)⟩⟩,⟨⟨Z341,(R u107 Z2271 107),(R (R Z3976 u12 12) u76 76),Z341⟩,⟨Z1001,(R u113 Z2549 113),(R (R (R Z4934 u12 12) u15 15) u76 76),Z1001⟩,⟨(R u90 Z1340 90),(R Z2837 u87 87),(R Z5188 u78 78),(R u90 Z1340 90)⟩,⟨(R u45 (R u38 Z1899 38) 45),Z3325,(R (R Z7320 u16 16) u88 88),(R u45 (R u38 Z1899 38) 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10996 ok10996)
