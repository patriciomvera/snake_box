import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s14542 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 78069084061710) (lf 57349) (lf 57349)) (lf 105015642742935) (lf 1908841) (lf 3359103)) (node (node (lf 927828394254614662) (lf 91270202916902) (lf 927828394254614662) (lf 927828394254614662)) (lf 5302198343) (lf 132507192090831) (lf 138551351017536)) (node (node (lf 123158188531870) (lf 91263223595046) (lf 123158188531870) (lf 123158188531870)) (lf 62128917192781) (lf 13872496543863466164312) (lf 139650862661696)) (node (node (lf 130304812884133) (lf 134153036005432) (lf 130304812884133) (lf 130304812884133)) (lf 2056415) (lf 3162419) (lf 6124958620587021942796))) (node (node (node (lf 13221568645) (lf 846766899831537684) (lf 13221568645) (lf 13221568645)) (lf 11511308769138242404392) (lf 136905372803241) (lf 138549069316126)) (node (node (lf 3422724115) (lf 1310768) (lf 3422724115) (lf 3422724115)) (lf 8560262142083443769480) (lf 132507192107217) (lf 139653010145376)) (node (node (lf 100066833784966) (lf 846774597889441834) (lf 100066833784966) (lf 100066833784966)) (lf 16175079633) (lf 1711436586065756268) (lf 1004396184921784334)) (node (node (lf 2886000655) (lf 114362363281476) (lf 2886000655) (lf 2886000655)) (lf 1843423) (lf 3375437) (lf 846766899294666764))) (node (node (node (lf 110512261111943) (lf 103364025516052) (lf 110512261111943) (lf 110512261111943)) (lf 4228309023) (lf 15772246187) (lf 1474612)) (node (node (lf 12282159251) (lf 6567806592340562624548) (lf 12282159251) (lf 12282159251)) (lf 12248998395249496195084) (lf 8389599349) (lf 7527136360068471586846)) (node (node (lf 57728186064937) (lf 129753781469226) (lf 57728186064937) (lf 57728186064937)) (lf 1827033) (lf 2089087) (lf 14966620196)) (node (lf 133602945163411) (lf 942183) (lf 3375457) (lf 855760899175481356))) (node (node (node (lf 5167751181) (lf 9002866873271107174420) (lf 5167751181) (lf 5167751181)) (lf 1441187619047669808) (lf 139104396091565) (lf 136351656640566)) (node (node (lf 10551960982613777399830) (lf 9002812838871671652388) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 131405532717199) (lf 1135043461982748852) (lf 9372026947921477763116)) (node (node (lf 15704875146) (lf 129754989428784) (lf 15704875146) (lf 15704875146)) (lf 6510288969) (lf 3195149) (lf 6124958618387998687240)) (node (lf 134702859460787) (lf 15638241445) (lf 3457393) (lf 104463000387596)))) (node (node (node (node (lf 1138821) (lf 9529917454) (lf 1138821) (lf 1138821)) (lf 1107989974220161174) (lf 108807456308923179341512744) (lf 3473791)) (node (node (lf 10805698697) (lf 801734202898137130) (lf 10805698697) (lf 10805698697)) (lf 15503843527) (lf 1144046262788374758) (lf 131954818023496)) (node (node (lf 99517413531813) (lf 11140530214) (lf 99517413531813) (lf 99517413531813)) (lf 14027448521) (lf 136905708437736) (lf 136353133035596)) (node (node (lf 1062952877763674252) (lf 12751192120) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1728667) (lf 3408193) (lf 846758103201513484))) (node (node (node (lf 11074183301) (lf 747678905762365460) (lf 11074183301) (lf 11074183301)) (lf 139100905971885) (lf 8855486620552901755048) (lf 105564391079976)) (node (node (lf 12013756563) (lf 1310776) (lf 12013756563) (lf 12013756563)) (lf 5302214667) (lf 132507124990184) (lf 9150341752166807830558)) (node (node (lf 126456052375686) (lf 1098971775351849002) (lf 126456052375686) (lf 126456052375686)) (lf 186924762071108) (lf 139105067245805) (lf 122606553661476)) (node (node (lf 7449403407) (lf 130857453863016) (lf 7449403407) (lf 7449403407)) (lf 1843297) (lf 3359055) (lf 90169349013516))) (node (node (node (lf 900812293645844612) (lf 9932505108) (lf 900812293645844612) (lf 900812293645844612)) (lf 106115691372703) (lf 68727060930605) (lf 113261777895476)) (node (node (lf 1269787) (lf 8707628904894762926116) (lf 1269787) (lf 1269787)) (lf 130305886822541) (lf 8389566517) (lf 113260972589096)) (node (node (lf 128104447402149) (lf 855781789896425520) (lf 128104447402149) (lf 128104447402149)) (lf 1728711) (lf 14093884494345342271550) (lf 1071979318270083114)) (node (lf 1482805) (lf 1990885) (lf 3490145) (lf 9395634188))) (node (node (node (lf 11610988677) (lf 9003074038853966594068) (lf 11610988677) (lf 11610988677)) (lf 12953567392) (lf 9298240007368016167116) (lf 1638472)) (node (node (lf 88521357582479) (lf 11006312484) (lf 88521357582479) (lf 88521357582479)) (lf 8781650092566125297806) (lf 8523800631) (lf 112162266251316)) (node (node (lf 59926672416811) (lf 1098982770468175920) (lf 59926672416811) (lf 59926672416811)) (lf 16711950553) (lf 3440925) (lf 6124985639985762959368)) (node (lf 103915996881045) (lf 16443547845) (lf 3408249) (lf 8781316789903305113614)))) (node (node (node (node (lf 1204363) (lf 765699907515662356) (lf 1204363) (lf 1204363)) (lf 66524279136309) (lf 132506789404873) (lf 1294366)) (node (node (lf 14026907785) (lf 1044928582776586282) (lf 14026907785) (lf 14026907785)) (lf 57729259970569) (lf 1144045712696983758) (lf 123158993305676)) (node (node (lf 1026919682631073957) (lf 801734195516145706) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 123709085556937) (lf 2056315) (lf 131956428636256)) (node (node (lf 3288686607) (lf 12752224318) (lf 3288686607) (lf 3288686607)) (lf 9224371956932425629850) (lf 3522881) (lf 765699906978791436))) (node (node (node (lf 11208351879) (lf 765693303735009300) (lf 11208351879) (lf 11208351879)) (lf 138551150149804) (lf 7315742763) (lf 123156577386536)) (node (node (lf 98966046916740) (lf 12751994942) (lf 98966046916740) (lf 98966046916740)) (lf 15772278987) (lf 7852679219) (lf 9297969747952281223198)) (node (node (lf 57727649128487) (lf 1098981674580869162) (lf 57727649128487) (lf 57727649128487)) (lf 729159) (lf 139104664527037) (lf 1004396186398179364)) (node (lf 4362477609) (lf 193520556818512) (lf 3391829) (lf 765688906225369100))) (node (node (node (lf 10403029131) (lf 103364025581588) (lf 10403029131) (lf 10403029131)) (lf 105565935550622) (lf 110016382146554406048989228) (lf 138550545711156)) (node (node (lf 86871821664394) (lf 90163711967268) (lf 86871821664394) (lf 86871821664394)) (lf 8707854109071898132620) (lf 139104933028069) (lf 98967589650476)) (node (node (lf 127554691580068) (lf 104457765847088) (lf 127554691580068) (lf 127554691580068)) (lf 2023623) (lf 1148555359906676926) (lf 130856849883184)) (node (lf 29140480991253) (lf 133056612319460) (lf 3309923) (lf 882808890453426188))) (node (node (node (lf 1171471) (lf 765702107344224292) (lf 1171471) (lf 1171471)) (lf 11953940561512800755716) (lf 9298226494919463764140) (lf 1966192)) (node (node (lf 8191210140627843104918) (lf 8707718976887310499876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 44535523156041) (lf 16712130743) (lf 138550545711156)) (node (node (lf 26941055082509) (lf 15972810800) (lf 26941055082509) (lf 26941055082509)) (lf 614427) (lf 3440927) (lf 747672308155727880)) (node (lf 1098981675319574676) (lf 16040927463) (lf 3539321) (lf 87970460073998)))) (node (node (node (node (lf 1409392645) (lf 6272631656766815633428) (lf 1409392645) (lf 1409392645)) (lf 66524816023605) (lf 132506789388489) (lf 113260301500446)) (node (node (lf 114358739894408) (lf 10737877040) (lf 114358739894408) (lf 114358739894408)) (lf 128107668906181) (lf 13577312605488510992432) (lf 123159127523406)) (node (node (lf 3691323431) (lf 1062942977795948586) (lf 3691323431) (lf 3691323431)) (lf 16174948557) (lf 16980599019) (lf 138555109113976)) (node (node (lf 7449485351) (lf 107764890763326) (lf 7449485351) (lf 7449485351)) (lf 794719) (lf 3293509) (lf 10738565132))) (node (node (node (lf 9740205152082650513412) (lf 9002776801278559600660) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 69823350956087) (lf 16846282987) (lf 1409068)) (node (node (lf 1237015) (lf 15839002732) (lf 1237015) (lf 1237015)) (lf 42336231399437) (lf 16846315699) (lf 109961766567966)) (node (node (lf 31339370061861) (lf 104465013653546) (lf 31339370061861) (lf 31339370061861)) (lf 581655) (lf 1139548161054703804) (lf 950363985986175012)) (node (lf 1378131176279400466) (lf 1013431976714764448) (lf 3424599) (lf 93467883945996))) (node (node (node (lf 13624270987) (lf 9932570644) (lf 13624270987) (lf 13624270987)) (lf 139650796011678) (lf 139104396091621) (lf 109963377180726)) (node (node (lf 156132396138508) (lf 1098968476816900132) (lf 156132396138508) (lf 156132396138508)) (lf 100949364644900102929465358) (lf 1135043461982863588) (lf 105564659515436)) (node (node (lf 11544125578) (lf 134148203675696) (lf 11544125578) (lf 11544125578)) (lf 1777753) (lf 3293443) (lf 1826872)) (node (lf 64325255864357) (lf 7315693605) (lf 3195245) (lf 12617613324))) (node (node (node (lf 13892706443) (lf 1062939682751217700) (lf 13892706443) (lf 13892706443)) (lf 1026932878649892996) (lf 8523751535) (lf 109964048269376)) (node (node (lf 12953329823) (lf 134151425392676) (lf 12953329823) (lf 12953329823)) (lf 62127843434569) (lf 17114783927) (lf 123157516910646)) (node (node (lf 103915460059301) (lf 12617924658) (lf 103915460059301) (lf 103915460059301)) (lf 1810643) (lf 3162407) (lf 74770549178376)) (node (lf 34638307680295) (lf 16040911047) (lf 3391869) (lf 747675606690611214))))) (node (node (node (node (node (lf 155655) (lf 9529851918) (lf 155655) (lf 155655)) (lf 135802505322663) (lf 66528037642313) (lf 3383707)) (node (node (lf 9597722761) (lf 1071947981517602854) (lf 9597722761) (lf 9597722761)) (lf 6912860231) (lf 140203907735783) (lf 139650862661696)) (node (node (lf 1351717) (lf 1044926379994775590) (lf 1351717) (lf 1351717)) (lf 62128917192777) (lf 13872496543863466033208) (lf 113263120072776)) (node (node (lf 130303739076749) (lf 1540152) (lf 130303739076749) (lf 130303739076749)) (lf 1826971) (lf 3227961) (lf 8781289767206029213708))) (node (node (node (lf 10000375941) (lf 8707601874500905631764) (lf 10000375941) (lf 10000375941)) (lf 106115557138605) (lf 132506789159081) (lf 139648580960286)) (node (node (lf 10403094675) (lf 11946688562) (lf 10403094675) (lf 10403094675)) (lf 8560262142083443753096) (lf 132507192074449) (lf 136355548954736)) (node (node (lf 126456052383911) (lf 7010564482205951082538) (lf 126456052383911) (lf 126456052383911)) (lf 1990867) (lf 208915598884980) (lf 122605076348942)) (node (node (lf 4228210703) (lf 129755526299716) (lf 4228210703) (lf 4228210703)) (lf 1827023) (lf 3391821) (lf 7010501415318493364236))) (node (node (node (lf 11342520453) (lf 855765297221992468) (lf 11342520453) (lf 11342520453)) (lf 8523341879) (lf 9224444023324234301610) (lf 105565196386356)) (node (node (lf 10671546503) (lf 765702100364902436) (lf 10671546503) (lf 10671546503)) (lf 12249124497688531386380) (lf 68727597867061) (lf 9298275992726942973982)) (node (node (lf 57727649128457) (lf 134151828045866) (lf 57727649128457) (lf 57727649128457)) (lf 1777863) (lf 14093884496544902529118) (lf 1004396186532397094)) (node (lf 100067639189650) (lf 1594336947366314084) (lf 3408225) (lf 882782497342357516))) (node (node (node (lf 9887797121270128132100) (lf 7674728321559367811092) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 175926222979120) (lf 132507057627309) (lf 138550679928886)) (node (node (lf 10551960982613777399822) (lf 103365099323428) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 131405532684431) (lf 8523817079) (lf 100067638165556)) (node (node (lf 1417261) (lf 134153036005424) (lf 1417261) (lf 1417261)) (lf 8120967257) (lf 3326221) (lf 639585917098639368)) (node (lf 99517816152213) (lf 16443613413) (lf 3482023) (lf 114358605185036)))) (node (node (node (node (lf 1204357) (lf 8781713106670514438158) (lf 1204357) (lf 1204357)) (lf 1107986125593821334) (lf 108807751488355205487591464) (lf 3506559)) (node (node (lf 14026924169) (lf 93469226237994) (lf 14026924169) (lf 14026924169)) (lf 1035941177416278150) (lf 1080995317913796814) (lf 136352864600136)) (node (node (lf 99517145063557) (lf 882808892198256678) (lf 99517145063557) (lf 99517145063557)) (lf 132506252353743) (lf 136905708437720) (lf 138552156323916)) (node (node (lf 1062952877763625100) (lf 15838576696) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 2056395) (lf 3440961) (lf 7010429357724455305228))) (node (node (node (lf 13221798021) (lf 7231871355800711905300) (lf 13221798021) (lf 13221798021)) (lf 105565801316524) (lf 9150634525732254580904) (lf 109962437656616)) (node (node (lf 172051) (lf 129754989854828) (lf 172051) (lf 172051)) (lf 13893214411) (lf 132507124990160) (lf 94568603549726)) (node (node (lf 1384489) (lf 11408965674) (lf 1384489) (lf 1384489)) (lf 186922882859028) (lf 139105067245757) (lf 122606956314666)) (node (node (lf 3288703017) (lf 134156257230956) (lf 3288703017) (lf 3288703017)) (lf 1585320401457315920) (lf 3440975) (lf 747674507178983436))) (node (node (node (lf 1138699) (lf 801722101290909716) (lf 1138699) (lf 1138699)) (lf 140200686117047) (lf 62129722466349) (lf 123157382692916)) (node (node (lf 253979) (lf 9002776810074652622884) (lf 253979) (lf 253979)) (lf 130306960629901) (lf 139104933028083) (lf 9150512894450206359592)) (node (node (lf 128104447402121) (lf 1062947375842476080) (lf 128104447402121) (lf 128104447402121)) (lf 2023635) (lf 115457101795695841518534718) (lf 14161362986)) (node (lf 31339638579237) (lf 1925351) (lf 3514795) (lf 846774595876175884))) (node (node (node (lf 13758472325) (lf 129752305074196) (lf 13758472325) (lf 13758472325)) (lf 12953551008) (lf 9298240007368016167084) (lf 1671244)) (node (node (lf 105014166282383) (lf 1062952877159186468) (lf 105014166282383) (lf 105014166282383)) (lf 8781650092566125265038) (lf 16712130803) (lf 113261777895476)) (node (node (lf 24741897609229) (lf 12751192112) (lf 24741897609229) (lf 24741897609229)) (lf 16711885001) (lf 3490077) (lf 666607515399782408)) (node (lf 134702859460773) (lf 16443547813) (lf 3424633) (lf 81373390077966)))) (node (node (node (node (lf 80273610948740) (lf 87970862792724) (lf 80273610948740) (lf 80273610948740)) (lf 35737953558569) (lf 132506789404841) (lf 105563719991326)) (node (node (lf 14027071629) (lf 1062942981286101034) (lf 14027071629) (lf 14027071629)) (lf 99135754527527676485877828) (lf 1974385) (lf 131955086458956)) (node (node (lf 1026915284316102788) (lf 93462246850602) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 14027432137) (lf 8523849851) (lf 136354475212896)) (node (node (lf 7449485355) (lf 13154877508) (lf 7449485355) (lf 7449485355)) (lf 15101305037) (lf 3547567) (lf 87970325856268))) (node (node (node (lf 11208417415) (lf 765693304271880212) (lf 11208417415) (lf 11208417415)) (lf 1564735) (lf 16040960235) (lf 136350717116456)) (node (node (lf 10000416900) (lf 13154648132) (lf 10000416900) (lf 10000416900)) (lf 13893197963) (lf 16577896691) (lf 100066161770526)) (node (node (lf 31338833174537) (lf 12617859114) (lf 31338833174537) (lf 31338833174537)) (lf 974937) (lf 139104664395965) (lf 116009482977316)) (node (lf 7583834161) (lf 123709622460577) (lf 3424597) (lf 846770197829599244))) (node (node (node (lf 11476770955) (lf 855765297222058004) (lf 11476770955) (lf 11476770955)) (lf 1144019871287656606) (lf 110016824881924623630434348) (lf 139650057355316)) (node (node (lf 156132396138508) (lf 103365099257892) (lf 156132396138508) (lf 156132396138508)) (lf 8707854109071898083468) (lf 139104933028021) (lf 7527082324569524437036)) (node (node (lf 127554691580040) (lf 127550328602672) (lf 127554691580040) (lf 127554691580040)) (lf 1630359) (lf 1148553160883421374) (lf 1728560)) (node (lf 64324987412517) (lf 7315726437) (lf 3178857) (lf 936852085981970444))) (node (node (node (lf 2080497675) (lf 90170691289124) (lf 2080497675) (lf 2080497675)) (lf 112713432342661) (lf 9298240007367613317292) (lf 2031736)) (node (node (lf 8191210140627843104910) (lf 104464611000356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 53331750412365) (lf 17114783987) (lf 139650057355316)) (node (node (lf 59926672416805) (lf 16375513136) (lf 59926672416805) (lf 59926672416805)) (lf 1007643) (lf 3473695) (lf 747672308692598792)) (node (lf 1499191) (lf 16577798375) (lf 3187075) (lf 1071944681774759950)))) (node (node (node (node (lf 9463472261) (lf 738671705970737172) (lf 9463472261) (lf 9463472261)) (lf 66524279119913) (lf 132506789388457) (lf 123155906297886)) (node (node (lf 114359947870348) (lf 127554087092272) (lf 114359947870348) (lf 114359947870348)) (lf 128106595131529) (lf 13577312605488510795824) (lf 136353267253326)) (node (node (lf 10847144912192706764806) (lf 1098971775351783466) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 132506252353737) (lf 17114816755) (lf 122608164110348)) (node (node (lf 4228259855) (lf 114361960628286) (lf 4228259855) (lf 4228259855)) (lf 778319) (lf 3408201) (lf 6272631652368769122316))) (node (node (node (lf 1188989886728839174) (lf 93468420816916) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 4362592287) (lf 16040943819) (lf 112161729380396)) (node (node (lf 2080563207) (lf 15973220462) (lf 2080563207) (lf 2080563207)) (lf 44535388872717) (lf 9224480056519836713138) (lf 123155906297886)) (node (node (lf 57727649128485) (lf 107763548586026) (lf 57727649128485) (lf 57727649128485)) (lf 974871) (lf 1139548161054572732) (lf 1004407181514620964)) (node (lf 11289920813158069854226) (lf 1013431976714698912) (lf 3359067) (lf 801717702841729036))) (node (node (node (lf 11476885643) (lf 1098981673104474132) (lf 11476885643) (lf 11476885643)) (lf 1581121) (lf 132507057823949) (lf 112162400469046)) (node (node (lf 19059081228) (lf 11006246948) (lf 19059081228) (lf 19059081228)) (lf 100949364644900102929432590) (lf 1135043461982863540) (lf 109962706092076)) (node (node (lf 15704883371) (lf 458800) (lf 15704883371) (lf 15704883371)) (lf 794713) (lf 3350935) (lf 6124949611188743929864)) (node (lf 64325255864341) (lf 15906709733) (lf 3342701) (lf 7231979437793722482700))) (node (node (node (lf 13892706439) (lf 1098968479770247204) (lf 13892706439) (lf 13892706439)) (lf 125357748953220) (lf 7584211023) (lf 112163071557696)) (node (node (lf 15100813471) (lf 765703199876530214) (lf 15100813471) (lf 15100813471)) (lf 62128917192783) (lf 16577781943) (lf 123158187999296)) (node (node (lf 95119232770189) (lf 8707718984583891894322) (lf 95119232770189) (lf 95119232770189)) (lf 1810635) (lf 3178801) (lf 1044909887320358920)) (node (lf 105015642841255) (lf 16040911015) (lf 3416479) (lf 747675607227482126))))) (node (node (node (node (node (lf 1161938600137375748) (lf 846774596010393614) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 855784546461073558) (lf 66528037642281) (lf 3408255)) (node (node (lf 10805698701) (lf 11141382182) (lf 10805698701) (lf 10805698701)) (lf 5302181895) (lf 132507192058063) (lf 112163608428616)) (node (node (lf 29140078370853) (lf 11140464678) (lf 29140078370853) (lf 29140078370853)) (lf 114912858317001) (lf 13872496543862660726840) (lf 138551887888456)) (node (node (lf 1062952877763674276) (lf 882809985133166648) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1728715) (lf 3277113) (lf 6051198665889813790732))) (node (node (node (lf 11074117765) (lf 9002749779680795328532) (lf 11074117765) (lf 11074117765)) (lf 139101174472885) (lf 136904835670185) (lf 98967321215016)) (node (node (lf 12013707411) (lf 104464342564920) (lf 12013707411) (lf 12013707411)) (lf 5302231115) (lf 132507057856721) (lf 138554572243056)) (node (node (lf 126455112851590) (lf 8707664936990316838954) (lf 126455112851590) (lf 126455112851590)) (lf 1728659) (lf 208915598884972) (lf 1071979316391034894)) (node (node (lf 7449600043) (lf 130855843250256) (lf 7449600043) (lf 7449600043)) (lf 2089183) (lf 3457357) (lf 8707601870102859120652))) (node (node (node (lf 13490004101) (lf 1062930883168043028) (lf 13490004101) (lf 13490004101)) (lf 69823216672799) (lf 1941613) (lf 109963242962996)) (node (node (lf 12282224791) (lf 846770199440212004) (lf 12282224791) (lf 12282224791)) (lf 130305886871693) (lf 8121131061) (lf 94569274638376)) (node (node (lf 57728185999369) (lf 97860293378096) (lf 57728185999369) (lf 57728185999369)) (lf 2023641) (lf 14093884496544902398014) (lf 122606955397162)) (node (lf 133053122248883) (lf 1892581) (lf 3440993) (lf 936825693676109836))) (node (node (node (lf 11610988683) (lf 9002893894868871446548) (lf 11610988683) (lf 11610988683)) (lf 106115691421857) (lf 139104127590573) (lf 139650191573046)) (node (node (lf 10551960982613777367054) (lf 1062939679261130788) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8781650092566125297862) (lf 8121147447) (lf 105565196386356)) (node (node (lf 26941055131685) (lf 1540144) (lf 26941055131685) (lf 26941055131685)) (lf 8120901705) (lf 3375389) (lf 639585917635510280)) (node (lf 134702322573477) (lf 15906676933) (lf 3252619) (lf 129751768203276)))) (node (node (node (node (lf 1138823) (lf 738678309751390228) (lf 1138823) (lf 1138823)) (lf 1107989974220062870) (lf 108807751488355205353373736) (lf 98966650126366)) (node (node (lf 14027071631) (lf 103365502828586) (lf 14027071631) (lf 14027071631)) (lf 1646665) (lf 1144046262788374734) (lf 138551887888456)) (node (node (lf 125906229469349) (lf 104464745218086) (lf 125906229469349) (lf 125906229469349)) (lf 15101206735) (lf 136905708339416) (lf 139651667968076)) (node (node (lf 3288686631) (lf 15972810808) (lf 3288686631) (lf 3288686631)) (lf 1663131) (lf 3473729) (lf 9002677717688710758412))) (node (node (node (lf 2617319431) (lf 8707610881700160389140) (lf 2617319431) (lf 2617319431)) (lf 138551351550132) (lf 1925227) (lf 112161460944936)) (node (node (lf 172037) (lf 134153036365940) (lf 172037) (lf 172037)) (lf 15772262603) (lf 132507124957392) (lf 8855211861385427648542)) (node (node (lf 31339370061863) (lf 1062952877561839658) (lf 31339370061863) (lf 31339370061863)) (lf 186924762071060) (lf 139105067180221) (lf 14966587440)) (node (lf 4362477613) (lf 1585320401457315920) (lf 3457359) (lf 8781397853597086302220))) (node (node (node (lf 1006739467) (lf 7010564470111323176980) (lf 1006739467) (lf 1006739467)) (lf 140200686117023) (lf 68726792233005) (lf 131953475846196)) (node (node (lf 10671579283) (lf 93469494558756) (lf 10671579283) (lf 10671579283)) (lf 8117504253868195217548) (lf 136905641320629) (lf 9150593959243499175976)) (node (node (lf 128104447385737) (lf 11945787440) (lf 128104447385737) (lf 128104447385737)) (lf 1728663) (lf 1148555360443678942) (lf 14966669354)) (node (lf 31339638579221) (lf 1990887) (lf 3539297) (lf 7010564465713276665868))) (node (node (node (lf 13758734477) (lf 130851816718356) (lf 13758734477) (lf 13758734477)) (lf 1613893) (lf 8855504637150434525356) (lf 1687630)) (node (node (lf 105014031999119) (lf 1098981674178215972) (lf 105014031999119) (lf 105014031999119)) (lf 8781650092016033906830) (lf 17114800375) (lf 123157382692916)) (node (node (lf 59926403964965) (lf 1099008059235991600) (lf 59926403964965) (lf 59926403964965)) (lf 136354476007624) (lf 3359007) (lf 765699906710355976)) (node (lf 134702322458773) (lf 15369543845) (lf 3449251) (lf 747685508603494414)))) (node (node (node (node (lf 1409359877) (lf 103364831641620) (lf 1409359877) (lf 1409359877)) (lf 66524816023607) (lf 136904835915945) (lf 109961766567966)) (node (node (lf 14027071625) (lf 1098971778305130538) (lf 14027071625) (lf 14027071625)) (lf 99135754527527676485861384) (lf 62129856946225) (lf 136353133035596)) (node (node (lf 1026919682362613892) (lf 103365501911082) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 132506252353741) (lf 17114833147) (lf 138553498501216)) (node (node (lf 4228259879) (lf 15839232108) (lf 4228259879) (lf 4228259879)) (lf 16980386013) (lf 3178821) (lf 103364831576076))) (node (node (node (lf 13356032135) (lf 7010528441314304147476) (lf 13356032135) (lf 13356032135)) (lf 4362592311) (lf 16846266603) (lf 138549740404776)) (node (node (lf 12080816274) (lf 13959954512) (lf 12080816274) (lf 12080816274)) (lf 1053955576194228362) (lf 16443662515) (lf 7084369466302363254814)) (node (node (lf 57728185999399) (lf 8707718980185845383210) (lf 57728185999399) (lf 57728185999399)) (lf 729111) (lf 139104127525053) (lf 122606552743972)) (node (lf 62126769446957) (lf 1013431976714764496) (lf 3473749) (lf 7010528436916257636364))) (node (node (node (lf 13624254603) (lf 1071938082557067284) (lf 13624254603) (lf 13624254603)) (lf 139650863194270) (lf 139104396091627) (lf 1490998)) (node (node (lf 19059130388) (lf 855774093315014692) (lf 19059130388) (lf 19059130388)) (lf 100949364644900102929465414) (lf 136905641205941) (lf 9297969755648862617644)) (node (node (lf 127554691563656) (lf 129749620293680) (lf 127554691563656) (lf 127554691563656)) (lf 2023575) (lf 9408965512754617893054) (lf 1826864)) (node (lf 64324987412501) (lf 7047258181) (lf 3211625) (lf 1062952875548573708))) (node (node (node (lf 5301854223) (lf 90170691354660) (lf 5301854223) (lf 5301854223)) (lf 125358017413317) (lf 1957999) (lf 2064508)) (node (node (lf 8191210140627843072142) (lf 9003074047650059616292) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 62127843434573) (lf 16577880247) (lf 9298077846437966217268)) (node (node (lf 59926672416781) (lf 1098976173398360114) (lf 59926672416781) (lf 59926672416781)) (lf 1558312547588325402) (lf 3490079) (lf 846767998537875464)) (node (lf 34638441930803) (lf 15638257863) (lf 3219847) (lf 10738581518)))) (node (node (node (node (lf 10000343173) (lf 6567779561946705330196) (lf 10000343173) (lf 10000343173)) (lf 66524816023593) (lf 136904835899561) (lf 131951999451166)) (node (node (lf 114359947870344) (lf 129753110380592) (lf 114359947870344) (lf 114359947870344)) (lf 8560262142083443769540) (lf 13577312605488242360368) (lf 138552290541646)) (node (node (lf 100616656707719) (lf 11408900138) (lf 100616656707719) (lf 100616656707719)) (lf 15101206729) (lf 17114816747) (lf 950363984375562252)) (node (node (lf 7449485327) (lf 9003074061943710777406) (lf 7449485327) (lf 7449485327)) (lf 1040479) (lf 3424585) (lf 738667307924226060))) (node (node (node (lf 1188989886728839172) (lf 801722100888240148) (lf 1188989886728839172) (lf 1188989886728839172)) (lf 8523358271) (lf 16040943787) (lf 131952938975276)) (node (node (lf 3691241495) (lf 16375873652) (lf 3691241495) (lf 3691241495)) (lf 59928551661581) (lf 2007157) (lf 138549069316126)) (node (node (lf 57728185999397) (lf 127554758180906) (lf 57728185999397) (lf 57728185999397)) (lf 12618104422856315682838) (lf 1139548160517701820) (lf 1062972118612672548)) (node (lf 100617462112403) (lf 1013431976446263456) (lf 3391835) (lf 76969572433932))) (node (node (node (lf 13624500363) (lf 12617678868) (lf 13624500363) (lf 13624500363)) (lf 175926223028280) (lf 132507057823917) (lf 113261912113206)) (node (node (lf 1302559) (lf 801730897383931940) (lf 1302559) (lf 1302559)) (lf 100949364644899552838074382) (lf 1117027414004498612) (lf 123156845821996)) (node (node (lf 128654404575370) (lf 107764756545584) (lf 128654404575370) (lf 128654404575370)) (lf 729161) (lf 3178761) (lf 630578717843881992)) (node (lf 64324987297813) (lf 16443580645) (lf 3285391) (lf 8707718963693170966540))) (node (node (node (lf 13892837519) (lf 11007164452) (lf 13892837519) (lf 13892837519)) (lf 125358017388676) (lf 8523735119) (lf 113262583201856)) (node (node (lf 123708011454623) (lf 846770199574429734) (lf 123708011454623) (lf 123708011454623)) (lf 53331750395977) (lf 2039929) (lf 136352327729216)) (node (node (lf 130303739125901) (lf 107764756545592) (lf 130303739125901) (lf 130303739125901)) (lf 2056413) (lf 3211569) (lf 1044909887320424456)) (node (lf 105015642841239) (lf 16577781927) (lf 3441021) (lf 8707610878401625505806))))) (node (node (node (node (node (lf 1106053) (lf 1071934784022183950) (lf 1106053) (lf 1106053)) (lf 1107989974220161190) (lf 62129453998121) (lf 3441023)) (node (node (lf 14026924173) (lf 93469226172458) (lf 14026924173) (lf 14026924173)) (lf 13893181639) (lf 140203907735759) (lf 123158724870216)) (node (node (lf 10773132750418941878276) (lf 1044926379994841126) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 123709085573321) (lf 1121531563521933528) (lf 139651399532616)) (node (node (lf 1062944631225090188) (lf 1062953972912341048) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 2056403) (lf 3375425) (lf 666609713886167052))) (node (node (node (lf 13221601413) (lf 90169885884436) (lf 13221601413) (lf 13221601413)) (lf 139101174472877) (lf 9150666052579048063176) (lf 1376296)) (node (node (lf 12013723795) (lf 127554087092280) (lf 12013723795) (lf 12013723795)) (lf 7181295691) (lf 1085498367919587536) (lf 139654889193596)) (node (node (lf 1035927981128999046) (lf 1062942977796014122) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 7852302357) (lf 208915598835820) (lf 1004392886789505044)) (node (node (lf 7449436175) (lf 129757942218856) (lf 7449436175) (lf 7449436175)) (lf 1826975) (lf 3490125) (lf 9002749775282748817420))) (node (node (node (lf 13490266249) (lf 1098959680723877908) (lf 13490266249) (lf 13490266249)) (lf 8523341855) (lf 68727060930637) (lf 112162266251316)) (node (node (lf 12282159239) (lf 7010528450110397169700) (lf 12282159239) (lf 12282159239)) (lf 130306155323533) (lf 8389566565) (lf 98967321215016)) (node (node (lf 92919941079177) (lf 103366038798384) (lf 92919941079177) (lf 92919941079177)) (lf 1777815) (lf 14093884496544365527102) (lf 122608164356138)) (node (lf 133052988022930) (lf 1925349) (lf 3473761) (lf 1062926485121531916))) (node (node (node (lf 13758472331) (lf 9002947938064399990804) (lf 13758472331) (lf 13758472331)) (lf 12953567420) (lf 139104127393965) (lf 1572928)) (node (node (lf 86441664369572064459407374) (lf 1098968476816965668) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 8191291231262545068174) (lf 8523800679) (lf 109963242962996)) (node (node (lf 26941055131661) (lf 1062953972912341040) (lf 26941055131661) (lf 26941055131661)) (lf 15101272265) (lf 3391773) (lf 6051198663690790535176)) (node (lf 134702322573461) (lf 15906676901) (lf 3375481) (lf 666610813934665742)))) (node (node (node (node (lf 1204359) (lf 747685509006147604) (lf 1204359) (lf 1204359)) (lf 35737953558581) (lf 136905372803303) (lf 100066161770526)) (node (node (lf 10805682313) (lf 882798996190953514) (lf 10805682313) (lf 10805682313)) (lf 44535120437257) (lf 1144046262788341966) (lf 113263388508236)) (node (node (lf 810742502202318980) (lf 8781713119864653971494) (lf 810742502202318980) (lf 810742502202318980)) (lf 16174948559) (lf 136905574121688) (lf 136353267253326)) (node (node (lf 4228259883) (lf 16375513144) (lf 4228259883) (lf 4228259883)) (lf 2056347) (lf 3506497) (lf 738678309214519308))) (node (node (node (lf 11208302727) (lf 8781397857995132813332) (lf 11208302727) (lf 11208302727)) (lf 138551351550124) (lf 7449976939) (lf 113260972589096)) (node (node (lf 434197) (lf 1540256) (lf 434197) (lf 434197)) (lf 13758980235) (lf 132506990739664) (lf 98966650126366)) (node (node (lf 26940786663433) (lf 1071960076816597034) (lf 26940786663433) (lf 26940786663433)) (lf 186924761907220) (lf 139104664527069) (lf 1728672)) (node (lf 7583703085) (lf 193520556818520) (lf 3375445) (lf 765688905688498188))) (node (node (node (lf 9597722763) (lf 9002812830075578630164) (lf 9597722763) (lf 9597722763)) (lf 140200551833759) (lf 110016824881924623630630956) (lf 136351522422836)) (node (node (lf 10671579275) (lf 801730896981262372) (lf 10671579275) (lf 10671579275)) (lf 8707800064226900869260) (lf 139104664576181) (lf 9372062974519473537064)) (node (node (lf 92919873962120) (lf 12616925232) (lf 92919873962120) (lf 92919873962120)) (lf 1827015) (lf 1148555360443547838) (lf 14966816816)) (node (lf 64325255864371) (lf 1990891) (lf 3260771) (lf 103363488710668))) (node (node (node (lf 918828891447050372) (lf 134150351650836) (lf 918828891447050372) (lf 918828891447050372)) (lf 5167980613) (lf 9298240007368015970476) (lf 1835104)) (node (node (lf 8191075032088930599054) (lf 12617809956) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1712209) (lf 16712130791) (lf 136351522422836)) (node (node (lf 59926403964941) (lf 15838576688) (lf 59926403964941) (lf 59926403964941)) (lf 1007691) (lf 3408159) (lf 10738532360)) (node (lf 1098981675319574692) (lf 7047274535) (lf 3506553) (lf 765699907113009166)))) (node (node (node (node (lf 4630585349) (lf 10738630676) (lf 4630585349) (lf 4630585349)) (lf 35737953542185) (lf 136905372803301) (lf 112160789856286)) (node (node (lf 87970460827784) (lf 11409817642) (lf 87970460827784) (lf 87970460827784)) (lf 128106595147973) (lf 62129722695729) (lf 138552156323916)) (node (node (lf 1026919682631049348) (lf 855777391849898026) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 15101206733) (lf 16980599027) (lf 139653010145376)) (node (node (lf 3288653839) (lf 16376103028) (lf 3288653839) (lf 3288653839)) (lf 16980353229) (lf 3195205) (lf 1062937482385784844))) (node (node (node (lf 1122313) (lf 8707628896098669903892) (lf 1122313) (lf 1122313)) (lf 35738356211743) (lf 15906726059) (lf 139649252048936)) (node (node (lf 12080816260) (lf 15570567272) (lf 12080816260) (lf 12080816260)) (lf 1679437) (lf 16577880243) (lf 105563719991326)) (node (node (lf 57727112241161) (lf 9002866885365735079978) (lf 57727112241161) (lf 57727112241161)) (lf 974919) (lf 1139548161054703836) (lf 122608164306980)) (node (lf 11216124835161333661736) (lf 8302034753247350751392) (lf 3490133) (lf 8707628891700623392780))) (node (node (node (lf 11476787339) (lf 1098959680723943444) (lf 11476787339) (lf 11476787339)) (lf 1144019871287656606) (lf 139104127639725) (lf 105565330604086)) (node (node (lf 19059130380) (lf 1062939679261065252) (lf 19059130380) (lf 19059130380)) (lf 100948774286038799349235726) (lf 139104664461493) (lf 100067101294636)) (node (node (lf 1400875) (lf 130849266139184) (lf 1400875) (lf 1400875)) (lf 9076798002143725928598) (lf 3162371) (lf 1728568)) (node (lf 31339638464533) (lf 7315693637) (lf 3309929) (lf 1098981672567603212))) (node (node (node (lf 10671480971) (lf 1044925284241702948) (lf 10671480971) (lf 10671480971)) (lf 112163609419908) (lf 69826572574799) (lf 2080894)) (node (node (lf 8191210140077751713934) (lf 129753378816036) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 53331750412361) (lf 17114783975) (lf 105565330604086)) (node (node (lf 59926403915789) (lf 1071960077353467954) (lf 59926403915789) (lf 59926403915789)) (lf 1827037) (lf 3178789) (lf 8560036922513145774088)) (node (lf 31339772796967) (lf 15638257831) (lf 3375485) (lf 90169483231246)))) (node (node (node (node (lf 11074084997) (lf 738671706507608084) (lf 11074084997) (lf 11074084997)) (lf 11511308765289750364200) (lf 136905372803273) (lf 136350046027806)) (node (node (lf 114359947853960) (lf 130852622024752) (lf 114359947853960) (lf 114359947853960)) (lf 8560226109437932765320) (lf 132507192107241) (lf 136354475212896)) (node (node (lf 127005875314855) (lf 801734195918815274) (lf 127005875314855) (lf 127005875314855)) (lf 16174948553) (lf 2072701) (lf 1004407179904008204)) (node (node (lf 4228210727) (lf 129755123646526) (lf 4228210727) (lf 4228210727)) (lf 778271) (lf 3457353) (lf 738667308461096972))) (node (node (node (lf 11342520455) (lf 81367618945044) (lf 11342520455) (lf 11342520455)) (lf 69823350956063) (lf 16846250155) (lf 100067638165556)) (node (node (lf 10671546515) (lf 765702099828031524) (lf 10671546515) (lf 10671546515)) (lf 12249124497688531386436) (lf 8389566579) (lf 7379562407478526738462)) (node (node (lf 31339370061833) (lf 9003074050948594499626) (lf 31339370061833) (lf 31339370061833)) (lf 1777875) (lf 1139544861982818492) (lf 14161313828)) (node (lf 133602945179827) (lf 843877) (lf 3318163) (lf 103363488645132))) (node (node (node (lf 1155085) (lf 8707718968091217477652) (lf 1155085) (lf 1155085)) (lf 175926223028272) (lf 139104396091597) (lf 123157516910646)) (node (node (lf 10551960965571011592206) (lf 8707664933691781955620) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 131405666967695) (lf 1135041812513980596) (lf 136350985551916)) (node (node (lf 128654404575370) (lf 114361826410544) (lf 128654404575370) (lf 128654404575370)) (lf 991321) (lf 3293449) (lf 846753704886501384)) (node (lf 103915996995749) (lf 15638241477) (lf 3375473) (lf 9002866868873060663308))) (node (node (node (lf 113810124955787) (lf 765703206855852070) (lf 113810124955787) (lf 113810124955787)) (lf 1630279) (lf 140203907735787) (lf 131954281152576)) (node (node (lf 15101075617) (lf 93469628776486) (lf 15101075617) (lf 15101075617)) (lf 62127843418185) (lf 66528306077753) (lf 138551351017536)) (node (node (lf 103915460010125) (lf 129754989428792) (lf 103915460010125) (lf 103915460010125)) (lf 1810587) (lf 3244337) (lf 882808890184990728)) (node (lf 135802505322675) (lf 15503777959) (lf 3506557) (lf 765690005736996878))))))
set_option maxRecDepth 524288 in
private def p14542 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe8c1764555874a15522a6c3a50a9915461d2855081eb0e9c07a40ef874e03ba078c3a701e103ce1d380f28a9f0e942a74553874a154a188c367062127fe28a89fe9553092c5314a2d89e628b24e0c36713812a9e28e851b0906282451c850881ef0e9c07b4aa5850e0c241504aa386d62a8620f8506941b13dc5064a9f8a2a27ca54ec3f30855238e0ed81dd11c501de1d380768b6313242d8431187420e4c18883b6953713245404a998196280a2d3c5cb0b4d2a5e2db85fe94a70e8452945b18a4602bc2d84a9589da142c28684cd141115b6301856d14bd0ebe1cc83ae952717a428045878b0e097a28cc5190a2e0f422cec5ed0b3929fe53f8508951f11645474a91872a295a547c45507a12a361ca85929517133c26b8a3695130e845024a1189e2134c28549bb94220cd419989ba950f134c2844a57874203ec52b4a43874e0a1c1848a4293e70e9c12789f2950b0e8419083b49507159c2c44a81815e15a253ec4ed0a15156605780d483df07bc53e81f0800b00142df855894ff127c29c49af873e09144d74a7d8052044a52fc39f14bd16de2e585b68b53180c2d445df873a138c23c849d0a92289c2ef4a7b86e6035253cc35f015e13141964a598b9a098e2c88262945f0e6452d8a2f14b117862f185e088cb0d1c2324a77872e117c29b4903872214dc527845f05691dc648181450ee1098610e81b104c128061cf8a0094eb16cc2c449bb873a26ea536ca6d0a0528761ce8a1c94b3086412e42078732144c52c4205840a0d541034a738ad6172c2ff49bb93760382531c4f9074a298a300c60104bd29c611d825c94df0e8452b4a6d881617a250ac4e31429282e1cc8363141529ae137832894d313cc27b83d08b270e8418d8367076916462c9859094cf18242d6c5e30b59299622f831905a1298e28a854e94c308d412e4a03873e09145014a5f848226ba52ec22504d5296e1b183ae94b3151451483ae94af0c841dd4a1b873a091c50d43ab86c20c0c1d54a5580fa0c12175c30f05d5287e2898a1e94a70e4c18a83b494a3105c1e88a4f88aa146429b4a3b87c204424fbc3a7049228cc4fb80cd0025280e2898a03135d17262c3858f0c06172c2b685c914760382526c393062e0eda501c9b9143d280650180e08c0328043004a4b874a0934078838f0a9d28d651a856c9493147428d83d0948f008c522c0b1002201ba516c3230a3612ea2bac575145a097a521c07d05cd29062e585c8947f02940e14a3d872a14ea504c417141128ee19a83ae9473133426a83d089a313b41d284cb09a214542a68a3788fe120c1e84a11873a284251ac6030b8128ce1d38249018a03c2508c3af0b82180c2b68601142101de067807701dd28c64d8825d145f1724516c5cb0b1d28ae1b5841f0a1928a62e08a278c061802512c41f095d288e1cb845f0a7928861ce84e90472151250fc39d09d209142a24a13847e284a50ec5450c02180c2c3825c943711e42a34a0f8742283a50cc1b304bd17f614382a08bf3271c29145b38bf617e22d8c5fd0b660cb22cdc5b10bf6166a50bc523138e26c22d9c5ed0b6510361ad832d081a26c250ac39d0a2627f42a285f90bf61812509c39d0a2627f42fc85fb0ade1814508c0e106761512507c369140915a619685b30bda15a406a4a0d87e21532505c523075e271e4e385f8941313b41d2840f07a2147423f854c940f13c428545678bf6159a502c395077111961aa850a846f08dc2328a0384ba15b4500c6030b0d27fe1d284ed0a9d27f6289852293f706cc45049f98196119406a856d0c0615924fbc0cf01e10ffe02985b887fb0ffc1fe835693eb10f424449f389f2153a0bec02300dd057e21b805302fa057a238c53107c611c24f8c43702b50ece1a18345076516661f8848883cf02940f389d88a1f16fc2cc444f80de0b2e16282cb072110c61f983d087b310c41ec844e8a1314241a2850e93df00c409445618bea15822abc557000927b629a852d13590b26164827c93d700a40f481168b0317cc2c0453f87160b4229cc53906fa14fa4f4c03506ad10a61f8842893cf00940bf810e8bb700c4092455b8ab6176a2bcc5f30af1279601583ed0229278e063820c837302840dc49e183be11ca13cc02b07da09e2169c02b05470fb413d4003826a07dc151800303750b3e169837b059d277e15782d093bb00ac1f6811293b7110402e815e93b312d40e349d787d612d40e3800b022d16e621e815c88e7070c0e2800b0792045a237c46f078e11ca2b8c6030ad90cf619e85710bda16e24d4c4b503ca13724c6c9a909fe26324eac3d1090a11b21d9c3a1076615341c582e48b3f178c2cf49d387420d9c18e83b693a3001c1f4827a93870e841b483b885330e8c4e1429785320a5c1ab49b5936a03dc4e7c0cf00250a8e1f7811a853f0a8c1a1829e939b10ec21c8390881b170c205c5fb0b610efe20683bf0815034e06989cb8b6617b42b449c98ace271e2fd85c2938b0a94160430587460a1c155830505cd270e14382ea93830e841888393076926fe25c81c68ee31dc43bc81350ef5123e21e8160891b123c1e5848c937b13e412a49bb8a8a26e62ba85cb0c1526de02d815e936b02fc06680f693670f742134465873e032c4d9445788ae11941e849b3846e26ba4d8c39906b60eba4d7c0bd01c126b602880550721) (q (ReplayFast.packedGroup 6 0x49a4dbc3fb0245048601881208e4300bc09041918e4206424bac02f07ee04923a4c9b90a951d0e28989ba8d6f091435b4725892212a208dc02d023506463a481910e491c861d183a7032606640ce87430e4200c4027808092971434285840f1471176e1fd85da91db075c476491f88f60bec16c420186aa15342a783fb040204a2074c0ed01d209a2467c1d7039a233a242c43308d10a6e242828905c909ee14d83df004209ea47dc3db07c6141a469c36105ee0eb2304c6090c1616b452082d506620eb23ffc7bf11a605dc4b0418b8316056a25cc17b004a01ba0fcc3e507d214e20d1c3eb0221066e13389ff0ce6252c11289750346252c55482250972089c28a85511312063c46e891f03f223ec4f7819b0ffd068e4a58aa9044a089c0d18975842219020d1c4b90a2a15444a2895103f224044f7880103462374489494d929a256c0e781cd039625cc4248b2111b5252e554865491eb232c47a816911b1249646d87a902ea23da488c79911e722e40b7889691c322a40e5887c91bf26dc1c847e1927225ac0b2816902ce23cc4cf81830fc1237621e815a918306bc450484b909623044a5816511bd23060b4816d119d212e492891102e6230240ec84b11ba23840ed881c91bb07640eb884e909725d442581dd11b92cfe1f381109623018406c49ef87f627ba330c5411622198237ac4c50ce51b56021809e85bf12bc16f84a88da71b5422484470da51b5637a844b0da92c6658c85c28b4f0dbc16a4543854a11dc16185a70a8512e60e284b9096e153a061c35301860b9c15980129107065c4414ab7956e03ba4e7c0cd01ea03cc06189ce967b29a42a9403f808600fc0094183804a060a59dc0cb0ada26c259cc057091d28d651a8aae966f0f3c26e4b27808e2c9a078c4e9040d033606680bf01e12cd6264840c82bb00440ae4467872e119c29e4b2b830a062e0c5805302c12ade0618ab687270e4c59543bb861a0eea568cad10772292e1a2834714952b461bf837d049a2b44599c24d0a9d29b62608a6c862b0e4c18a4b3186ce0c741de4b2f898222f2596c30d09152cae18b83ba959b09bc4594a6d94da0ca2073c075159a039a594c44d0a492c9e211831f053d2c96230818a918b23145938b2512292c9e0b281710f652c960b587be918b234c46281670f412c8e1e684dc964300a458fc3eb022d177e20185de963b11840c2466189d21982514c54914520eb21f9c3f507e60d5a58dc35b06ba1a1a58cc5a305852c061ee8b0083070f9c0c18116962f0e9c1d28258962b09bc1954b13952e27f2588c4e309ca1992587c00902b9169613785a4961b0c2c1dd4315862a0eea585c4d70a712c262788a2a816f103c28440b5816e002c05a4b07844a1b42553c4ed0a9e2a9c2a94b0587ee04a2581c3190131281e1b48a0695730d7455c486d88f221b2020c04100252c061ed853895ff144c2d8456d8ada1702566cacd05b52bf6010827c95f708cc1334a35946a26c257cc3f114912bde2a7855314fa143428e851b07e20f741e84af5804a045a579c3e308660f422f9ca270be51096212850c935f032c4d74af181960382145c28b06ad2716057885c8b4b27142d283288b4f169c3054aed87d209d24e4caed13920eba577ca41075d2bb606580d495d7121c2a64ae988be0c642574ae7804e09da543c421150d180e140860295cb10842864ae389da1432570c51515bf13b42a64add89d22ad256dc41d07a12b661f6827c95af16b42e3446d886611b256ac36706360ef2569c24f01e12b461aa80f0959f10842844acd8b5a15ca565c33b0a050b061b882c0959313d40df84ba958f0dbc2a14ac589c6150a561c011016113661ee89b3079a136214ac2950b37166c19445b980ae16e22a2c4e30a890b864e682e105692b0614382e6957f138c10342d785020b5a55ec04f00dd179606385e495770da41da45218a261482552c04706d610945524ab984de0cac15f85a58b4a16d255bc0bf00252ad6289854489c30e541dd44db89c20f2426d4ab386d20ef22ddc3fb0251001600285ba956311e42a44a5b89f2153a528c3670769286e04480430ba1278e08e89e2866f0cdc28049f780560fb408b4337866e0a4a4eac487136b14542a64603854a0b522fdc479048615222fac393076917ce2898a1a8bdb0f7c13a410d821a042c13e45eb8bb212b22f2c0c10025178e17a8447057e0b542d485a08bbb103c52845d9886627522e4c0c513ed0e661cc85c88ba30e9c4da42eb87460baa2e5c39914b5038e1cf80e285af0e6c16b43b187320ec22a2c39d0a89039e1cf80e681bf0e7c06f40e5873e03922a3c39d0a8d150e1ce85428a970e742a542dd87360b7216dc39b05b50b561cd82d485b30e6c16c456b8b9615aa2c1c5e50b05165e2fa85968b9f17d42ec45a58bc616922dfc5ed0bd516f62fd85bc8b4717ec2d143758c060dd22afc5bf0abd16162ee85848aaf17cc2ab43c38b9e0f0a2ddc5d107850dd62dd83748b7b16f41ba43ab87320eaa557c0bd01c30e7c07043ad87320eb2556c15b079e056400881c68a930e742a44a0d874a2832526c3a114992aae07f8a6e940b0e9450249a987d626a24ebc1e513ad12ee19184ba87770e841dd43b987420ee21dbc3a1076d0ed61d083b485cf0e8c17343bd87420ef2174c3a305d10b961d182e485db) (ReplayFast.packedGroup 6 0x74445140a3814603421e0c48f095506ee07d89d2827704ec3ff411b8af2160408d83c1037521de00f83e102291e8625a81c483db07b45ae405780ae058209ec7a10279207e2438ae0805f00bc0a380488fff21cc43a814110ed075640f81d511cd1e863d087ff02e21f523d0c17702e61efa09ec8eb0f421ffa09dc13d027604e4453413d913604f444c428b87fa0a2a2aac515147910fe21f815a8a8708a42a1454b90de263c0eb88f8876f08f4558437184b603821a9c4f90aa90ce603e83b701f60dec1bf82e706a603ba16ec0e501c60ce419d837106e60b74533854a95ef0a441384575819615d256bc321156525362608a0a8b8b031c10440df81720d4c06f43318ae617142d6833105b50ede07d83b688830d7458a405d88820172061c1c9129902fe05f80c2852b0d7414a4a8b855a110a537c571144e151c2a4837315ed1e860ba87a094cb1d0c0aa4a1d8a2614924fdc4490a4926ce20b8508800b12fc26380048bdf0d8c2f7428786120a1a208c41908220f42163c9c70a490b1616382c505c9190e260850085b315342a78475046617140718371075a2b5c16c462989f2092c2a945c58ae217041d6459d812612ba144c28905d515b61cb8a64860b15b41d642e184560a4a14cca2d146d0a4e28a8a2284bb14545c18a8b0a990386070866684370b842a741b98c52086c3214107943a29bc12e40e1820e03844fd88b50ce103864fd866f053206e411d85cb0b820c1433880cb0b9617042b880e1067201c42e2859d0b86102c2b38b8906320a4c33541b98cde06e42e54427941a109c4d98536971706d412f43998732097a577c153029e106c08b45ef95de17ba5c4c0d700be026a149c2fd05252e1e137866a970b086410e862496830d8c2c7caef0b1d29be2c4856714f522d61ca8a6e85330a64083839513a619a214cc2990cdd22b60b78a82860b15c406580e2853319a406e8299168222b214cc5cb0b8215c4065823b01c601c403a866d06120c1414c866b090e19c418088b49707145453b4b8186fa153a083c1070ccd2dfe2268a0114e614925bec5bf0a0104360238423021a2c9a5bdc4c105fd2de618c809e9507097c54180d696ef02f43314a71910a065c3fa4a0180c2035a456c2551161041e08386748aef280412e41b98b9a16445384107820e08dc32a410784b6130445e835f03e622b40e480cb0ad202b4457822f03c207ac0b188a9114621f410e8107037215da370c4470dc12b2e4d682b48bd309bc2f485f08aeb15d4070430b8766121c185837b06fa0b941a8854c8c0719b417886688be30bc430141b98b0206e2131c2630be11c8e0da872294032b2c5004b7584b62dce11688ae96e308ec07142bf8a4a0dbc15f4acb8b160cd456548ad89fa136c12d822d16e213044564b7196de1bc219bc32107790bfe17f833696df0d7c2628b6181962a0237bc2450ded17a65b085e896db09bc2f4433784de100c19b45e986be0ca21f2c3e504e90cde1b283368b6b1454128854e8b3f135c26783d085270d94137832909fe0a4a19bc3290b6a102c2cf85e9066d2b2e2df8aca96d70f142454b0d87ca0f6c14e43b3890e0c2c58683b307692da627c854c96cf0594477442787b6109a5b2c1b312d516f615285bc96c70c2414c4b618b5a16d25afc3fb02a52b660158ad8804309dc13a827900420f7c0aa41f983f209d25aec02902292d6e0148b4c814b02940e3405d80ba05825acc44b11711b8622686e096af0d141a3820896ab100c3344a5b8496296a5a9c205041a03040e34b51879e056a0ffc1ff03fa0d5a304c4f90aa50d061a0839085e70a94179847d0c1215225a7c2f307592d361f3811696970fac08a4b49861e0ba250fc5f7144e287a59bc4c50ca11486125826685db13042268520856701f407940df81be01c41764287850e0aca183c3c7166d01061b38307050e0a741508021008125b622385268a8b15c451380e306e6151248dc41308362922086c10d02a923d647a891b02e6059449f491b92da05b448d442b878e0f2c215459b86960c8c01ec1c7041500ee2cd8292800300ec000803c8d5b111c22686ac876f0c341db8343068e0b9c1c680ee8d6f08e435b45fb89d217ea476c1db11d9284e0658a12897308942a142018a262882019c0330401014e02984b8968f015c0ac4b2186d229f2569c0c515a52b4607e8ad0957707b459049bb872a2aea11bc215046d25fe1af89c88aa302bc4bf44f78a2608fc4dd44f38aea038a170c4f709e6292451b855085ab0bdc14082d480b30e4402c82e08bc70a942f149c995360dcc2d8497f86b627224bec97f0f9e0af44be454389a614e217ac2f50a852d162d989fc963308cc1344825903a215c0e588248a7b0e3c29e4af78676038256dc22704d527e63a8892702e6244a3a8c16502da25521d8c2f3054a2c641d8474588c208a429c4485818a0832234c0af13f10ace03c82b305cd10d62428469086a15323a1c41515b510e61f8843907a11cae1b484ed15ed1c8e224849a834f032c3a1419183221d143a881a70e450b263a7872b0e8d009e01383e505910e9e1d183a70e6f001c00480808e57059439b47298e561ca2396c05302b11cae39681650e552d0e1f0802502252d0611f867694730fdc09149b987c2053400f8112824f052c09346bf84de1afa093c3f7005e))) (q (ReplayFast.packedGroup 6 0x5ac48945df8f1e21ca166c27515da0b322cdc4c116d903d628e80f48073093401c43cd89f226020dcc3250371000e2198002805f007c01742e195520b821a6c35f14d906e61a6859a82872e140dc4141847e1bda09bc3c5079a137a09ac1e101522762098c131026a1dc40a0813f0eed04d609887731202050c4834131826a04dc09781310ef904de09a8779026e254a09ac12d026a04cc3bd45d7872e08c22e4c3c7161d03ce5a380f302f3033c0ac407f80fe2d1c46e87ec827704ec487819d0ff904ee0cc8197101502fe05f8199032e1e0a05fc7ad033a1e0203fc1790bae2ce4442807f11b6065c3fb407f817e175c1118179091e2ce40068009002217240e189cf00fe054409d87ff0c4902fe2eb880f167221240cb87ea80ff0fc421e824d091e12444fa8009019e01fc25180bf01dd175e4508885033222ea2d8c35b0b61175603a8b708b570d144da43e98b56181c1f4454988fa08f42a445278982149a2e9c23d11bd169e07f8ad68b4303fc59844ff848a13a43a489ae86c3000444e433186c217c42d484fe85bb01d423e824706620b722cbc0ff07251606124817e8af30924134455f863201b43f8455d849e23aa287c5230b662a4a212c36b08490756126817e83a7143c40e81cf03a6075227fc5c1169d11de27f88d5118e059c3d1428188ee0a0229ec36914a508e611c80f08a1f207441281cd03a2239a0a6c14d10ed069e12381a687030e1c1c0835689ff13fc0b8816b122d13fe3e081650f6913be1bf853c85030a0413785e285870e6c1528375058512c61ae84030c85125e3de879f02ca1ec2199c3af06662ad2236c045022511ae0a78b0502a90ece0d983b28887108425742f389d2090c1794427872a109c54243b7944e0eda213c3450b69102628a842687df03ec50743ed86d228421f4c28105f211dc2d38ac487b7133c46943d586d213c457243d3847a177a1dfc009022d0eee1b48ae48587168416143b38c02151a1aacb310db50c1607d8ad6856f0c844dd428b86d20c6c20f8a2b0a120d4414542a3849e1822150c43316d611b2145c29d05420fa457e41f793d20a2a01dc35d04de0bc4140803a8297082c0a5897483d313bc207850c834712bc57984ac82ff03e4134414581960c1207ac47f0885011e276855315f2153a01cc0f501e60d541c78b32805b032c54d402b967e068c29c402981fe0eea00bcb0d095d00561d9848706fa2b7a001c3db093e11aa000c00102d22282000c88b0002223c5c08871088a058c0018015112a22340f4810f022200a400f83e110221db444881db028a189200ac1630f2a0fac0f48113004a1e42001c88d170221c4000888f02fe0a340f4812b088a058c47988870f2600943cb889515ea0f84448849709fe0efc2ea8597064e204400b80470ed900060bf828d170221c40b183ed0056277408b812b0392222c000876d1372051c448888710fe0f4c24b83ef081222342e9879703be15e42c08895111212c4001400191162e04438802b02c6000444a8797111900065c0887102c62774095817f051a005443f8149110e224424b84ff077e175c2af8000802b2e04438802b02c60fb408b81c913ba04ac0bf828d005a0a8c4088015007215740fb888903be22320fbc0a103ed0a8e5c0887102c60fb44f5888c83d307a40f58b89102105fe3f7876d170221c4222816311e6221c3c9888d054605fc4ee8891111e0a440a1862a8547058c5c08871088a23cc3c98025110e22343cb88950fde1db409582a313d607a41f083ed1122223c1488497002e143c2eb88ab077d005e00b83d5056e2912151cb8110e211144798793004a20445c682a3111d2e360b18b8110e211144798793004a22343cb8b89864e22523f7cb8110e2111447988870f2622345c4814710fe065c04187ee9713058c00f8797112a2774087888f03d20c9c4084b8182da225a3cac16307d62bd448847918f221e52455c4ff11151e46455816f11191e3e5c0879102ca1e3a5c0c17102ce21c23cbc1eb163d1e4e3c9879702d21e421ccc0cb07312d7611f8a6e96172c2c2204ac789c60bca469c51715910b56469847d0b8216a45138ac705a92d0608080e0962b01841d84b0b8b5e16a42f84af781fe270a578c36901fa0ef252cc0fd151113de06584f68a8715c4578445788ae150a2d2c0cb047e035c2b28571144e2bc419d8ab48a0f0d9426085a487bf172c10e8a58859b0f7c2834273871a0dfc189827300d60b32150c36b054107b61f581ec959713b45c089c287ab0f5457b4abf89c6152246fc4c1142910de4ed843711bd1b0e26487188d631b0c3584ab18646071a358c4c10d611b0e26284c90d851ace11d82350d65299e565839090e7299c43948bf82de22fa533c88702d61e4a530cb4104bd260621f88dd0a99238e42888e31301294622c8b0a913f128c44f4a3d89e20822073c28101cd274e1138266932b11842a1498f86c62afa2c7c58f04bd15d611d857491f3085453045df8366177a083c4e90472041a477c0350249227e504851b15bd220e23c8a6e8fe72654477816d1265161e11f8a6f0b0d154e27685528fe3118c16747ed8fda227c44187f28fdb1fb40ce81a911011fb63f881990fd907de0fb811a91d703141a9838f01ed229e07d8b3091370c745284899849a066a19cc30d067105fe0bf8b428fff) (q (ReplayFast.packedGroup 6 0x1e5c0b581750f15051e0618147048a03e430840c3844e18e406181478eda19da071c01f028e043a061c0c302ee009c1328227044a06940c081d101c605c40b98989077e07343cb87cc8303069413289d705960efc1e4820503010f261e48988877f06944c483bf079324dc0ed8834877f08140b942cb93d60f24052418182ce05bc421818112cd0816102816712a2076c4b442059312076c4b487df02d2060c4ce41d19312248c0e781cd0f2a24da0d2c15b02b205f61e383be82ef03e4123861082e32aec0c0879302d205c20b9c8430f1605a40c1885e82e325ec4c381cf133905ae0138265044e14c44c48abb10be07344bd40e382ce05bc3c9853112cd030e11286e3004e1db41328227044a030c37786f301c603fc37640e38b9617042b880f90d5e032c1238a6f01c606744b540c381861e4410289d70145030e27885090a1a275c1a38a3c814713c4232820c804f089c11281d10da2030c013816b0e7205c4051416b84ca089c112872d0fc1028e0138265044e11dc38e82cb0e3e1e92013c0c3044e05ac01380a30e5a25040b988cc814705940b488f6804f05ac061818f044e27c429885350e961d344a180a31076009c193893a82d7030c11385c502fa27c40b281710f71030e061822504ca1cc43f040c3818605dc0aa8731011e05aa0bbc1770e621db4219891d034a25c20b5c16b11b510ce219849f0b311cc60bb852d0a6a089c3a9417792de1cc43ac88da82db1dc40b68177117d05b63ce816d0f5d1cc639888db123a05b44b74731844e1cb22a8c9f90aa1113e3d38167119502a600580a9089d1aae39e81690e611546461816911c9152e3be81691045040e0b289f902e60764081893e83cf02d40e941d1844e18e40578225016a0742061c0c30c4d0746424854b104e14c40b9886a820b089432040c3844a1904113822503a2030c08280b50e750746113822503ce15440e8813f016a02bc3b3808f0f09074611380ff01f21d5c0e84551820a18e20f3c22703ce05c431c41e780be03e407f822703a205f6113817d0b8a1cfc3a087a483a31b742a886aa8397079c0e5883f03a225120e5c1d7039620f20f3c8d1119e206a061c6c511b6030c4ad877b03ce1e0a39dc0af10351ce6132873b0e72089c3d184770f4a1e7a0b5c91d02d61f223a9c7530eaa10da3acc1770f910b2e3bb87c082fb1ea446d81671199028e296822713da05f405182ca8eaf089c3ab88e912b61d640b2879b12561e9629a852d086d1e0e0ec813912e51e06192878082af055c0b287828e4f07640ed881b0e4e1e1421b816710311e360ee883f02ca20ca0afc1d7108e05c40b981650f1a21a40af88388a97152c3d287ad83b2076c41347a590b20774474479f82e205d447847938f262542051c0f901451e6e4c5817311d11e5e1f58af48f2b2aec41a479392d2073c4a44791829228ea0aec1c503860f3c0ae41038206249c0eb81cb0efa079c425478f860e056a3c1c73503ae20c43a8c16d10891cd63a889128e672344399881b0e6a233c3c0c13507211df641b883102e620623bdc8490186075c0ed88db13ae25ca3bcc2a515711dde3ee81730f451716492817302e21f922d5c5ab1511048e10283fb0246049427c85c48ee713b401c854e8ee31bdc46b891902d61f1a199ca2714820cca3b6c26503351cae395876d118e05bc3d1476d82ee05b43da472b8fba23c40b5893482fb26b40be463586d613b45504441815e15644e584408c6718cc31889bb0c6903ae581809f01d60202168c39705a11c660a485da83030f9c0c089ea8567093407c82b28d3f0d7c1ad869e8a872284132896487e7146c28e8a3716790cd62b283350a85064e450819311750ed61ad8a9a80af002456140398c8200e406583f300ae0ed438c8655155e15bc2b385588e330fcc02b82330e55015e3378551007300e402b866680730fcc1c78611049a154c07c8ad3007222c459c89ef112e067c44246c394be1b8a1f9c6410ee6144433984c30a460f8e2ff85b714f10ed628d8515140e182426f438792ee251c0c9819d0ed904de1818144814f131438c40578c82145412d822d00ae1dc41da84ed0a3614741c383a5026e07144df80a71322093c080877907c60da41f983d0826f145412d822d016a04da304c4ed06d22c841ee850c87c713b4080877907ba2c8209bc979130602260e6885c80af096c02b851516e5015e3bd84f90466145412d822d0a3614741c78777026e031407b83b500ae2d4c104811f014a29243a183e3010a02240c48a6513ae14221dac7730a2a096c1da413784661dec3bb825b020204dc3b98515076b08b426d899709861b0a09bc51d0a2a0df41ea8369164218241da813716591dde11d861104660e3c3bd80c501ee13e428d877716a51dee11a86548ef314341b481008eef176c30443e387ce0f8c30047738a2a19d23b8c51516e91db6402805712410c961928ab08b9302d44e2427784ee172413a4495857a18ea228c3d7092a10bc15e84508693006c1a4833f0092024414e41c786460c940f081c686830cfc1a0474992c21efc0b789148def1bdc0b8817502ce232237bc6f70f4a05943db46f782d205cc3cd4643878a0f1c244460786ba29aa300c8e311da20840ec885a8be326f4128443189ea10c22f1c2c70759125e24b85e311a2059c46145e382e2) (ReplayFast.packedGroup 6 0x8c230804b03e6030c29c80f901fe062400c89e503da2d2c00380090016010c046831f061e2764026848f095101360f980c308c20bbc0c481631552096c249851f094605841e5842d0856049427e804f00ae0174031807b009a1d7409987aa80f71fe4099876280c7200402687bc80bb01740318765025e1fea02ec13f025a1d6c026876080af1b1c02e81b70afe160c110805700c7013405f40578ff60664403404f809e018c02b81b70afa173c05280be80c7015c031876b025e20a2031c13f025a1da202bc057107d013e027807b00ae255403187bc80f704ec05f8063027e04b43ba4063810e158c2ad897d08a5013e363804f00bb01ec4a7404f836e15fc2be85830ac2088404e404b812a0534257401983e6003c061802308c2062402e856d025614e40b180f901fe2aa412d849300860bbc046831f061e09e402784a90292108405a8307135205840258083036e15ec2be85610b9e027405f80a50032018c09d8387057a02840e6877f0236242a052c0a50332065c3f440a5905a20ac228882e813b027404380be813b1f9c41481a910a9021e00c897d00c5020e02b8801120206a44ab4057816a015c03dc841039a251a02bc60d0ca6192416e864a809f10f42518b5f0921010e04c8b390955008e00780f901fe07cc0618aa913ee00ac59381a50046060c5a680090016007c06880430132047431c81f3018600ac0d2802308b22d3402b83a7003e2d6c0c1845f04ce013c1bc837b0a5e0a6c5678a8f06da13d425d81ff03f60b8c2a1807980f201660b387d880af0e2c14d8518809f06944fb853b13ae013c02c81670f9e1f2c3c487d30ebe015c3e840598e960164256879100f324bc0cc88fc809f013c3de87bb0f8a1d743c387c300af07341478644809f253c420895d128e257c0e682bb0c8d010e22a845908be07cc00780c304ce0c3c25282b502a6080c0fd811f151e146419184bb0a5e0e4431c874f0e8e059c38d40238a721e5c31c80138e92004c01181670fa9008e496801382ea05a43d9400f95522974007826b044e004c087801d0046010c4dc8117095e12a41e283c7061e1242011c01d013a025c1878af5078a0f1c1f08724803b060c0e78b4c802709ac1138a5d001e09a400981d111421fd446e801b833a22ea009c01304d209ac1138a5d020a007429a85310a5a117c4f88023148e074c19281fb029e1ca400d4023816a008a00ec26b020a004c1138a5d003a2ab446e81e7095210843c7401d802609a41358a5d016a03bc0b68105007a05f40eb81cd0a6614ac42581c703f604d425a814f02a2024420d841309560f4421d89cd0d561cca009c26b044e2974007818102720414009809d012e0c64523801d02da05f401e81cd109627640088049801601ba01ec77d02ae00c62a5881a803b29740078013013a0c641358227012e291c1878269049204140c085350a6214b402481d3064a06444f680a901a2240a009c26b044e04e4082818114ba004c0b5845f0e52177c52381d3064a006e29a852d08be008c4d6801b00dd004e135822702720604298816a801f09ac134824900261cdc071816302222d1c5548105009e02040078031018e02c402b80ef010e12bc25583f1003a124427883cf0079015e0b185350a6214b422f8abd0045013e027805701de14d4298806b8a5a008a00ec0e304d20924009873702c604445a38aa900d603bc043801c80d7058c22f81c0803b058c25780ef07e22af424885d7078e0f3c26e8a4e802709a4071816302222d1c009845902d5004e18783a304d2038c0b18111168e09ac082801d00262af42eb845f055605b414d80b50a3229dc3c081030395004e00e80e304d6041403c807b061e09a40b18111168e03bc04f85350a6214b422f8013004602942f28a8f0bb213ec0a584ac804703bc24b816300d50076071826b020a09a40b18111168e008c041801d092e03bc29a85310a5a01ae0e9815f064a1c9c0b9402384d2038c0b18b4702220c3c135810502e201e4124800b01a2027c0358023032614c40dc88750f1a24a40b289588373057c40681db10f5057e0ec815e83270e8c0b682df09560fc42ed851903720164299817d8f5a23d20b8c043029e027c10181fb023e008c0b881cb02da040e4258103039a152a088c249155209ac1128111023a0c3c0be8af50daa045a0bec3e107ce0b7a08ec737022e2d341f08111095212bc0458153023a047c040817d0921044659f8a3b022212a416f83c5078e1242071cadb040a2d1c135822513ee225c45081931166063444285db0e32038c59388b70ede0a4436d420584d22b6c5a381d184b6124c28f813910fa225c450812b036e09ac2be85cf031a064c44283fb040607ec0b883d9117104e6362887d114204e445441c1957a177a009c4f50026070425d40498a6a14b422f84590942127c04d809d003609f4037800d00a20154024834906820e441a7829c821f279c08781cf803e025a0b8c5310a5a05c20c0c72d02b22d1c04d8097001a002418f804882ef02bc53c89cb162105ce22788d882e312ec547416d8aa205b2069c0af01a629e20b6c73511a105ae000816d02d622720b6c001112505ae0b28878828f01f45a440ef8dee05b202dc159168e016c0774027820a08941138265004e030c0f984730c7202d4057814710a6210c42681cf10c2)))) (q (q (ReplayFast.packedGroup 6 0x86c51b834b14d217c41568a8b02f20e42024c31908c6157c0368a25095e0b4c13d80438086061a01ec4d3170500be01c8ade805706cc11a825e804b106c48d8a3706a5008e0d68a60803f08f450c401d8bba142200cc38f13e5004e11d81b3073100461238882801f2a9c3b9400b88f206cc2c3400989c61a3c342836508062df41f44007800e089c00e8b1d08c206240348539001e002407c8093003212ac4e9800b1696167c23f82588017001c113801d163a11840c48009003214e41f580850a3216744e98093080203e425e806d001e0424221842302921e8405a84dd005612cc005825915d60122005c08912f1002656d8007801e004c1128027000e0024583800b10fa228c3d08a3f117a077440b400b804e2382004c013020a001c112801d001e002c29887a1109600240b681cd0079002e0098225016a002a006c1210e42025a005c013020a001c112801d001e00340e9800b03890036077853500d5002e0e185170022002c53b806e8013004c11280b4800f004c112801d13ee00340038a3b167e2ba40124007802608944fb8b27001a003c01388b5003a09a401180070012007c04f8b79012e0c3c0128455094a11c40a9850906da2c5c040812901d21cbc1fe4025804e014445c8799092a22ca011c013044a27dc593800d001e009c08b8b4d07c212a42578023005e022c0138a71004901460138910804b009c4504023812e27bc577400d80260894007802513ce2bd40c183e1095212bc574809100de00342dd8aee8027003c0098ae900a2008c012805514a2044c1358093011e014a02acb4d163e14e2029c025095a01bc0a9800d0b75004e011826b01f22c0400782670026014c55d81e30a7207bc2098a8f145a0962029c01304ce008c13580f9160200740078051168600942098519144601bc02a80530a7207c424f8a8f096e26d412c40538b3e115407a825880a318e400e805112c9004e0118639160200743c88af50026127c03c896480a30164499404b9472012c48e8905033e25aa025c04b121a063c47f404b831a065449c402b925620240d089088047007431c893316ce259200ec07b0046015c00e807b0056008c04983ff0955007601580270802008c31c807b0a7212f407f801d00fe04f44dc8043063e0c3c348869900761a1a015c8b50cde0076025802b044a008c007815d004e01fc46e8b4700a2007402984a9029a025a028c22503ce0412025c02311ba00ac29884a900462d44015802707ba09a411280b500a2003c26e84d104b100ae011807b0a720254025806309522c041358639012604f4015806508421372031c02311b9012e01184ab0b720ffc04c809b0096018a04ac3a900f612e434f8539097a008c03f88dd09560bbc18f83ad0b86102c043c66b0c0e19a2041c62b0c5e0cc4316407f8632117c4ed84ab07fe15b203dc02308aa056a032c3cf099e2c3c58f4063827a18e202bc8dd095101460138023001e2d1c03f81270e5a025a027c64f083e1912011c00f004501365c386688047089c13580f904ce118429c825909a2008c0bd83eb009a0584534800d001226d42dd84830b3e012c08a80430946054a026c22708c214e41f5847f060e12ac25489b502120c7c54e4023844e1184592818b012611fc2554019812616741f884aa801f00640f9800f0186008c31c8461164a061403280930781008e00c800f03e6030c0b18023027a1cb43f940498dd21bac01d86e68047003c027804d016a07cc061816300460064222845f13e2231402f80850126012428b84cb0a7629fc300837b05d21ba41d886ea8093117c0b189f1118a0b2407c804908aa11640318a8f081e07a4284833f0a5214bc533404d87b612e40268a8e809f008c00781f301862aa40288a5107b6099c119807b009e288c18c8ae908be015a028c00f01fe006407c81f3018602d40288641097a1802028c6110d3e2d84320404982c60dfc1c48383071e13bc21b88c500a20124068407b803207cc00780c314a20f6c03d84610c72018e22f845513e2231404285d905120f42011c083001d006600781f30186006452883db004601ec031808381fe19ba03dc30f095e12ac1f8848107a1018e0078019004612e40f980c304ce08cc1ed8a511552013c511831915d2015e21c84aa809f018c339402383e6003c061801904ce08cc1ed8a5101f203fc554844508c2117c22a863907a2013401184bd03ca015c027866f00c61c3c58a870880c719dc3368ac70cd501761cd85bc80af13ec20089b9094a104c1fb8b430416026405c80710d3e015c38983af0b8215c4072861e80af015c35083af0b8215c4072862280af138c28085e70bde151435d402380320f6c0f9800f0186294422a80ff04ce0f4402684fb08c20174011841107ea0db402b405d89f607bc0f8810b023e02cc060820a804707cc00780c3003229441ed846108be03fc07c8267009e11541e8804d09f62b6431c8aa903f6008c25683f900ae0db4086846d053d008e049809502a6008a02bc1fd070214ec1bb837903fd008e4f880230226007c098873701320bbc2508057131a18dc23e86c880af1b2c36686a905ba1b3a027c30f0bd5013626980b68047258c3eb8167126100660f9800f0186008c230853907d600642ce806500d2045421083eb022a052418389a90bca10c41054019801e) (q (ReplayFast.packedGroup 6 0x1403a86548163197432d85e90cb101d6260835f00e9028626d822d132d01d6272821504c6140a033c0a1000a086430880af039202d407d8812809f175403a804f0ae5014e033805281530f7c00240a5846e0012050cb6f0009027e5178004812f172c002409589fa0012046c527000902261788506810713f4358404f8b5a013a040c0050caa08dc30840538632277a027c2a5009d00961278024801f0314151824f13e60e3c28e80f700fa122c1fd800e809f0bc416b401f83f209bc4c94005800a19ca00ec6af01021af2002c01f003a001412d804f056e040404184f1145619bc4d885c30ace168c205808d00a60252041c6110cee08fc12d82b70202094c04188a501422a1c04b404f814a022402784f1013e0da428584bd142619d204fc0a5011219bc27b8674809f007c00e80a50112001412d8253009e0ea429e828b0642027c0548aed136609d2054c23f0152198c34686970c6609bc1098984815308fc2d28a991332266c15d865a813f0da40f483bb159e13ac04f404f8cea13dc027865e814b007430840a18c9611a432f409f88420c840d1401d803e0c1400e408f86ba2bfa024c53d0515007600f8005009219dc337808f010613c44d885c30816168c2b38aa3003a02361ad866b009a19a419582fd015e19044ca863914020184160401d872e29dc28b801c810726c42e185670b82289c041808d011f12f4269808f0819020e32a866b010628843208373132a280431c408d94ee144451086548093012433a866f01021902024c0050cee19bc00280490cea26c42e185b313fa131c25f8a1d0a261704513835b039208f41038a310b1e151c273842f078616140d8821e809319dc33a82010c1629044d8866e803f19c4024801f000a027c4dd830d091a028404681b308f225c2046c0b5011a06cc42440a184b60fb412b86b316c9027e00f83ef0091007e3388005003e19da04ec09d0415007e33789b10b9a164400f409d86ae0ff4477408d815e194a027ca99011a013a024c0890cea01243384089800a19da043cb1306590216274839d135e02f419e4083815e083c083404f8c36188c31082390c1d012623c823d0a260eca023c22908cd00160028672807f00e44f9401981f6006200ac209007e0552007c4f9049e1212002c005001e011c0098773046614f400a836916422b8c25e8401010a013c324803b0c8d011e009803915be11d429e801505160c1430686150c32022430b401386d22a52007c005001e004c05a87730466096c06e810100722b7c243847509da28ac58d8047015e02144098815097a085c1168acf1706020c31840478c961924322807505ee0b62009c00f0ee6004c12786108027003c00280470ee608cc268825b045a004c02486410102083c33140498c96083c32f4013816a21440578a310c95003e002800f0026037401e84d3097a13b45158b1b04b60404337825b075e22bc2e1822f08160124043401384b603740808012812f025c32f400f801e184201ec509081e105c5048a491591003e002803d049e003a01ec005007a027204cc6030cd500f600284d30c6a2b844ca88dd08ea207c01e851f14fe14245678417113e127c31c829913c205b404f80990cba1964198865a813f18cc109865e813b011c25e84d5099a28dc33a8adf0a2213b45158b1b0cde026e2fc83ae808f14245678417008e08cc3378a310caa02661098626812f084c318408d86b6186a044c0af161502160658559066a2a02040c0af166900d61b48ae28027094435988b0800b004c00280fb114e0da404584ed059a0134459402b879e122a002c013000a19bc338835b075e17342c8802b0ca90016042866b0cde19c412789ff0cea020405680ab06b627241d785c70bc2170c2d985670b8216a4320803500e201f433682fb08f6247c16d836f05520a9c1418285000a148a01ac1b309da093c062820d074a157407b847507f603241c480cf01ae123c02f808d0c4e049401a835706d619a41818088811b031407b89e30ba209cc085866906061c8c24d8639088a061a044c407093902061ad83af0b8616cc2058567049e031406a832b14f6036c064826d01021492042c66f0ce20d6c1d785c3049e27fc1808089010a19d2044c35b075e170c20585670656022433a408180be111456980f7011a0b3a009c08100260da4045866a8027184433880130cdd022e18b85f48103020430880cb0116283c4dd831d061a023404b8099036619342208688813302d44248803015e01d4324409789a62c82045c0cb13fe096c08082510cde0d6c1d785c30b8e159c2f08a010116025605a8817011f02bc320408b95c211d428a84d307b614242008a0d0116115c31e408b83660c0424e40818102184433a8671047606cc12f8a7512da12f4590866e811329ec06d82bd0bc502162d985a3088e25b419382be81031844009867080ff117420d84ae80f70be41e94079836615d2037c5f30bed01ae17880e680d313b447d843480cb16cc2b38a0106e62ca201fc1bd007d018e079800080b30fcc10d405791ba10fc56f405189f20e9428a8b8313aa014402b854e80330064569405180a20b8202bc463063201b42af82d100aa12bc1c282af01d60a5c4e840558632118c2af827b095d014e1cb83db09a60072028c29304522e0c26784d70a2a0e9422f839704ba) (ReplayFast.packedGroup 6 0x1a0430986570cf619fc50f804e809300141b48075150a0dec19080490d02184c32b867b0cf2144c06589af06ba13fc2b7808508ea017413f82e50cf901be002807500de0ce445380710cfd01be1828076807701dc27883690a1612f4002808100761a0433f861300de27f201dc07509e20da428581e1097a1434200800507422a1458483d506f20dec309867b0cf2252c0658607007616bc33e85710902037c04e408180ee13c41b4850b03c20e84062820b0672229c07d81f706f20ee203fc3e515b209dc395407b95da17b4284407780ee19ca03cc2f104de2c2c43184750bda0f9425340778752002403b8225003101de33b801901fe19d42608b19142901d61c980ff003101b626d8651166e01b4057885680e31a0c340867b0cf20a0433e406d8ca20844331406782821adc35a404f888e2872019c37d0a7d00c61f8848d0912190c21d8ac1085100961d2814f08d600cc4f44023872a226a010c0310efa05943a8401f8d7e1b0200ac6fd09821bfa004c66f0cee008c00c801500420e5400481050b2e191c44d801f0c8900261ca80cb009e165c2e480af004e22d444d802909c20bbc012800902ee112c34d87790d15002634a84c50011009634981770d45008600a80cb004a01b4328851300ce0082036c02502c6019c2d380b508de0104057886a80432dfc3234015804201b43068105002901b6010806d016a1724057802709c20c34249848d10d901b61ca806d15561872036ca910ce100860b1802100ce169c23780ff1172010603b86a5089a1a4a010c0b502c6136c038806d00ea0084328864f0c1a191c32686d30a26138c260835f142a01845bd850f05ea08cc3228401080a1924066828700821892010c16308de02bc039802110d201de224844b0d2d01d626d80b515aa01d4328864f0c8e19141768a970b3501b6038806d062201dc328864f0c9a191428984e309820d7c201850e80ef136c05a8075815e21bc039c4c9014d008635280210d4501c607e860d0c4225fc30f406d94a60c541ac80fd0c1a2bfc310406786d2022a02ac51313f600442fb405382c608aa028c1630461013e2e48047804e283a011c66f004618e400c82270b921902011c0230cee013c012867506d2011c02880ff149a2cc427886470c8a0b3456640478196011a028c0cb140618fa012c0250ca2193c2608247142900960128674809f014402780cb073e00143408513015e2bfc264835d13fa19e42fb85ff13820dd42b585b70cf6036415c832e808f13242ac8a7313f9008e011866f0c72184400c82270029008e01180470cdd014600286e4809f001438040478c82006430880fd14660dfc33b867501fa270c012c67309860f8c4fe402380461be438b87150dda090c0124043800a1bea012cadd0c0a13245a240238032184433b80250cee19cc5788641063a008a012c6550c8213f437a867504862852011c675011e19a200cc0050ccd005607e88ae801f033c07b4005800a0052005c51313f50016002800f001608f401280230cdd003e00c8677153e00940d6800f04b608bc4b240258c72003e002800f09c600940218097076e1702012c0050016096c012810101c21842012c0430ce2025c2e685910b82289c002800f09c608f44c7809f157e152413086750c8211d43368627045211840848b2b0562051a00ac00b04b6040400283710c21003e0128611002a124c33b800f0031005600a8025800a002c12d80dd1681005600c80470cee010c3088671049e13e4062804f0c4e042400a8209037e0092027c1b1015100564f180c5002a055450d8076808f19dc01c89f30c21010e005866e8033002c002866f0b9617342c888f90ca9002e0278043001600140278493012a010c00c83950196011c31c81b5014a226c33b8515081219545318b6904660f3423a8b8b150616342f08b55127a05bc24c4047800a013c00c839500a208a433b85150aaa226c02384bd0cd20bfc335405180ce1902027c005008600641ca80cb009e08fc02886390ce22a341908a850cd20d0c0298b870cd62804030856500aa29bc2a2809908ea01c4175405384b6010c00c8395009e08fc02886390ce2117c02985410196037412a8159133e24e40d688ac80a300140218019009e0d7c33884e304b60e541908461095612bc23a840116ba179c2828501097a1d1429b81430a2e01fc21c404f809e19c402180a50032096c1ca80dd150a0d1402883db0cee0e5428a89b5090611fc0264051884e1992027c0430032032c03383951136037412d86530c9a19141858427150a19241a38051009e191a021c0430c2201b400c8395037619a2036c339000a01b403d866c80db19c4548801880ab268457387e28087184400c86770a2a27cc00280fb008622a2026c59f151e14da021c2150ca900861af84c1010d006633a80050ba619d400c8677004208ec002835f019613042b480ab015a19c403c81b3067602ec12f84f30b12162c039840b0b6616fc2ab8329011a25b4258859507ae09c2010c30b0642096c04a800509820284010822f12ca06b431c4021800a032c260823b0aee08743138109008604340108099009a2682021c46300aa01b402140198cee01d400c861080eb02040028075016206cc33840b181f60ce42608337062a2cc452b834506fa153423a80b109ca0854026834c80eb))) (q (ReplayFast.packedGroup 6 0x5400d8002801726c42e085710196002c1da86c28007000c00e8aa9033608cc00b8610803b0074065801f0017002c378401f876a190200ec0030039006e0078015003300e43b98a5b0466004400bc0cb146a195200ac0110002003c29080138196195457d8a348023000c308400f8cee000c4d885c10ce20044308400b815e029c2064003803203e4005824d0026003c0018773019a22640e180b509b602bc039885710c2213c0fa86548027000c01f800b800a199c007800b0cee001c009400b800a199c33886770b02002c00a807d0b0203e432a85fb0c1629041d5866906120dac5528a43050e2d8c01885fd071a011455b40158b02123423c866d0caa0bec17984e9134a19ac16a83130cd1004e33a85130b61003e320800380060062006c0010a41002e33084790ce619541b1824314520bec18083030cda19ac52a8668800703e41358001800a00041128666800319d4009800d0002069c3084001801a001400185130002005437e40018446144c4a686df1362000400f40038006199c07c817f06b615e411982230a26026c0788017097a1b5c50e8163159e1424232800b04ca012c5a3800f02b100060b180f90016000401080ed11ba150c00d87f48043058c03140178bee0ccc2ff400b82c60082001c009002e1c5400b800300121c5c00b8023002e002438882230016005c00486dd00aa1aea011c0090085002e00480170086005c0048711002e002411186dd001617dc51380f90bf615e437c4017802e19d2010c05b0001005e338800d0032088c00b401f938e287200bc513005618e200ac0151415003633b8003800a007c33380170006003401e824b03c2008a006c667002e000c0ea800909da28ac58d822300ae007c00986390c2219543138669154e2a540a28119035609941a182f705fa22041b0866d0cd626dc162800c8007007c3338223002e0084125863914b614741c58629004a0fc400183cd0046122c0f081df14fa028c1a185db05ce00a41344021804e0084009402b88920b1c4d840278cce005c07c80268053024c0774027849a154c2768b330a3a0e3c525850d07e20acc245401f803e13e433380170496153c28d851d0e86009612584f90a1214340f08b56803f004c00f80218c222cec32a401f803e005c01084bd09da2ccc33a8511142d008600f801706b613b42128acf0a12105420e80210cd219c430881370ca900862768a491665007e11782230ccd005e11186390cea005c00f81d50c21007e00980cb003e19cc2e582690b82092c2b88a5f0ca9007e06582650ce6172c02c85c10b8615c42b3806514be035c335865500be0c6422d84f90066153a00bc017118219c200bc0f90c220994004866f0ce219cc22481af002e25ac28882410a9e13e432a4017858e172a009c66f0013002400c801706d2004c0138a0480270064004801709da0da4009801f00721dcc56f82650055007e00b8369001201d40098069002e00641b4800914fa07ac25e860900ea00d4200822309da004c07f85a115ee2acc565837906fa0bbc1258adf085223740128037012203bc1aa829504de18ea00bc0190026002403a80ff002e0e5428a8225044e00ec2d58029054202d408288dd0a6e02bc010830707d62c8c24540178ce6002400c80170072296c26d80b500da006407f8b2e802f005c00c822300ea004c23786390ce203fc5ac401780ea1c2400980750d26006411185a1002601d438584c108de1a1431d84030892269c26c89aa8027004c00f8009002e00641858075016a0c842d086950c9e1a6c34580af00f1007e00c801700120da42768773008200ba009c009002e0064009803b00ea007c27e803914b62b4418580b509b60c8407f85a100920cdc1a2854d08ea00b4065806d0982011c05780d310ce0aec43240478c9217a4322402d810618642f48614803f002400b8019002600ec568807506be185c323802d0d2d005e0098019044618e2009c017000e004c028401780a6004e0098673003e089402e8009002e011c065806106162aac19080ff06fa0ef452d83450a9e15341198475009a19a4044866c809b1a3434e8b7700d5011e56880610616186431080890c29005e00b8ad4803f058c004822f1522007a009c013001100ae559830d0c122c8428684df141a00aa020c2651566128c286403b844e18e2011c1230c51005e2c9837d00120c6c1b382650a9e01641a88419002d007e28a8395150a0d144da85b5090611fc1ed804c80130ea40048041051a007c03b804f00ea008c023822300f62b5c237803b04de1a9c37089a28083007c01185a10e0d00ee01d80238752002402e8041008e01dc00f8075044601ec0278023159a032c55982ef06aa018418687050a2611341618702804701dc027801f00ea010403d822300ba011c01186b904de2b5c23786210d5a268a02ec0750cd5011e00f804700ed013e07f801e8083168400f403b80ea1c32011c02307520022011c077060a007c2d0836914b201d4111807b08de19ac33a866904de268c02084470c79007e00287010752002403b803b1376283c0498023009e001403a83ed0452094c03386d900fe017403087db003e032c50085650ae226bc32b405d800a19ea011c0230075013e03b83ef0077001434183a900760022024c5ed07ca12ba01dc03b000a01dc03a806f0092) (q (ReplayFast.packedGroup 1 0xe13580ff000319bc0018011001e000401c8a5b001a001c005400d801e0064000c00f002200040068012801f000c00880070cee069c33a4003801e) (ReplayFast.packedGroup 0 0xa199c00180090001)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14542 : (runProg 6 (evenMask 217) (s14542,get4 s14542 0) p14542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h30 h64 h72 h76 h78 h87 h88 h92 h93 h106 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4077 u12 12) u29 29) u76 76) u93 93)
  have u81 := (R (R (R (R Z4078 u12 12) u29 29) u76 76) u93 93)
  have u33 := (R (R (R (R Z4079 u12 12) u29 29) u76 76) u93 93)
  have u97 := (R (R (R (R Z4080 u12 12) u29 29) u76 76) u93 93)
  have u14 := (R (R (R (R (R Z4910 u12 12) u29 29) u76 76) u78 78) u93 93)
  have u42 := (R (R (R (R (R Z5006 u12 12) u29 29) u76 76) u93 93) u106 106)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have good : Claims4 f s14542 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7108 u88 88) u92 92),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1403,Z2628,Z3880⟩,⟨⟨(R Z352 u87 87),(R (R Z7308 u16 16) u88 88),(R Z352 u87 87),(R Z352 u87 87)⟩,(R u43 Z1789 43),Z2816,(R (R Z5019 u12 12) u76 76)⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z7502 u88 88) u92 92),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,Z2063,(R Z3073 u64 64),(R (R Z5716 u29 29) u93 93)⟩,⟨⟨Z1139,(R (R Z7739 u30 30) u92 92),Z1139,Z1139⟩,(R u109 Z2320 109),Z3553,Z6887⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7193 u30 30),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1438 u12 12),Z2672,(R (R Z4935 u12 12) u76 76)⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1888,Z2869,(R (R Z5050 u12 12) u76 76)⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R Z7579 u30 30),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,(R u72 Z2095 72),(R (R Z3179 u46 46) u64 64),Z6120⟩,⟨⟨(R u23 Z1160 23),(R (R Z7822 u64 64) u128 128),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u109 (R u107 Z2409 107) 109),Z3671,(R Z6937 u30 30)⟩⟩,⟨⟨⟨Z177,(R (R Z7229 u30 30) u88 88),Z177,Z177⟩,(R u23 Z1589 23),(R u113 Z2726 113),(R (R (R (R Z4980 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨(R u107 Z554 107),Z7412,(R u107 Z554 107),(R u107 Z554 107)⟩,(R Z1965 u46 46),(R u42 Z2958 42),Z5269⟩,⟨⟨Z1007,(R (R Z7629 u64 64) u128 128),Z1007,Z1007⟩,(R u107 Z2227 107),Z3211,(R (R Z6348 u64 64) u128 128)⟩,⟨Z1296,(R u49 Z2496 49),Z3758,(R Z6974 u88 88)⟩⟩,⟨⟨⟨(R u14 Z267 14),Z7270,(R u14 Z267 14),(R u14 Z267 14)⟩,(R (R Z1650 u16 16) u64 64),Z2775,(R (R Z4999 u12 12) u76 76)⟩,⟨⟨(R Z747 u16 16),Z7442,(R Z747 u16 16),(R Z747 u16 16)⟩,Z2038,(R Z2998 u106 106),Z5505⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R Z7656 u30 30) u88 88),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,(R u43 Z2247 43),Z3373,Z6734⟩,⟨Z1340,(R u113 Z2552 113),Z3829,(R (R Z7015 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1409 u92 92),Z2651,Z3884⟩,⟨⟨(R u72 Z384 72),(R Z7321 u16 16),(R u72 Z384 72),(R u72 Z384 72)⟩,(R u107 Z1827 107),(R Z2835 u87 87),(R (R Z5025 u12 12) u76 76)⟩,⟨⟨Z920,(R (R (R Z7530 u64 64) u92 92) u128 128),Z920,Z920⟩,(R u72 Z2082 72),(R (R Z3100 u92 92) u128 128),(R (R Z5729 u29 29) u93 93)⟩,⟨⟨(R Z1145 u88 88),(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2324 109),Z3615,(R Z6908 u30 30)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7205 u92 92),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1563,Z2677,(R (R Z4942 u12 12) u76 76)⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u45 Z1905 45),(R (R Z2888 u88 88) u128 128),Z5205⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R Z7595 u92 92),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,(R (R u42 (R Z2176 u41 41) 42) u46 46),Z3189,(R Z6236 u16 16)⟩,⟨⟨(R u23 Z1167 23),(R (R Z7847 u64 64) u128 128),(R u23 Z1167 23),(R u23 Z1167 23)⟩,Z2435,Z3680,(R (R Z6945 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R (R Z7237 u64 64) u88 88) u128 128),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1604,Z2749,(R (R Z4984 u12 12) u76 76)⟩,⟨⟨Z618,Z7419,Z618,Z618⟩,Z1988,(R u42 Z2965 42),(R (R Z5366 u29 29) u93 93)⟩,⟨⟨Z1019,(R Z7635 u88 88),Z1019,Z1019⟩,(R u107 Z2232 107),(R Z3236 u64 64),Z6440⟩,⟨Z1307,(R u113 Z2508 113),Z3762,(R (R (R Z6981 u64 64) u88 88) u128 128)⟩⟩,⟨⟨⟨(R u72 Z285 72),Z7288,(R u72 Z285 72),(R u72 Z285 72)⟩,(R (R (R Z1676 u88 88) u92 92) u128 128),Z2781,(R (R (R (R Z5003 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z755,(R (R (R Z7452 u64 64) u92 92) u128 128),Z755,Z755⟩,Z2046,(R u43 Z3018 43),(R (R Z5600 u29 29) u93 93)⟩,⟨⟨Z1099,(R Z7665 u88 88),Z1099,Z1099⟩,(R u107 Z2274 107),Z3454,Z6750⟩,⟨Z1350,(R u113 Z2556 113),Z3859,Z7050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7175 u16 16),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1417,Z2660,(R (R (R (R Z4926 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨(R u72 Z392 72),(R Z7327 u16 16),(R u72 Z392 72),(R u72 Z392 72)⟩,Z1853,(R Z2839 u87 87),(R (R Z5031 u12 12) u76 76)⟩,⟨⟨(R Z931 u81 81),(R Z7567 u88 88),(R Z931 u81 81),(R Z931 u81 81)⟩,Z2086,Z3105,(R (R Z5743 u29 29) u93 93)⟩,⟨⟨(R u23 Z1151 23),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u109 Z2328 109),Z3619,(R Z6919 u16 16)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7215 u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1570 u78 78) u93 93),(R u49 Z2688 49),(R (R Z4947 u12 12) u76 76)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R u109 Z1930 109),(R u49 Z2902 49),Z5245⟩,⟨⟨Z996,(R Z7603 u30 30),Z996,Z996⟩,(R u43 Z2212 43),Z3202,Z6300⟩,⟨(R u23 Z1206 23),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3708,(R Z6961 u92 92)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7248 u30 30) u92 92),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1619 u87 87) u93 93),Z2757,(R (R Z4989 u12 12) u76 76)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z7424 u88 88) u92 92),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,Z1993,Z2983,(R (R Z5432 u29 29) u93 93)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z7644 u88 88) u92 92),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u107 Z2238 107),(R Z3261 u128 128),(R Z6484 u88 88)⟩,⟨Z1315,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3773,(R Z7002 u30 30)⟩⟩,⟨⟨⟨Z300,(R Z7294 u16 16),Z300,Z300⟩,(R Z1754 u33 33),Z2785,(R (R (R (R Z5008 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z773,Z7464,Z773,Z773⟩,Z2050,(R u107 Z3035 107),(R (R Z5606 u29 29) u93 93)⟩,⟨⟨Z1107,(R (R (R Z7686 u64 64) u88 88) u128 128),Z1107,Z1107⟩,(R u45 Z2310 45),Z3463,(R Z6794 u88 88)⟩,⟨(R Z1356 u92 92),(R u113 Z2602 113),Z3864,(R (R Z7056 u16 16) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7189,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1426,Z2666,(R (R Z4930 u12 12) u76 76)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R (R Z7333 u16 16) u88 88) u92 92),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,Z1877,(R Z2862 u64 64),(R (R Z5037 u12 12) u76 76)⟩,⟨⟨(R u23 Z941 23),(R Z7574 u88 88),(R u23 Z941 23),(R u23 Z941 23)⟩,(R u72 Z2091 72),(R u109 Z3139 109),(R (R Z5750 u29 29) u93 93)⟩,⟨⟨(R u23 Z1155 23),(R (R Z7802 u64 64) u128 128),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u45 (R u43 Z2383 43) 45),Z3639,(R (R (R Z6931 u16 16) u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z7225,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1579,(R u113 Z2718 113),(R (R (R (R Z4955 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z512,(R (R (R Z7394 u16 16) u64 64) u128 128),Z512,Z512⟩,Z1950,(R u113 Z2937 113),(R (R Z5259 u29 29) u93 93)⟩,⟨⟨Z1000,(R (R Z7611 u64 64) u128 128),Z1000,Z1000⟩,(R u43 Z2223 43),(R Z3206 u128 128),Z6318⟩,⟨(R (R Z1275 u17 17) u29 29),(R Z2484 u128 128),Z3719,(R (R Z6970 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1624 u87 87) u93 93),Z2771,(R (R Z4993 u12 12) u76 76)⟩,⟨⟨(R (R (R u14 Z696 14) u30 30) u46 46),(R Z7432 u88 88),(R (R (R u14 Z696 14) u30 30) u46 46),(R (R (R u14 Z696 14) u30 30) u46 46)⟩,Z2020,(R Z2993 u106 106),(R (R Z5454 u29 29) u93 93)⟩,⟨⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R Z7650 u88 88) u92 92),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,Z2242,Z3325,(R (R (R Z6568 u64 64) u92 92) u128 128)⟩,⟨Z1322,(R u49 Z2529 49),Z3811,(R (R (R Z7008 u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u72 Z330 72),(R Z7303 u16 16),(R u72 Z330 72),(R u72 Z330 72)⟩,(R Z1780 u97 97),(R u23 Z2796 23),(R (R Z5012 u12 12) u76 76)⟩,⟨⟨(R u72 Z811 72),(R (R Z7488 u64 64) u128 128),(R u72 Z811 72),(R u72 Z811 72)⟩,Z2055,(R u107 Z3044 107),(R (R Z5658 u29 29) u93 93)⟩,⟨⟨Z1126,(R (R (R Z7704 u30 30) u64 64) u128 128),Z1126,Z1126⟩,(R u109 Z2314 109),Z3498,(R (R Z6819 u88 88) u92 92)⟩,⟨Z1371,(R u113 Z2613 113),Z3874,(R Z7083 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1404,Z2645,Z3881⟩,⟨⟨(R u72 Z380 72),(R Z7317 u16 16),(R u72 Z380 72),(R u72 Z380 72)⟩,(R u43 Z1801 43),Z2818,(R (R Z5020 u12 12) u76 76)⟩,⟨⟨Z883,(R Z7507 u88 88),Z883,Z883⟩,Z2066,(R Z3075 u64 64),(R (R Z5718 u29 29) u93 93)⟩,⟨⟨Z1140,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z1140,Z1140⟩,(R u109 Z2321 109),Z3583,Z6898⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7198,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1556,Z2673,(R (R Z4936 u12 12) u76 76)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1889,Z2872,(R (R Z5051 u12 12) u76 76)⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z7580,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,(R u109 (R u107 Z2140 107) 109),(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6124 u88 88)⟩,⟨⟨(R u23 Z1162 23),(R (R Z7829 u64 64) u128 128),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u109 (R u107 Z2419 107) 109),Z3672,Z6938⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z7230 u88 88),(R u72 Z179 72),(R u72 Z179 72)⟩,(R u23 Z1590 23),Z2731,(R (R Z4981 u12 12) u76 76)⟩,⟨⟨(R u107 Z556 107),(R Z7413 u92 92),(R u107 Z556 107),(R u107 Z556 107)⟩,(R Z1967 u46 46),Z2959,Z5310⟩,⟨⟨Z1008,(R (R Z7632 u64 64) u128 128),Z1008,Z1008⟩,(R u107 Z2228 107),(R Z3232 u64 64),Z6352⟩,⟨(R (R Z1301 u81 81) u93 93),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3759,(R Z6975 u88 88)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z7272,(R Z270 u8 8),(R Z270 u8 8)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),Z2776,(R (R Z5000 u12 12) u76 76)⟩,⟨⟨(R Z748 u16 16),(R (R Z7444 u30 30) u92 92),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2041,(R u43 Z3005 43),(R (R Z5587 u29 29) u93 93)⟩,⟨⟨Z1095,(R (R Z7658 u30 30) u88 88),Z1095,Z1095⟩,(R u43 Z2248 43),Z3380,(R Z6736 u88 88)⟩,⟨Z1341,(R u113 Z2553 113),Z3830,(R (R Z7026 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7167,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1410 u92 92),Z2653,Z3885⟩,⟨⟨(R u72 Z386 72),(R (R Z7322 u16 16) u92 92),(R u72 Z386 72),(R u72 Z386 72)⟩,(R Z1833 u97 97),(R Z2836 u87 87),(R (R Z5026 u12 12) u76 76)⟩,⟨⟨Z923,(R Z7532 u30 30),Z923,Z923⟩,Z2083,(R (R Z3101 u92 92) u128 128),(R (R Z5730 u29 29) u93 93)⟩,⟨⟨(R Z1147 u88 88),(R (R (R Z7765 u64 64) u92 92) u128 128),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2325 109),Z3616,Z6909⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7208,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1566 u78 78) u93 93),Z2678,(R (R Z4943 u12 12) u76 76)⟩,⟨⟨(R u42 (R u14 Z466 14) 42),(R (R Z7366 u16 16) u30 30),(R u42 (R u14 Z466 14) 42),(R u42 (R u14 Z466 14) 42)⟩,(R u109 Z1918 109),(R (R Z2890 u88 88) u128 128),(R (R Z5211 u29 29) u93 93)⟩,⟨⟨Z989,(R (R (R Z7596 u64 64) u92 92) u128 128),Z989,Z989⟩,(R (R u42 (R Z2177 u41 41) 42) u46 46),Z3191,(R Z6244 u16 16)⟩,⟨⟨(R u23 Z1202 23),(R (R Z7851 u64 64) u128 128),(R u23 Z1202 23),(R u23 Z1202 23)⟩,(R (R Z2456 u46 46) u64 64),Z3683,(R Z6947 u88 88)⟩⟩,⟨⟨⟨Z194,(R Z7238 u92 92),Z194,Z194⟩,Z1605,Z2750,(R (R Z4986 u12 12) u76 76)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z7421,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z1989,Z2973,Z5400⟩,⟨⟨Z1025,(R Z7639 u88 88),Z1025,Z1025⟩,(R u107 Z2233 107),Z3237,(R (R Z6446 u64 64) u128 128)⟩,⟨Z1309,(R u113 Z2511 113),Z3763,(R Z6983 u30 30)⟩⟩,⟨⟨⟨(R u72 Z286 72),(R (R Z7289 u64 64) u128 128),(R u72 Z286 72),(R u72 Z286 72)⟩,(R (R (R Z1677 u88 88) u92 92) u128 128),Z2782,(R (R (R (R Z5004 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z758,(R Z7457 u30 30),Z758,Z758⟩,Z2047,(R u107 Z3028 107),(R (R Z5601 u29 29) u93 93)⟩,⟨⟨Z1101,(R (R (R Z7666 u64 64) u88 88) u128 128),Z1101,Z1101⟩,(R u107 Z2276 107),Z3456,(R Z6754 u92 92)⟩,⟨Z1351,(R u113 Z2557 113),Z3860,(R (R Z7052 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z7178 u16 16) u92 92),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1418,Z2661,(R (R Z4927 u12 12) u76 76)⟩,⟨⟨(R u72 Z394 72),(R Z7328 u16 16),(R u72 Z394 72),(R u72 Z394 72)⟩,Z1858,Z2840,(R (R Z5032 u12 12) u76 76)⟩,⟨⟨(R Z932 u81 81),(R (R Z7568 u88 88) u92 92),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u72 Z2088 72),(R u45 Z3108 45),(R (R Z5744 u29 29) u93 93)⟩,⟨⟨(R u23 Z1152 23),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u109 Z2357 109),Z3620,(R (R Z6920 u16 16) u88 88)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7217 u92 92),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1572,(R u113 Z2708 113),(R (R Z4949 u12 12) u76 76)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,(R u109 Z1931 109),(R u113 Z2921 113),(R (R Z5247 u29 29) u93 93)⟩,⟨⟨Z997,(R (R (R Z7604 u30 30) u64 64) u128 128),Z997,Z997⟩,(R u43 Z2213 43),Z3203,(R Z6302 u88 88)⟩,⟨(R u23 Z1210 23),Z2479,Z3710,(R Z6962 u30 30)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7249 u92 92),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1621 u93 93),Z2758,(R (R Z4990 u12 12) u76 76)⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R (R Z7425 u30 30) u88 88),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,Z1995,Z2985,Z5435⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z7647 u88 88) u92 92),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u107 Z2239 107),(R Z3262 u128 128),(R (R (R Z6490 u64 64) u88 88) u128 128)⟩,⟨Z1316,(R u49 Z2523 49),Z3793,(R Z7003 u30 30)⟩⟩,⟨⟨⟨(R u23 Z314 23),(R (R Z7295 u16 16) u88 88),(R u23 Z314 23),(R u23 Z314 23)⟩,Z1770,Z2786,(R (R (R (R Z5009 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z774,(R (R Z7467 u64 64) u128 128),Z774,Z774⟩,Z2051,(R u107 Z3037 107),(R (R Z5607 u29 29) u93 93)⟩,⟨⟨Z1108,(R (R (R Z7687 u64 64) u88 88) u128 128),Z1108,Z1108⟩,(R u45 Z2311 45),Z3464,(R Z6796 u92 92)⟩,⟨Z1360,(R u113 Z2603 113),Z3866,(R Z7065 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7190 u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1428,Z2667,(R (R Z4932 u12 12) u76 76)⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R (R Z7338 u16 16) u88 88),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,Z1879,(R Z2864 u64 64),(R (R Z5039 u12 12) u76 76)⟩,⟨⟨(R Z960 u17 17),(R Z7576 u88 88),(R Z960 u17 17),(R Z960 u17 17)⟩,Z2092,(R u109 Z3143 109),(R Z6068 u30 30)⟩,⟨⟨(R u23 Z1156 23),(R (R Z7807 u64 64) u128 128),(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R u45 (R u43 Z2393 43) 45),Z3653,Z6933⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z7226 u64 64) u128 128),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,(R u23 Z1580 23),(R u113 Z2719 113),(R (R Z4958 u12 12) u76 76)⟩,⟨⟨(R u43 Z530 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1956,Z2942,(R (R Z5263 u29 29) u93 93)⟩,⟨⟨Z1002,(R (R Z7617 u64 64) u128 128),Z1002,Z1002⟩,(R u43 Z2224 43),(R Z3207 u128 128),Z6320⟩,⟨(R Z1278 u17 17),(R Z2485 u128 128),Z3733,(R Z6971 u88 88)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7263 u30 30),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1625,Z2772,(R (R Z4994 u12 12) u76 76)⟩,⟨⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R Z7433 u64 64) u88 88) u128 128),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46)⟩,Z2021,(R Z2995 u106 106),(R (R Z5455 u29 29) u93 93)⟩,⟨⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,(R u43 (R u42 Z2243 42) 43),Z3328,Z6717⟩,⟨Z1323,(R u113 Z2549 113),Z3817,Z7009⟩⟩,⟨⟨⟨(R u72 Z333 72),(R Z7305 u16 16),(R u72 Z333 72),(R u72 Z333 72)⟩,(R (R Z1781 u97 97) u106 106),(R u23 Z2797 23),(R (R Z5013 u12 12) u76 76)⟩,⟨⟨(R u72 Z812 72),(R Z7491 u92 92),(R u72 Z812 72),(R u72 Z812 72)⟩,Z2057,(R u107 Z3045 107),(R (R Z5712 u29 29) u93 93)⟩,⟨⟨Z1127,Z7708,Z1127,Z1127⟩,(R u109 Z2315 109),Z3545,(R Z6824 u88 88)⟩,⟨Z1397,(R u113 Z2614 113),Z3875,(R Z7085 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z7119 u30 30),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R Z1407 u92 92),Z2646,Z3882⟩,⟨⟨(R u72 Z381 72),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u72 Z381 72),(R u72 Z381 72)⟩,(R u43 Z1802 43),Z2819,(R (R Z5021 u12 12) u76 76)⟩,⟨⟨Z894,(R (R (R Z7511 u64 64) u88 88) u128 128),Z894,Z894⟩,Z2076,(R Z3077 u64 64),(R (R Z5723 u29 29) u93 93)⟩,⟨⟨(R Z1143 u88 88),(R Z7741 u92 92),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2322 109),Z3585,Z6902⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7200,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1558,Z2674,(R (R Z4939 u12 12) u76 76)⟩,⟨⟨(R u65 Z440 65),(R (R Z7354 u16 16) u92 92),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u45 Z1892 45),Z2878,(R (R Z5052 u12 12) u76 76)⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z7584,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,(R u109 (R u107 Z2141 107) 109),(R (R (R Z3182 u30 30) u46 46) u64 64),Z6160⟩,⟨⟨(R u23 Z1163 23),(R (R Z7841 u64 64) u128 128),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u109 (R u107 Z2420 107) 109),Z3675,Z6942⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z7234 u88 88),(R u72 Z180 72),(R u72 Z180 72)⟩,Z1591,Z2734,(R (R Z4982 u12 12) u76 76)⟩,⟨⟨(R u107 Z557 107),(R Z7414 u30 30),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1979,(R u42 Z2962 42),(R (R Z5316 u29 29) u93 93)⟩,⟨⟨Z1009,(R (R Z7633 u88 88) u92 92),Z1009,Z1009⟩,(R u107 Z2229 107),(R Z3234 u64 64),(R Z6404 u88 88)⟩,⟨(R (R Z1302 u81 81) u93 93),(R u113 Z2506 113),Z3760,(R Z6976 u88 88)⟩⟩,⟨⟨⟨(R u72 Z276 72),Z7276,(R u72 Z276 72),(R u72 Z276 72)⟩,Z1654,Z2778,(R (R Z5001 u12 12) u76 76)⟩,⟨⟨(R Z749 u16 16),(R Z7449 u92 92),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2043,(R u43 Z3009 43),(R (R Z5598 u29 29) u93 93)⟩,⟨⟨Z1096,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z1096,Z1096⟩,(R u43 Z2250 43),Z3451,(R Z6738 u92 92)⟩,⟨Z1342,(R u113 Z2554 113),Z3854,(R (R Z7033 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7173 u16 16),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1411 u92 92),Z2654,(R (R Z4924 u12 12) u76 76)⟩,⟨⟨(R u72 Z388 72),(R (R Z7323 u16 16) u30 30),(R u72 Z388 72),(R u72 Z388 72)⟩,Z1837,(R Z2837 u87 87),(R (R Z5027 u12 12) u76 76)⟩,⟨⟨Z924,(R (R Z7545 u64 64) u128 128),Z924,Z924⟩,(R u72 Z2084 72),(R (R Z3103 u92 92) u128 128),(R (R Z5731 u29 29) u93 93)⟩,⟨⟨(R u23 Z1149 23),(R (R (R Z7767 u64 64) u92 92) u128 128),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u109 Z2326 109),Z3617,Z6915⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7211,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1568 u78 78) u93 93),Z2681,(R (R Z4944 u12 12) u76 76)⟩,⟨⟨(R u42 (R u14 Z477 14) 42),(R (R Z7368 u16 16) u30 30),(R u42 (R u14 Z477 14) 42),(R u42 (R u14 Z477 14) 42)⟩,(R u109 Z1924 109),(R (R Z2891 u88 88) u128 128),Z5218⟩,⟨⟨Z994,(R Z7601 u30 30),Z994,Z994⟩,(R (R u42 (R Z2178 u41 41) 42) u46 46),Z3193,(R (R Z6248 u16 16) u88 88)⟩,⟨(R u23 Z1203 23),(R (R Z2457 u16 16) u46 46),Z3684,Z6956⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7240,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1608,Z2754,(R (R Z4987 u12 12) u76 76)⟩,⟨⟨(R u109 Z657 109),(R (R Z7422 u64 64) u128 128),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1991,Z2976,Z5409⟩,⟨⟨Z1031,(R (R (R Z7642 u64 64) u88 88) u128 128),Z1031,Z1031⟩,(R u107 Z2234 107),(R Z3258 u128 128),(R (R Z6448 u64 64) u128 128)⟩,⟨Z1310,(R u113 Z2512 113),Z3764,Z6984⟩⟩,⟨⟨⟨(R u72 Z289 72),(R (R Z7291 u64 64) u128 128),(R u72 Z289 72),(R u72 Z289 72)⟩,Z1731,Z2783,(R (R (R (R Z5005 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z767,(R Z7459 u30 30),Z767,Z767⟩,Z2048,(R u107 Z3031 107),(R (R Z5603 u29 29) u93 93)⟩,⟨⟨Z1102,(R Z7683 u88 88),Z1102,Z1102⟩,(R (R Z2294 u76 76) u106 106),Z3460,(R Z6766 u16 16)⟩,⟨Z1353,(R u113 Z2558 113),Z3861,(R Z7054 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7179 u16 16) u30 30),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1420,Z2663,(R (R Z4928 u12 12) u76 76)⟩,⟨⟨(R u72 Z397 72),(R Z7330 u16 16),(R u72 Z397 72),(R u72 Z397 72)⟩,Z1863,Z2844,(R (R Z5033 u12 12) u76 76)⟩,⟨⟨(R Z933 u81 81),(R (R Z7569 u30 30) u88 88),(R Z933 u81 81),(R Z933 u81 81)⟩,Z2089,(R u109 Z3134 109),(R (R Z5745 u29 29) u93 93)⟩,⟨⟨(R u23 Z1153 23),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u23 Z1153 23),(R u23 Z1153 23)⟩,(R u109 Z2358 109),Z3632,(R (R Z6923 u16 16) u30 30)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7219,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 Z1577 23),(R u113 Z2712 113),(R (R Z4950 u12 12) u76 76)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,(R Z1939 u97 97),(R u113 Z2928 113),Z5248⟩,⟨⟨Z998,Z7608,Z998,Z998⟩,(R u43 Z2214 43),Z3204,(R Z6304 u88 88)⟩,⟨Z1216,(R Z2482 u128 128),Z3712,Z6963⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7254 u92 92),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1622 u87 87) u93 93),Z2762,(R (R (R (R Z4991 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R Z7426 u88 88),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46)⟩,Z2017,Z2987,Z5441⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z7648 u88 88) u92 92),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u107 Z2240 107),Z3263,(R (R (R Z6492 u64 64) u88 88) u128 128)⟩,⟨Z1317,(R u49 Z2525 49),Z3794,(R Z7005 u30 30)⟩⟩,⟨⟨⟨(R u23 Z320 23),(R (R Z7297 u16 16) u92 92),(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R Z1778 u97 97) u106 106),Z2787,(R (R (R (R Z5010 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z775,Z7484,Z775,Z775⟩,Z2052,(R u107 Z3041 107),Z5630⟩,⟨⟨Z1111,(R Z7695 u92 92),Z1111,Z1111⟩,(R (R u45 (R Z2312 u41 41) 45) u46 46),Z3465,(R Z6797 u30 30)⟩,⟨Z1361,(R u113 Z2604 113),Z3868,(R (R (R Z7067 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z7191,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1431,Z2669,(R (R Z4933 u12 12) u76 76)⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R (R Z7339 u16 16) u88 88),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,Z1884,(R Z2865 u64 64),(R (R Z5040 u12 12) u76 76)⟩,⟨⟨Z970,(R (R (R Z7577 u64 64) u88 88) u128 128),Z970,Z970⟩,(R u72 Z2093 72),(R u109 Z3145 109),Z6070⟩,⟨⟨(R u23 Z1158 23),Z7813,(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u45 (R u43 Z2394 43) 45),Z3654,(R Z6934 u88 88)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z7227 u88 88),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,(R u23 Z1581 23),(R u113 Z2720 113),(R (R Z4962 u12 12) u76 76)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1962,Z2946,(R (R Z5266 u29 29) u93 93)⟩,⟨⟨Z1004,(R (R Z7626 u64 64) u128 128),Z1004,Z1004⟩,(R u43 (R Z2225 u41 41) 43),(R Z3208 u128 128),Z6336⟩,⟨Z1283,(R Z2486 u128 128),Z3735,(R (R Z6972 u88 88) u92 92)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),Z2773,(R (R Z4995 u12 12) u76 76)⟩,⟨⟨Z724,(R Z7434 u92 92),Z724,Z724⟩,Z2022,(R Z2996 u106 106),(R (R Z5459 u29 29) u93 93)⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R (R Z7653 u30 30) u88 88),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,(R u43 (R u42 Z2244 42) 43),Z3351,(R Z6719 u88 88)⟩,⟨Z1327,(R u113 Z2550 113),Z3823,Z7012⟩⟩,⟨⟨⟨(R u72 Z335 72),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u72 Z335 72),(R u72 Z335 72)⟩,(R (R Z1782 u97 97) u106 106),(R u23 Z2807 23),(R (R Z5014 u12 12) u76 76)⟩,⟨⟨Z813,(R Z7492 u30 30),Z813,Z813⟩,Z2060,Z3052,(R (R Z5714 u29 29) u93 93)⟩,⟨⟨Z1131,(R (R Z7734 u30 30) u92 92),Z1131,Z1131⟩,(R u109 Z2316 109),Z3546,(R Z6843 u92 92)⟩,⟨Z1398,(R u113 Z2616 113),Z3876,Z7091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7134 u92 92),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1408 u92 92),Z2647,Z3883⟩,⟨⟨(R u72 Z383 72),(R (R Z7320 u16 16) u88 88),(R u72 Z383 72),(R u72 Z383 72)⟩,(R u107 Z1815 107),Z2821,(R (R Z5024 u12 12) u76 76)⟩,⟨⟨(R Z904 u17 17),(R Z7526 u92 92),(R Z904 u17 17),(R Z904 u17 17)⟩,Z2080,(R Z3099 u128 128),(R (R Z5724 u29 29) u93 93)⟩,⟨⟨(R Z1144 u88 88),(R Z7744 u92 92),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2323 109),Z3614,(R Z6905 u88 88)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7201 u64 64) u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1560,Z2675,(R (R (R (R Z4941 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z446 65),(R (R Z7357 u16 16) u92 92),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u45 Z1904 45),(R Z2887 u128 128),(R (R Z5056 u12 12) u76 76)⟩,⟨⟨(R Z986 u81 81),(R Z7593 u92 92),(R Z986 u81 81),(R Z986 u81 81)⟩,(R u42 Z2175 42),(R (R (R Z3184 u30 30) u46 46) u64 64),Z6176⟩,⟨⟨(R u23 Z1164 23),(R (R Z7845 u64 64) u128 128),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u109 (R u107 Z2421 107) 109),Z3677,Z6944⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z7236 u88 88),(R u72 Z186 72),(R u72 Z186 72)⟩,(R u23 Z1592 23),Z2748,(R (R Z4983 u12 12) u76 76)⟩,⟨⟨(R u107 Z558 107),Z7415,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1985,(R u42 Z2963 42),(R (R Z5341 u29 29) u93 93)⟩,⟨⟨Z1018,(R (R Z7634 u30 30) u88 88),Z1018,Z1018⟩,(R u107 Z2230 107),(R Z3235 u64 64),(R Z6416 u30 30)⟩,⟨(R (R Z1305 u81 81) u93 93),(R u113 Z2507 113),Z3761,(R Z6978 u88 88)⟩⟩,⟨⟨⟨(R u72 Z277 72),Z7281,(R u72 Z277 72),(R u72 Z277 72)⟩,(R (R (R Z1673 u88 88) u92 92) u128 128),Z2780,(R (R (R (R Z5002 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z750,(R Z7451 u92 92),Z750,Z750⟩,Z2044,(R u43 Z3016 43),(R (R Z5599 u29 29) u93 93)⟩,⟨⟨Z1098,(R Z7663 u88 88),Z1098,Z1098⟩,(R u107 Z2273 107),Z3452,Z6749⟩,⟨Z1343,(R u113 Z2555 113),Z3858,(R Z7043 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7174 u16 16),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1414,Z2659,(R (R Z4925 u12 12) u76 76)⟩,⟨⟨(R u72 Z390 72),(R Z7325 u16 16),(R u72 Z390 72),(R u72 Z390 72)⟩,Z1850,(R Z2838 u87 87),(R (R Z5029 u12 12) u76 76)⟩,⟨⟨(R Z930 u81 81),Z7561,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u72 Z2085 72),(R (R Z3104 u92 92) u128 128),(R (R Z5735 u29 29) u93 93)⟩,⟨⟨(R u23 Z1150 23),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R u109 Z2327 109),Z3618,(R Z6917 u16 16)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7212,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1569 u78 78) u93 93),(R u49 Z2682 49),(R (R Z4945 u12 12) u76 76)⟩,⟨⟨(R u42 (R u14 Z478 14) 42),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u42 (R u14 Z478 14) 42),(R u42 (R u14 Z478 14) 42)⟩,(R u109 Z1925 109),(R (R Z2892 u88 88) u128 128),(R (R Z5236 u29 29) u93 93)⟩,⟨⟨Z995,(R Z7602 u30 30),Z995,Z995⟩,(R (R u42 (R Z2180 u41 41) 42) u46 46),Z3201,(R (R (R Z6290 u16 16) u64 64) u128 128)⟩,⟨(R u23 Z1205 23),(R (R (R Z2458 u16 16) u46 46) u64 64),Z3707,(R Z6959 u88 88)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7246,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1617,Z2756,(R (R Z4988 u12 12) u76 76)⟩,⟨⟨(R u109 Z659 109),(R Z7423 u88 88),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1992,Z2979,Z5416⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z7643 u30 30) u88 88) u92 92),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u107 Z2235 107),(R Z3260 u128 128),(R (R Z6460 u30 30) u88 88)⟩,⟨Z1311,(R u113 Z2515 113),Z3771,(R (R Z6992 u30 30) u92 92)⟩⟩,⟨⟨⟨(R Z298 u78 78),(R (R Z7292 u64 64) u128 128),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u42 Z1742 42),Z2784,(R (R (R (R Z5007 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z772,(R (R (R Z7460 u30 30) u64 64) u128 128),Z772,Z772⟩,Z2049,(R u107 Z3033 107),(R (R Z5605 u29 29) u93 93)⟩,⟨⟨Z1105,(R (R (R Z7684 u64 64) u88 88) u128 128),Z1105,Z1105⟩,(R u45 Z2309 45),Z3462,(R (R (R Z6778 u16 16) u64 64) u128 128)⟩,⟨(R Z1355 u92 92),(R u49 Z2579 49),Z3863,(R Z7055 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1424,Z2665,(R (R Z4929 u12 12) u76 76)⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,Z1866,Z2853,(R (R Z5034 u12 12) u76 76)⟩,⟨⟨(R Z934 u81 81),(R Z7570 u88 88),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u72 Z2090 72),(R u109 Z3137 109),(R (R Z5746 u29 29) u93 93)⟩,⟨⟨(R u23 Z1154 23),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u109 Z2363 109),Z3633,(R Z6928 u16 16)⟩⟩,⟨⟨⟨Z141,Z7223,Z141,Z141⟩,Z1578,(R u113 Z2714 113),(R (R Z4951 u12 12) u76 76)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,Z1943,(R u113 Z2934 113),(R (R Z5258 u29 29) u93 93)⟩,⟨⟨Z999,Z7610,Z999,Z999⟩,(R u43 Z2222 43),(R Z3205 u128 128),(R Z6316 u30 30)⟩,⟨(R Z1227 u8 8),Z2483,Z3713,Z6967⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7255 u92 92),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1623 u87 87),Z2769,(R (R Z4992 u12 12) u76 76)⟩,⟨⟨(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R Z7430 u88 88),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46)⟩,Z2018,Z2990,(R (R Z5443 u29 29) u93 93)⟩,⟨⟨Z1042,(R (R Z7649 u88 88) u92 92),Z1042,Z1042⟩,(R u107 Z2241 107),Z3317,(R (R (R Z6566 u64 64) u92 92) u128 128)⟩,⟨Z1321,(R u49 Z2528 49),Z3799,(R Z7007 u30 30)⟩⟩,⟨⟨⟨(R u72 Z328 72),(R Z7302 u16 16),(R u72 Z328 72),(R u72 Z328 72)⟩,(R (R Z1779 u97 97) u106 106),Z2795,(R (R (R (R Z5011 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z776,(R (R Z7485 u64 64) u128 128),Z776,Z776⟩,Z2054,(R u107 Z3042 107),(R (R Z5653 u29 29) u93 93)⟩,⟨⟨Z1114,(R Z7702 u30 30),Z1114,Z1114⟩,(R u109 Z2313 109),Z3488,Z6801⟩,⟨Z1362,(R u113 Z2605 113),Z3873,(R (R Z7081 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7192 u92 92),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1437 u12 12),Z2671,(R (R Z4934 u12 12) u76 76)⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R (R Z7340 u16 16) u88 88),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,Z1886,Z2867,(R (R Z5048 u12 12) u76 76)⟩,⟨⟨Z971,(R Z7578 u92 92),Z971,Z971⟩,(R u72 Z2094 72),Z3158,Z6072⟩,⟨⟨(R u23 Z1159 23),(R (R Z7814 u64 64) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u45 (R u43 Z2395 43) 45),Z3656,(R Z6936 u92 92)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z7228 u88 88) u92 92),(R u72 Z173 72),(R u72 Z173 72)⟩,Z1582,(R u113 Z2725 113),(R (R Z4979 u12 12) u76 76)⟩,⟨⟨(R u107 Z551 107),(R Z7411 u88 88),(R u107 Z551 107),(R u107 Z551 107)⟩,(R Z1964 u46 46),(R u42 Z2952 42),Z5268⟩,⟨⟨Z1006,Z7628,Z1006,Z1006⟩,(R u107 Z2226 107),(R Z3210 u128 128),(R (R Z6346 u64 64) u128 128)⟩,⟨Z1284,(R u49 Z2490 49),Z3756,(R (R Z6973 u30 30) u88 88)⟩⟩,⟨⟨⟨Z247,Z7268,Z247,Z247⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z2774,(R (R Z4997 u12 12) u76 76)⟩,⟨⟨(R Z746 u16 16),Z7440,(R Z746 u16 16),(R Z746 u16 16)⟩,Z2032,(R Z2997 u106 106),(R (R Z5461 u29 29) u93 93)⟩,⟨⟨(R (R Z1093 u81 81) u93 93),(R (R Z7654 u30 30) u88 88),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,(R u43 (R u42 Z2245 42) 43),Z3357,(R Z6722 u30 30)⟩,⟨Z1338,(R u113 Z2551 113),Z3826,Z7014⟩⟩,⟨⟨⟨Z341,(R Z7307 u16 16),Z341,Z341⟩,Z1784,Z2815,(R (R Z5017 u12 12) u76 76)⟩,⟨⟨(R u72 Z823 72),(R (R Z7500 u64 64) u128 128),(R u72 Z823 72),(R u72 Z823 72)⟩,Z2061,Z3067,(R (R Z5715 u29 29) u93 93)⟩,⟨⟨Z1138,(R (R Z7737 u30 30) u92 92),Z1138,Z1138⟩,(R u109 Z2317 109),Z3547,(R Z6849 u30 30)⟩,⟨Z1399,(R u113 Z2617 113),Z3878,(R Z7097 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14542 ok14542)
