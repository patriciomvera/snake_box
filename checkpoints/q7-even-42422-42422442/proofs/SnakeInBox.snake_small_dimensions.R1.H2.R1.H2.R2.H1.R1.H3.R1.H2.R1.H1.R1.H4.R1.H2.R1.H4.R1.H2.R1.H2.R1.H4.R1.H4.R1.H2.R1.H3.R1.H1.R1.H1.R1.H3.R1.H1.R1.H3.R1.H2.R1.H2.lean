import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s32495 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691323431) (lf 9150666003643397701648) (lf 3691323431) (lf 3691323431)) (node (lf 110514274869385) (lf 139651802185806) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642343) (lf 792721504877281294) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 900799099506311300) (lf 3260771) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315234853) (lf 116553870213148) (lf 7315234853) (lf 7315234853)) (node (lf 53331750412361) (lf 1071972718918615048) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057627309) (lf 1044939577892864062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44533509398543) (lf 112163272884252) (lf 44533509398543) (lf 44533509398543)) (node (lf 100617462112403) (lf 918821190502973470) (lf 100617462112403) (lf 100617462112403)) (node (lf 794713) (lf 1062965522348212272) (lf 794713) (lf 794713)) (node (lf 68727597867093) (lf 882798990822244394) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1261056275651919880) (lf 112161125400640) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 11658900736126092673052) (lf 900818886352961588) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1843297) (lf 8560081958509419560968) (lf 1843297) (lf 1843297)) (lf 17114816747))) (node (node (node (lf 872488965) (lf 3440961) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 11274616860) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893197963) (lf 918844280247222336) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388489) (lf 765699907515662356) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476885643) (lf 3506545) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693907596) (lf 1080976068271767580) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901283135817486237712) (lf 950350790370050062) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735143) (lf 16375873652) (lf 8523735143) (lf 8523735143))) (node (node (lf 97317584773263) (lf 11275624488) (lf 97317584773263) (lf 97317584773263)) (node (lf 7852171301) (lf 11274813480) (lf 7852171301) (lf 7852171301)) (node (lf 1007711) (lf 130856044576848) (lf 1007711) (lf 1007711)) (node (lf 136905641205941) (lf 8560172052492199690288) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1302559) (lf 756683904920027152) (lf 1302559) (lf 1302559)) (node (lf 17047216286) (lf 123157516910646) (lf 17047216286) (lf 17047216286)) (node (lf 1876131) (lf 129751499767816) (lf 1876131) (lf 1876131)) (lf 14093884496544902398014))) (node (node (node (lf 13221601413) (lf 3440973) (lf 13221601413) (lf 13221601413)) (node (lf 11342749833) (lf 1008900880973791260) (lf 11342749833) (lf 11342749833)) (node (lf 130305886871693) (lf 1080977167783411776) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742763) (lf 107762072190996) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449436175) (lf 1135030259721961500) (lf 7449436175) (lf 7449436175)) (node (lf 9002984002601856041108) (lf 1062965520469164052) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946281) (lf 97867541135396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 12215148598) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 9371954888128416448552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728715) (lf 8707493781512778776584) (lf 1728715) (lf 1728715)) (node (lf 7986896951) (lf 12751339582) (lf 7986896951) (lf 7986896951))) (node (node (lf 123705863954577) (lf 8264898028930557345808) (lf 123705863954577) (lf 123705863954577)) (node (lf 125908377215173) (lf 9371900852629469298742) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 6272631652368769122316) (lf 7315693605) (lf 7315693605)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3424599) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 927841584031383580) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 1144052852273938496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 855775199403425830) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113809185431687) (lf 918841536031588368) (lf 113809185431687) (lf 113809185431687)) (node (lf 62126769446957) (lf 7822230222052832739358) (lf 62126769446957) (lf 62126769446957)) (node (lf 2023641) (lf 1044951123033391140) (lf 2023641) (lf 2023641)) (node (lf 132507192107185) (lf 8560081975002093977638) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 954862087049461892) (lf 15033720928) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136351657132200) (lf 138550008840236) (lf 136351657132200) (lf 136351657132200)) (node (lf 6241755165) (lf 6493992579054663139336) (lf 6241755165) (lf 6241755165)) (node (lf 1693419988264583256) (lf 134156391448686) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88255274414894044227608610) (lf 139647641436176) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13893165191) (lf 131954818023496) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 8707655913298387664908) (lf 7449944167) (lf 7449944167)) (lf 3473689)))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 1335429) (lf 1335429)) (node (lf 819747502366670982) (lf 819741997224149020) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1044953874296258756) (lf 138552693194836) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66528037642281) (lf 8560027918612425900046) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900812294115631236) (lf 3309929) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 97318390292621) (lf 138546787123228) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412305) (lf 950349690724188172) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127393965) (lf 107762877595716) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44533509398537) (lf 131952334995484) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089971177462849698) (lf 1080950779504230430) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 15101272277) (lf 1062965522482430002) (lf 15101272277) (lf 15101272277)) (node (lf 68727329169461) (lf 1044928579018293290) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 153937533632520) (lf 123151745310784) (lf 153937533632520) (lf 153937533632520)) (node (lf 69823350956087) (lf 1008905279020466228) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457315920) (lf 7231979435594699227144) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 8389566573))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 10920940892388331929608) (lf 927833887449874460) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 42336231399437) (lf 1080973869248479296) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108474212521) (lf 6567779561946705330196) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 24740957921293) (lf 3309941) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228259883) (lf 954876376337989660) (lf 4228259883) (lf 4228259883)) (node (lf 1990867) (lf 116008006844430) (lf 1990867) (lf 1990867)) (node (lf 140203907735783) (lf 91270471270436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 97317584773257) (lf 810742501865848876) (lf 97317584773257) (lf 97317584773257)) (node (lf 12148170901) (lf 136350717116456) (lf 12148170901) (lf 12148170901)) (node (lf 1007691) (lf 1071984268823871592) (lf 1007691) (lf 1007691)) (node (lf 139104664330421) (lf 1071953475720052784) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960982613777367054) (lf 79169132396560) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 139650191573046) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 720654015100207116) (lf 1892515) (lf 1892515)) (lf 140204578824383))) (node (node (node (lf 7231862348606289805445) (lf 3440975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637815465) (lf 98960341893148) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629901) (lf 1008922871206674496) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726091) (lf 127553281785876) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600015) (lf 1144046255204073500) (lf 7449600015) (lf 7449600015)) (node (lf 974937) (lf 116010289201200) (lf 974937) (lf 974937)) (node (lf 62129856913457) (lf 107763145932836) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1946329107) (lf 524323) (lf 1946329107) (lf 1946329107)) (node (lf 12282388647) (lf 8264952087519248678956) (lf 12282388647) (lf 12282388647)) (node (lf 1663131) (lf 78074452492296) (lf 1663131) (lf 1663131)) (node (lf 17114800375) (lf 13153992772) (lf 17114800375) (lf 17114800375))) (node (node (lf 123156108132496) (lf 810727102059282448) (lf 123156108132496) (lf 123156108132496)) (node (lf 8412670172896167502018) (lf 13422362688) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 8707601870102859120652) (lf 15906709733) (lf 15906709733)) (lf 3293449))) (node (node (node (lf 2751602697) (lf 3440987) (lf 2751602697) (lf 2751602697)) (node (lf 3020251173) (lf 13422362652) (lf 3020251173) (lf 3020251173)) (node (lf 113813078204559) (lf 8855446073854818779212) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824868412175078228012) (lf 801734202898137130) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 711647915559436422) (lf 94568939094044) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318390276241) (lf 7822239229252087496734) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728663) (lf 14966620196) (lf 1728663) (lf 1728663)) (node (lf 1085498367919587504) (lf 107763280150566) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 188435) (lf 16643981347) (lf 188435) (lf 188435)) (node (lf 4362510381) (lf 9150539918246993887276) (lf 4362510381) (lf 4362510381)) (node (lf 16980386013) (lf 90169080578056) (lf 16980386013) (lf 16980386013)) (lf 16712130793)) (node (node (lf 95119098552453) (lf 1008885487811166224) (lf 95119098552453) (lf 95119098552453)) (node (lf 40136939708425) (lf 113263388508236) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 8707745985290935238668) (lf 6912794663) (lf 6912794663)) (lf 3440925)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 918821190502694940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044953874296258696) (lf 138553498501216) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 108807456308923179341512744) (lf 792711605111881742) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2885804043) (lf 3309933) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125901) (lf 954873077803057180) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388905489) (lf 116007872626700) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368015970476) (lf 127554087092304) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10035389090457605750796) (lf 138546787147804) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1482805) (lf 7822320294045380313118) (lf 1482805) (lf 1482805)) (node (lf 16711950553) (lf 1044951124778221630) (lf 16711950553) (lf 16711950553)) (node (lf 136905641320661) (lf 127554758180906) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2080595979) (lf 1135017070347386952) (lf 2080595979) (lf 2080595979)) (node (lf 4228309023) (lf 1144013269854847028) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764448) (lf 882780299124572168) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139548161054703836))) (node (node (node (lf 4630683653) (lf 3375433) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 1116985074618007580) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 927853678659469376) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835670185) (lf 91269397528596) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288653839) (lf 1135020364117164060) (lf 3288653839) (lf 3288653839)) (node (lf 102762974726248130400632900) (lf 14161133582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773452495) (lf 8560054952304818077732) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 792721505079378060) (lf 12080930868) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12148056213) (lf 918826688061112360) (lf 12148056213) (lf 12148056213)) (node (lf 1827037) (lf 15839420524) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618382004) (lf 9003074054247129382960) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 105014166282391) (lf 1080943082922541072) (lf 105014166282391) (lf 105014166282391)) (node (lf 1663171) (lf 1008906378532094006) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 720657313635139596) (lf 1990851) (lf 1990851)) (lf 1148555359906676926))) (node (node (node (lf 4764852231) (lf 3244369) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 954862082686615580) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 1144030862041055296) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943787) (lf 765702107344224292) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 92369580261406) (lf 7583703085) (lf 7583703085)) (node (lf 778263) (lf 129756533358700) (lf 778263) (lf 778263)) (node (lf 62129454063665) (lf 8707908128071660404772) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5704687637) (lf 13423108168) (lf 5704687637) (lf 5704687637)) (node (lf 12282290327) (lf 11543248940) (lf 12282290327) (lf 12282290327)) (node (lf 6510321749) (lf 792721504474628104) (lf 6510321749) (lf 6510321749)) (node (lf 16577880247) (lf 130855037943876) (lf 16577880247) (lf 16577880247))) (node (node (lf 352291) (lf 9664200720) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 15033172032) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 765688907835981836) (lf 16443613413) (lf 16443613413)) (lf 3440913))) (node (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315234859) (lf 15033171996) (lf 7315234859) (lf 7315234859)) (node (lf 999912930287337614) (lf 950337595827666952) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104127639757) (lf 1062942981286101034) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 927828394321764486) (lf 1335324) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318323159184) (lf 112160789856286) (lf 97318323159184) (lf 97318323159184)) (node (lf 9076798002143725928598) (lf 1071972720931880998) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 132506990739632) (lf 129753513033766) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 3691241495) (lf 16912449571) (lf 3691241495) (lf 3691241495)) (node (lf 8389140525) (lf 7822239241346715402292) (lf 8389140525) (lf 8389140525)) (node (lf 794719) (lf 7231889363602151653384) (lf 794719) (lf 794719)) (lf 2056315)) (node (node (lf 99517413499013) (lf 1143993478645547024) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 136353133035596) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 8707908114877520871436) (lf 15638257831) (lf 15638257831)) (lf 3440927)))) (node (node (node (node (lf 1597579) (lf 3309885) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 1080950779503951900) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 139654083887216) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 9530114062) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624254603) (lf 3408241) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 1144024264971190300) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 1098994316951322636) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574799) (lf 1062977066146562152) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 88520417992845) (lf 10603749406) (lf 88520417992845) (lf 88520417992845)) (node (lf 29140480991253) (lf 98967321215016) (lf 29140480991253) (lf 29140480991253)) (node (lf 761939) (lf 1098994320709419076) (lf 761939) (lf 761939)) (node (lf 139104933028069) (lf 8560145030894435418160) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946378261) (lf 1080980471888609364) (lf 1946378261) (lf 1946378261)) (node (lf 140200551833759) (lf 109963377180726) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 1044909887320621064) (lf 1892581) (lf 1892581)) (lf 1139548161054703836))) (node (node (node (lf 11074084997) (lf 3490121) (lf 11074084997) (lf 11074084997)) (node (lf 15637749927) (lf 11543085084) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947084) (lf 1135019264605519936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150634525732254580904) (lf 96766955749396) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112709673787531) (lf 3506553) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449485327) (lf 1117009263874179100) (lf 7449485327) (lf 7449485327)) (node (lf 134704470204565) (lf 950356288330924052) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144046262788374734) (lf 8560081973902582349860) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3422740499) (lf 1080971125033140276) (lf 3422740499) (lf 3422740499)) (node (lf 1098977826827436180) (lf 1080956277062369320) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810587) (lf 720652915320127496) (lf 1810587) (lf 1810587)) (node (lf 2023543) (lf 882809985938522174) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843104918) (lf 711647910256951312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 1144014369366474806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 792721504743063564) (lf 7852597349) (lf 7852597349)) (lf 3227907))) (node (node (node (lf 13355786375) (lf 3473749) (lf 13355786375) (lf 13355786375)) (node (lf 128654404575394) (lf 12214255644) (lf 128654404575394) (lf 128654404575394)) (node (lf 61028331806735) (lf 1117024657037197376) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 1044925284241702948) (lf 1941613) (lf 1941613))) (node (node (lf 5301854223) (lf 107212047613968) (lf 5301854223) (lf 5301854223)) (node (lf 4362477585) (lf 94568603549726) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038938879508502) (lf 950356289404665892) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13577312605488510795824) (lf 129753378816036) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117110136283269) (lf 13826023502) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711606453) (lf 116559775957036) (lf 16711606453) (lf 16711606453)) (node (lf 6241820749) (lf 1098966279136378888) (lf 6241820749) (lf 6241820749)) (node (lf 9372063017957968363702) (lf 15972810832) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1400995) (lf 123154966773776) (lf 1400995) (lf 1400995)) (node (lf 13893181639) (lf 17046683712) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 7010555458514021908492) (lf 16443547813) (lf 16443547813)) (lf 3293461))) (node (node (node (lf 110510650499205) (lf 3514795) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288702989) (lf 17046683676) (lf 3288702989) (lf 3288702989)) (node (lf 44535523156041) (lf 950363984107126792) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823949) (lf 1062946279820984368) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 26939175854093) (lf 109955994902556) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 136350046027806) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 950357389721616432) (lf 8120901717) (lf 8120901717)) (node (lf 16846348531) (lf 8707655929791062081578) (lf 16846348531) (lf 16846348531))) (node (node (lf 12282224791) (lf 17046986878) (lf 12282224791) (lf 12282224791)) (node (lf 8389042205) (lf 131953475846196) (lf 8389042205) (lf 8389042205)) (node (lf 1843423) (lf 93467615510536) (lf 1843423) (lf 1843423)) (lf 17114833147)) (node (node (lf 8412490009117514285188) (lf 8855355968876922372112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135164195684672269221896) (lf 123159127523406) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 130851279847436) (lf 16577781927) (lf 16577781927)) (lf 3227941))))) (node (node (node (node (node (lf 1106053) (lf 3522863) (lf 1106053) (lf 1106053)) (node (lf 6912663591) (lf 9372026932528314974224) (lf 6912663591) (lf 6912663591)) (node (lf 128106595147913) (lf 123159530176596) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642341) (lf 855771899660582926) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379454313395251101828) (lf 3309923) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 123151745286172) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843434569) (lf 1098994316682887176) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127590605) (lf 1062953976402378814) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 26939175837705) (lf 116559171977244) (lf 26939175837705) (lf 26939175837705)) (node (lf 133602945179827) (lf 927828389891932190) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120901705) (lf 1098994319367241776) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867061) (lf 8560172049193664806954) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 153937533648916) (lf 116559171977280) (lf 153937533648916) (lf 153937533648916)) (node (lf 1564735) (lf 918833285130879028) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 8707655911099364409352) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1144052860663513322))) (node (node (node (lf 1409359877) (lf 3473729) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 92363272028188) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634004080183119200394) (lf 927851479636181056) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388457) (lf 855771900063236116) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624500363) (lf 3178869) (lf 13624500363) (lf 13624500363)) (node (lf 1062944631225090188) (lf 1117004865827602460) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 696403) (lf 855762000096509966) (lf 696403) (lf 696403)) (node (lf 8523735119) (lf 6494001601647080685604) (lf 8523735119) (lf 8523735119))) (node (node (lf 88520417976457) (lf 13087604776) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852171285) (lf 116559507521576) (lf 7852171285) (lf 7852171285)) (node (lf 680011) (lf 134154579509328) (lf 680011) (lf 680011)) (node (lf 136905641074869) (lf 8707746005082144538672) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960965571011592206) (lf 810727101253779472) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 139650796011678) (lf 131953610063926) (lf 139650796011678) (lf 139650796011678)) (node (lf 1925351) (lf 130851011411976) (lf 1925351) (lf 1925351)) (lf 14093884496544365527102))) (node (node (node (lf 11074183301) (lf 3457357) (lf 11074183301) (lf 11074183301)) (node (lf 15637749925) (lf 1116987273641295900) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629957) (lf 1117005965339246656) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960523) (lf 1044916484390387732) (lf 7449960523) (lf 7449960523))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228177935) (lf 1144037459110920220) (lf 4228177935) (lf 4228177935)) (node (lf 9003002017000365523092) (lf 1071972719723921428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946257) (lf 104464611000356) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013723795) (lf 12214362166) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 98967589650476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056403) (lf 76974940848136) (lf 2056403) (lf 2056403)) (node (lf 8523800679) (lf 127556100358206) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805821584) (lf 8855193839290336739344) (lf 10805821584) (lf 10805821584)) (node (lf 117111478853765) (lf 9150593966940080570422) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 6493992581253686394892) (lf 7852564549) (lf 7852564549)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 3490135) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 1008906378532012060) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929432590) (lf 8265096218100487585864) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 91270203179046) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124972175) (lf 1080971122617221136) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416572945) (lf 8264952079822667284510) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777815) (lf 1062965521542905892) (lf 1777815) (lf 1777815)) (node (lf 132507192074417) (lf 96768163708966) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954862087049461892) (lf 15033172035) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16644489396) (lf 139649520484396) (lf 16644489396) (lf 16644489396)) (node (lf 8389369885) (lf 7231862342004387381256) (lf 8389369885) (lf 8389369885)) (lf 13872496543863466164312)) (node (node (lf 88255274378863047984037892) (lf 900799095143661584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 136352864600136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 96766418878476) (lf 7047274567) (lf 7047274567)) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 1597573) (lf 1597573)) (node (lf 1035927981128999074) (lf 10603446300) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 972888033719779464) (lf 139652204838996) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129453998121) (lf 7010510423617259749390) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (node (lf 130304007577771) (lf 139646432968732) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843434513) (lf 950350790235832332) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368016167116) (lf 1044942876427747396) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10035244958226898321416) (lf 131954482479132) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8929043885775664726162) (lf 1116979577060065310) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564368585) (lf 1071972721737187378) (lf 14564368585) (lf 14564368585)) (node (lf 112434676557187077582389300) (lf 1062942977796210730) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1269787) (lf 123158389325888) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 1080962874132135988) (lf 4362592287) (lf 4362592287)) (node (lf 123709890961569) (lf 855758701360300040) (lf 123709890961569) (lf 123709890961569)) (lf 14020088513050675347548))) (node (node (node (lf 2483134469) (lf 3227973) (lf 2483134469) (lf 2483134469)) (node (lf 10920940892388331913224) (lf 954855485616750620) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 59928820162629) (lf 1117002666804314176) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803273) (lf 9002749779680795328532) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 42333143965709) (lf 3342709) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288686607) (lf 1008919572671741980) (lf 3288686607) (lf 3288686607)) (node (lf 1728659) (lf 1062965520066510862) (lf 1728659) (lf 1728659)) (node (lf 132507192058063) (lf 6494019616045590200356) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 6493974569610265067656) (lf 11544059948) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16443154611) (lf 138549740404776) (lf 16443154611) (lf 16443154611)) (node (lf 614427) (lf 1099005866588143720) (lf 614427) (lf 614427)) (node (lf 134705544077493) (lf 11811815472) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88521357615247) (lf 900799095143366672) (lf 88521357615247) (lf 88521357615247)) (node (lf 581699) (lf 918834384642506806) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 6493893502061884063756) (lf 1990891) (lf 1990891)) (lf 140204310388927))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289417) (lf 900818886352863260) (lf 128104984289417) (lf 128104984289417)) (node (lf 1062970472097464516) (lf 1080980466318344256) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726059) (lf 129752305074196) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891648401546) (lf 3383707) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11142328850567661928462) (lf 1135043453861691420) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 729111) (lf 14161281104) (lf 729111) (lf 729111)) (node (lf 62129722695761) (lf 1044925280483409956) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5704425491) (lf 1335360) (lf 5704425491) (lf 5704425491)) (node (lf 12282388631) (lf 9150395803058917769260) (lf 12282388631) (lf 12282388631)) (node (lf 2056347) (lf 81372987424776) (lf 2056347) (lf 2056347)) (node (lf 16712130791) (lf 8707908145663846449220) (lf 16712130791) (lf 16712130791))) (node (node (lf 15033704592) (lf 8264952072126085890064) (lf 15033704592) (lf 15033704592)) (node (lf 7822338331541218279556) (lf 13690830912) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 90169349013516) (lf 16443580645) (lf 16443580645)) (lf 3244301))) (node (node (node (lf 4899086345) (lf 3473755) (lf 4899086345) (lf 4899086345)) (node (lf 24741897609229) (lf 13690830876) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 8265096221399022469198) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091627) (lf 855777398426681386) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7600770206283894702214) (lf 100066497314844) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132503030833321) (lf 8264961087021922041886) (lf 132503030833321) (lf 132503030833321)) (node (lf 1827015) (lf 950363986120392742) (lf 1827015) (lf 1827015)) (node (lf 1085498367919587504) (lf 1044926379995037734) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 253975) (lf 16644333688) (lf 253975) (lf 253975)) (node (lf 4362510365) (lf 9372062976718496792620) (lf 4362510365) (lf 4362510365)) (node (lf 14832804045) (lf 6494001586253917896712) (lf 14832804045) (lf 14832804045)) (lf 16712114409)) (node (node (lf 125905692598437) (lf 1080943082922835984) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874311) (lf 116561923440716) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 107761535320076) (lf 16040927463) (lf 16040927463)) (lf 3522845)))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 927828389891653660) (lf 1384489) (lf 1384489)) (node (lf 1044953874296242312) (lf 139653010145376) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136905372803303) (lf 96766553096206) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9597722763) (lf 3342701) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 1080973869248479260) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 1044951121422778380) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298226494919463764140) (lf 129753110380624) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10035389090457605750792) (lf 138551552344092) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3557187621) (lf 8855392005370522796062) (lf 3557187621) (lf 3557187621)) (node (lf 16711885001) (lf 1044951125180874820) (lf 16711885001) (lf 16711885001)) (node (lf 136905641320629) (lf 129753781469226) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10671579283) (lf 1135019269370642508) (lf 10671579283) (lf 10671579283)) (node (lf 8523341879) (lf 9298077846437966217268) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095008) (lf 8560172030501967134728) (lf 123709958095008) (lf 123709958095008)) (lf 139105000128748))) (node (node (node (lf 4630814725) (lf 3408201) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 1134999473395925020) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947140) (lf 1008918473160097856) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579048063176) (lf 6494019607249497178132) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485351) (lf 1144027563506122780) (lf 7449485351) (lf 7449485351)) (node (lf 102762089264516544363790356) (lf 116009215361044) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372026984762366017742) (lf 8707628904894762926116) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 792721505079378056) (lf 13087703092) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 16443154597) (lf 927833887450071080) (lf 16443154597) (lf 16443154597)) (node (lf 1810643) (lf 1099009165123027054) (lf 1810643) (lf 1810643)) (node (lf 9150688575524852891828) (lf 129754184122416) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 105014166282383) (lf 1116971880478375952) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 1080963973643763766) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 81373255860236) (lf 1990819) (lf 1990819)) (lf 1148553160883421374))) (node (node (node (lf 9597689991) (lf 3375445) (lf 9597689991) (lf 9597689991)) (node (lf 10994736873683535806474) (lf 1116991671687872540) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854107422429315212) (lf 1080987063388209216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846250155) (lf 792723705108496420) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080514063) (lf 3506559) (lf 2080514063) (lf 2080514063)) (node (lf 4362477609) (lf 756691603112132638) (lf 4362477609) (lf 4362477609)) (node (lf 974919) (lf 1728672) (lf 974919) (lf 974919)) (node (lf 13577312605488510992464) (lf 8781695104366632828964) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46732801187861) (lf 13423370312) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577388711) (lf 109962706092076) (lf 16577388711) (lf 16577388711)) (node (lf 6510321741) (lf 855771899257929736) (lf 6510321741) (lf 6510321741)) (node (lf 17114783975) (lf 15570108496) (lf 17114783975) (lf 17114783975))) (node (node (lf 417827) (lf 109960827043856) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 16107044928) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 8560054939110678544396) (lf 15906676933) (lf 15906676933)) (lf 3457297))) (node (node (node (lf 92918464454791) (lf 3440993) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964941) (lf 16107044892) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998050958) (lf 950340894362599432) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104127639725) (lf 1098971778305130538) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927828394254614662) (lf 548892) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 131953275011240) (lf 116558836432926) (lf 131953275011240) (lf 131953275011240)) (node (lf 1777753) (lf 1098994318696153126) (lf 1777753) (lf 1777753)) (node (lf 7852679219) (lf 7010555475006696325162) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546515) (lf 16912769148) (lf 10671546515) (lf 10671546515)) (node (lf 8389140509) (lf 12080119860) (lf 8389140509) (lf 8389140509)) (node (lf 778319) (lf 765686708812726280) (lf 778319) (lf 778319)) (lf 8523849851)) (node (node (lf 125906229502117) (lf 7527172381168909221904) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 138552156323916) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 127552744914956) (lf 16577847527) (lf 16577847527)) (lf 3473695)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 1116979577059786780) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772262603) (lf 138555109113976) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915945) (lf 127552879132686) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403045515) (lf 3441009) (lf 10403045515) (lf 10403045515)) (node (lf 792728653582860428) (lf 927853678659469340) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750363153) (lf 14161117196) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523751535) (lf 15570567272) (lf 8523751535) (lf 8523751535))) (node (node (lf 97316511015053) (lf 13087522846) (lf 97316511015053) (lf 97316511015053)) (node (lf 64324987412517) (lf 810740296198815784) (lf 64324987412517) (lf 64324987412517)) (node (lf 761931) (lf 14161576004) (lf 761931) (lf 761931)) (node (lf 139104933028053) (lf 8707718983484380266544) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1946378253) (lf 1135023667417153620) (lf 1946378253) (lf 1946378253)) (node (lf 12819284126) (lf 112162400469046) (lf 12819284126) (lf 12819284126)) (node (lf 1925349) (lf 9127460872) (lf 1925349) (lf 1925349)) (lf 139104597410012))) (node (node (node (lf 13221568645) (lf 3539273) (lf 13221568645) (lf 13221568645)) (node (lf 11879653541) (lf 900814488306286620) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114897932) (lf 1144026463994478656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579047833768) (lf 9002812830075578630164) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 112711552835723) (lf 3539321) (lf 112711552835723) (lf 112711552835723)) (node (lf 2886000655) (lf 1135023662652096540) (lf 2886000655) (lf 2886000655)) (node (lf 9003002018649834406084) (lf 950357387842568212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144046262788341966) (lf 8707655926492527198244) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 3422773267) (lf 1116991674574110772) (lf 3422773267) (lf 3422773267)) (node (lf 1499191) (lf 1134999473396121640) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 6493884492663606050824) (lf 1827019) (lf 1827019)) (node (lf 8523817079) (lf 8560172060188781084734) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140627843104910) (lf 92368640737296) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 9298059833138968330294) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 87970326118412) (lf 7047258149) (lf 7047258149)) (lf 3285391))) (node (node (node (lf 10134610055) (lf 3490133) (lf 10134610055) (lf 10134610055)) (node (lf 1053936882281627786) (lf 100059853537308) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 61028197556295) (lf 1135039055815114816) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722712141) (lf 1062939682751217700) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 87420906365067) (lf 878301992559493136) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583834161) (lf 7822194193255813709854) (lf 7583834161) (lf 7583834161)) (node (lf 1777875) (lf 950357388916310052) (lf 1777875) (lf 1777875)) (node (lf 13577312605488242360368) (lf 130852890460196) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 98966046916740) (lf 14228414548) (lf 98966046916740) (lf 98966046916740)) (node (lf 16711606441) (lf 123156845821996) (lf 16711606441) (lf 16711606441)) (node (lf 8389369941) (lf 10738532360) (lf 8389369941) (lf 8389369941)) (node (lf 2039929) (lf 129757942218856) (lf 2039929) (lf 2039929))) (node (node (lf 1466531) (lf 131951059927056) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 113263120072776) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 7231916387398939181068) (lf 15369543845) (lf 15369543845)) (lf 3375385))) (node (node (node (lf 110512261111941) (lf 3539297) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315267629) (lf 109955995140124) (lf 7315267629) (lf 7315267629)) (node (lf 53331750412365) (lf 950367282642059272) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823917) (lf 1098975076840013872) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361898509) (lf 109962102112284) (lf 44531361898509) (lf 44531361898509)) (node (lf 11289650596080848748562) (lf 138549069316126) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 729173) (lf 950367285326413872) (lf 729173) (lf 729173)) (node (lf 9224480056519836713138) (lf 96768432144426) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 17047249022) (lf 12282159239) (lf 12282159239)) (node (lf 8388976669) (lf 136351522422836) (lf 8388976669) (lf 8388976669)) (node (lf 1827023) (lf 7010555456314998652936) (lf 1827023) (lf 1827023)) (lf 16980599027)) (node (node (lf 8412526037914533249156) (lf 8265069165716397735952) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135754527523827993837576) (lf 131955220676686) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15503777959) (lf 134149814779916) (lf 15503777959) (lf 15503777959)) (lf 3309861))))) (node (node (node (node (node (lf 1138821) (lf 3162419) (lf 1138821) (lf 1138821)) (node (lf 100616656707719) (lf 756691601501437980) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595131529) (lf 131955623329876) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500738633) (lf 87970460336142) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 900812293645844612) (lf 3342691) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7315234829) (lf 131948912050204) (lf 7315234829) (lf 7315234829)) (node (lf 44535523123217) (lf 14161084424) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127590573) (lf 1071961175657136190) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44531361882121) (lf 116561319460892) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945163411) (lf 954849988058808350) (lf 133602945163411) (lf 133602945163411)) (node (lf 729161) (lf 950367285460631602) (lf 729161) (lf 729161)) (node (lf 66528306045013) (lf 8707746001783609655338) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1261056275651919880) (lf 123151745286179) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362592311) (lf 927840484519837748) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 96766150443016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2072701))) (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 900812289282998300) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 954873077803057216) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 10738630676) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693858444) (lf 1135019264605519900) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1745107) (lf 950363984509779982) (lf 1745107) (lf 1745107)) (node (lf 140203907735787) (lf 747687703466000420) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 97316510998665) (lf 1134999473396146216) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987297813) (lf 123156577386536) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007699) (lf 1728592) (lf 1007699) (lf 1007699)) (node (lf 139104664461525) (lf 107763951239216) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399830) (lf 819734300642738192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592305) (lf 136351656640566) (lf 4362592305) (lf 4362592305)) (node (lf 1990887) (lf 134149546344456) (lf 1990887) (lf 1990887)) (lf 14093884494345342271550))) (node (node (node (lf 13221666949) (lf 3359055) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 1144008871808172060) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793800333) (lf 1135020364117164096) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 1062930883168305172) (lf 16040960235) (lf 16040960235))) (node (node (lf 774698310208405636) (lf 3441021) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600039) (lf 1117024657037197340) (lf 7449600039) (lf 7449600039)) (node (lf 778329) (lf 1098994317488193556) (lf 778329) (lf 778329)) (node (lf 62129856946225) (lf 8560172045895129923620) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 7527082324569524437036) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728667) (lf 720654014831771656) (lf 1728667) (lf 1728667)) (node (lf 8523800631) (lf 130854635290686) (lf 8523800631) (lf 8523800631))) (node (node (lf 15033704606) (lf 94567664025616) (lf 15033704606) (lf 15033704606)) (node (lf 125907571875973) (lf 9298167919530025418806) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 738667310071709708) (lf 7852564517) (lf 7852564517)) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288703019) (lf 1135007169977434140) (lf 3288703019) (lf 3288703019)) (node (lf 100949364644899552838074382) (lf 8265069198701746569292) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623630630956) (lf 11141382182) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 113810124955787) (lf 1135014318145765392) (lf 113810124955787) (lf 113810124955787)) (node (lf 62126769446953) (lf 100066161770526) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728711) (lf 1071972720797663268) (lf 1728711) (lf 1728711)) (node (lf 132507057856689) (lf 7231979452087373643814) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 116560313360516) (lf 15033983072) (lf 116560313360516) (lf 116560313360516)) (node (lf 16644489384) (lf 7822320301741961707564) (lf 16644489384) (lf 16644489384)) (node (lf 15101305045) (lf 8560027915313891016712) (lf 15101305045) (lf 15101305045)) (lf 1693419988264484952)) (node (node (lf 88255274414894044026257412) (lf 918813493921579024) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 138551887888456) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 8707718963693170966540) (lf 7047274535) (lf 7047274535)) (lf 3522841)))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 86865713807388) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1044945627757707400) (lf 131956428636256) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500509225) (lf 91268994875406) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1006739467) (lf 3178861) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 918844280247222300) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 950356287794053132) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167084) (lf 1062957274937262148) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10035389073414974177288) (lf 136350381572124) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1089970077883973778) (lf 1134993975837982750) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 16711885013) (lf 1098994319501459506) (lf 16711885013) (lf 16711885013)) (node (lf 112434676543674628493180980) (lf 11409162282) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 2080612379) (lf 131952334995520) (lf 2080612379) (lf 2080612379)) (node (lf 8523358271) (lf 1116991671687970868) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095064) (lf 8560145008904202862600) (lf 123709958095064) (lf 123709958095064)) (lf 139105067245805))) (node (node (node (lf 4630618117) (lf 3260741) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824421) (lf 1008898681950502940) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388872717) (lf 1135017065582231616) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 90169885884436) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 42334217707533) (lf 3252619) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449485355) (lf 1080977167783411740) (lf 7449485355) (lf 7449485355)) (node (lf 1744981) (lf 1071972719321268238) (lf 1744981) (lf 1744981)) (node (lf 140203907735759) (lf 7231889378995314442276) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 720655664502898824) (lf 13087637548) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 99517816152213) (lf 139649252048936) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007643) (lf 1071986467847127148) (lf 1007643) (lf 1007643)) (node (lf 9298276040563618513108) (lf 8707908134668730171440) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 105014166282395) (lf 918813493921284112) (lf 105014166282395) (lf 105014166282395)) (node (lf 1614019) (lf 927841584031465526) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 639588118269378572) (lf 1925315) (lf 1925315)) (lf 1148555360443678942))) (node (node (node (lf 2617319431) (lf 3490127) (lf 2617319431) (lf 2617319431)) (node (lf 15637749897) (lf 918833285130780700) (lf 15637749897) (lf 15637749897)) (node (lf 990904631520952460) (lf 1117009263874179136) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846282987) (lf 130851816718356) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891447050372) (lf 3408255) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 1144050653250650140) (lf 1450033) (lf 1450033)) (node (lf 680007) (lf 14966587472) (lf 680007) (lf 680007)) (node (lf 62129722695729) (lf 1062939679261327396) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3557007381) (lf 548928) (lf 3557007381) (lf 3557007381)) (node (lf 12819292327) (lf 9371756731943835041836) (lf 12819292327) (lf 12819292327)) (node (lf 9224371956932425629850) (lf 738678308946083848) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712130743) (lf 127556503011396) (lf 16712130743) (lf 16712130743))) (node (node (lf 303139) (lf 100065222246416) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 13825065024) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 6494019602851450667020) (lf 15638241477) (lf 15638241477)) (lf 3293453))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403964965) (lf 13825064988) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532684431) (lf 8855446074954330406990) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873101) (lf 882798996190953514) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 927820697673220230) (lf 107214597963804) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030833297) (lf 9297978755151535980574) (lf 132503030833297) (lf 132503030833297)) (node (lf 2023623) (lf 1044951123167608870) (lf 2023623) (lf 2023623)) (node (lf 132507124990128) (lf 11140726822) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 188423) (lf 16643981379) (lf 188423) (lf 188423)) (node (lf 8389140533) (lf 100067638165556) (lf 8389140533) (lf 8389140533)) (node (lf 16980353237) (lf 8560036922513145774088) (lf 16980353237) (lf 16980353237)) (lf 16712016089)) (node (node (lf 99517145063557) (lf 1116971880478670864) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 123158993305676) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1062926485121794060) (lf 16577798375) (lf 16577798375)) (lf 3359007)))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 954849988058529820) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 136355548954736) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 8781505941087655018510) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577765) (lf 1117002666804314140) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395921) (lf 1062965519932293132) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007367613317292) (lf 134151156957264) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10035389090457605734408) (lf 774708756708950046) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3557187605) (lf 9371900839435329765406) (lf 3557187605) (lf 3557187605)) (node (lf 1117015867454554312) (lf 1062965523690389572) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104664576213) (lf 130853293113386) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671579275) (lf 1008922875703066708) (lf 10671579275) (lf 10671579275)) (node (lf 69823216672799) (lf 8265096207105371308084) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709958062240) (lf 8707745983091911983112) (lf 123709958062240) (lf 123709958062240)) (lf 139105000128732))) (node (node (node (lf 9463472261) (lf 3424585) (lf 9463472261) (lf 9463472261)) (node (lf 11879653543) (lf 1144006672784883740) (lf 11879653543) (lf 11879653543)) (node (lf 100344237589254090412032012) (lf 1080976068271767616) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063144) (lf 93468420816916) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228259855) (lf 1008922871206674460) (lf 4228259855) (lf 4228259855)) (node (lf 102762974726248130400632852) (lf 950349691261059092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374758) (lf 93469494558756) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 792721505079361672) (lf 98966985769012) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16443154581) (lf 954855485616947240) (lf 16443154581) (lf 16443154581)) (node (lf 1810635) (lf 15973638254) (lf 1810635) (lf 1810635)) (node (lf 9298262528114529304756) (lf 130853695766576) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 105014031999119) (lf 1134986279256293392) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412161093) (lf 1116992771199598646) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 738678309214519308) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 9408965512754617893054))) (node (node (node (lf 10134560903) (lf 3391829) (lf 10134560903) (lf 10134560903)) (node (lf 129204227498123) (lf 1135006070465789980) (lf 129204227498123) (lf 129204227498123)) (node (lf 1062970472097415308) (lf 1135030259721961536) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15772246187) (lf 855774099891798052) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789811215) (lf 3539327) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288670225) (lf 7822176178857304195102) (lf 3288670225) (lf 3288670225)) (node (lf 581655) (lf 1826976) (lf 581655) (lf 581655)) (node (lf 13577312605488510992432) (lf 127554355527716) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83418980840616371454885892) (lf 13691543628) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 112161729380396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 87970057682952) (lf 8389402717) (lf 8389402717)) (node (lf 17114783927) (lf 1099008059235991632) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351843) (lf 112159850332176) (lf 1351843) (lf 1351843)) (node (lf 5302198343) (lf 16643981376) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 8707628891700623392780) (lf 15906676901) (lf 15906676901)) (lf 3490065))) (node (node (node (lf 110510650499207) (lf 3473761) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288703013) (lf 16643981340) (lf 3288703013) (lf 3288703013)) (node (lf 1071978770998018190) (lf 950349690455752712) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 130307900154029) (lf 11409817642) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1187857) (lf 1597468) (lf 1187857) (lf 1187857)) (node (lf 131953275011216) (lf 123155906297886) (lf 131953275011216) (lf 131953275011216)) (node (lf 6510288981) (lf 14161330214) (lf 6510288981) (lf 6510288981)) (node (lf 16577896691) (lf 792726998274670634) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 16912449603) (lf 12282159251) (lf 12282159251)) (node (lf 3557138461) (lf 116560312827956) (lf 3557138461) (lf 3557138461)) (node (lf 1040479) (lf 8560054936911655288840) (lf 1040479) (lf 1040479)) (lf 8523833459)) (node (node (lf 6641602578041397330052) (lf 7600977371862391160848) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874249) (lf 139651667968076) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 8781713105571002810380) (lf 16040911047) (lf 16040911047)) (lf 3490079)))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 1134993975837704220) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758980235) (lf 139654620758136) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 129751902421006) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 1062946280693907620) (lf 954875276826345500) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843385361) (lf 950340894765252622) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211023) (lf 15839002732) (lf 7584211023) (lf 7584211023))) (node (node (lf 88520417992841) (lf 89620801388574) (lf 88520417992841) (lf 88520417992841)) (node (lf 64324987412501) (lf 100066832859176) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007709) (lf 127557509644368) (lf 1007709) (lf 1007709)) (node (lf 139104933028021) (lf 104465416306736) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1946329101) (lf 1135030264486920288) (lf 1946329101) (lf 1946329101)) (node (lf 17047216310) (lf 113261912113206) (lf 17047216310) (lf 17047216310)) (node (lf 1990885) (lf 8707908112678497615880) (lf 1990885) (lf 1990885)) (lf 2089087))) (node (node (node (lf 10000375941) (lf 3375437) (lf 10000375941) (lf 10000375941)) (node (lf 97318121808009) (lf 918828887084204060) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886871749) (lf 954876376337989696) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052578913616040) (lf 97866467393556) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449436199) (lf 1144030862041055260) (lf 7449436199) (lf 7449436199)) (node (lf 8117540287063797563540) (lf 950367283447365652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144045712696983758) (lf 96768029491236) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10134659219) (lf 1144013272338382900) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579116744491030) (lf 1144006672785080360) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056415) (lf 7231754255613330292744) (lf 2056415) (lf 2056415)) (node (lf 8121147447) (lf 107764890763326) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191210140627843072142) (lf 756683906530738192) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840344261) (lf 9298077847537477845046) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 1044923083876270092) (lf 7852630117) (lf 7852630117)) (lf 3293443))) (node (node (node (lf 11208351879) (lf 3539285) (lf 11208351879) (lf 11208351879)) (node (lf 1053936882281627786) (lf 900819985864507420) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465414) (lf 1135043453861691456) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722662989) (lf 1071946882005975076) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 113809185431691) (lf 13087408144) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703057) (lf 98966650126366) (lf 7583703057) (lf 7583703057)) (node (lf 1827033) (lf 950363985986175012) (lf 1827033) (lf 1827033)) (node (lf 13577312604388730732592) (lf 93469628776486) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 116558232961156) (lf 14228676692) (lf 116558232961156) (lf 116558232961156)) (node (lf 16711590057) (lf 131952938975276) (lf 16711590057) (lf 16711590057)) (node (lf 6241820701) (lf 6125057697579801018376) (lf 6241820701) (lf 6241820701)) (node (lf 13872496543863466164312) (lf 130857453863016) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1351717) (lf 136349106503696) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 116561655005256) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 792710505600253964) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408153))) (node (node (node (lf 110512261177481) (lf 3162467) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926672416781) (lf 112155286831132) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843434573) (lf 1044951121154342920) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091597) (lf 11812470832) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 26939175854089) (lf 109964249595932) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031301390908245950482) (lf 139648580960286) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510288969) (lf 116010288545840) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 8707718980185845383210) (lf 2007157) (lf 2007157))) (node (node (lf 819742003734659206) (lf 109962102112320) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1423172670111186972) (lf 138550545711156) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 2089183) (lf 7231916385199915925512) (lf 2089183) (lf 2089183)) (lf 16980599019)) (node (node (lf 8412526040113556504708) (lf 8855364976076177129488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877768) (lf 136353267253326) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 6493920524759159963662) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326245))))) (node (node (node (node (node (lf 1204357) (lf 3227955) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 810734797835190300) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906121) (lf 136353669906516) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 10738581518) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900812294115631238) (lf 3211625) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 97318390292645) (lf 136347495432220) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 950340894631034892) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307497500845) (lf 12751994942) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44533509398541) (lf 123156241842204) (lf 44533509398541) (lf 44533509398541)) (node (lf 819754100241744018) (lf 1008893184392560670) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 991321) (lf 1044951123972915250) (lf 991321) (lf 991321)) (node (lf 66528305913909) (lf 107763548586026) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 153937533648904) (lf 123156241842240) (lf 153937533648904) (lf 153937533648904)) (node (lf 35738356211743) (lf 954862082686713908) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348696) (lf 97865662087176) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 8389615733))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128457) (lf 918826688060915740) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551710789) (lf 1008916274136809536) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899561) (lf 6493992585651732906004) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 3277173) (lf 1155085) (lf 1155085)) (node (lf 3288686631) (lf 1144026463994478620) (lf 3288686631) (lf 3288686631)) (node (lf 1728707) (lf 950367283044712462) (lf 1728707) (lf 1728707)) (node (lf 132507192090831) (lf 8560036937906308562980) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 97317584773261) (lf 1135014319756378152) (lf 97317584773261) (lf 97317584773261)) (node (lf 12148170917) (lf 131952670539816) (lf 12148170917) (lf 12148170917)) (node (lf 679963) (lf 1062977069569114216) (lf 679963) (lf 679963)) (node (lf 139104664461493) (lf 1044931877553176624) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777399822) (lf 9663905808) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028272) (lf 138550679928886) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892547) (lf 5460875833932270125068) (lf 1892547) (lf 1892547)) (lf 115457101795695841518534718))) (node (node (node (lf 13221798021) (lf 3408207) (lf 13221798021) (lf 13221798021)) (node (lf 11879653513) (lf 12080021532) (lf 11879653513) (lf 11879653513)) (node (lf 130305886822541) (lf 1144027563506122816) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846266603) (lf 9932767252) (lf 16846266603) (lf 16846266603))) (node (node (lf 918813498284261508) (lf 3506557) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449403407) (lf 1135039055815114780) (lf 7449403407) (lf 7449403407)) (node (lf 729159) (lf 14161182740) (lf 729159) (lf 729159)) (node (lf 62129856913489) (lf 8707745998485074772004) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 954870335600754742) (lf 1220629) (lf 1220629)) (node (lf 12819292339) (lf 7822230229749414133804) (lf 12819292339) (lf 12819292339)) (node (lf 2056395) (lf 639585919246123016) (lf 2056395) (lf 2056395)) (node (lf 16712130803) (lf 1062957271447371844) (lf 16712130803) (lf 16712130803))) (node (node (lf 123156108132496) (lf 98965710602256) (lf 123156108132496) (lf 123156108132496)) (node (lf 125908377247941) (lf 9371954895824997842998) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 8560027917512914272268) (lf 6778560549) (lf 6778560549)) (lf 3211529))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 524316) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405532717255) (lf 8855365009061525962828) (lf 131405532717255) (lf 131405532717255)) (node (lf 110016382146554406048989228) (lf 792727003643379754) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113810124955783) (lf 89620801110044) (lf 113810124955783) (lf 113810124955783)) (node (lf 62126769446929) (lf 819741997895434270) (lf 62126769446929) (lf 62126769446929)) (node (lf 2023635) (lf 14161313828) (lf 2023635) (lf 2023635)) (node (lf 132507124990184) (lf 104464745218086) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (node (lf 16644473000) (lf 9150485875051465343020) (lf 16644473000) (lf 16644473000)) (node (lf 15101305037) (lf 8707601867903835865096) (lf 15101305037) (lf 15101305037)) (lf 1693419988130267224)) (node (node (lf 99517413531813) (lf 927820693310537744) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 139651399532616) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 104463000387596) (lf 7449927719) (lf 7449927719)) (lf 3391773)))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 900806791724777500) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262138234951729288) (lf 136354475212896) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820840) (lf 7010528438015769264142) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885787659) (lf 3244397) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125925) (lf 927851479636181020) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418185) (lf 950367282910494732) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 13154648132) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 82209907429028706310520840) (lf 138549404860444) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1089971177395601554) (lf 1144001175226941470) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101272265) (lf 116011228069950) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028083) (lf 8707908131370195288106) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1946378251) (lf 136350381572160) (lf 1946378251) (lf 1946378251)) (node (lf 69823350956063) (lf 1135006070465888308) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764448) (lf 104462731952136) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 139104664527069))) (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (node (lf 11342766245) (lf 1080956277062172700) (lf 11342766245) (lf 11342766245)) (node (lf 59928820162573) (lf 1144024264971190336) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789159081) (lf 6494001592850987663380) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 42334217805837) (lf 3375481) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259879) (lf 1117005965339246620) (lf 4228259879) (lf 4228259879)) (node (lf 64327135043605) (lf 1098994317085540366) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485263) (lf 765702101975515172) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 792713258540826760) (lf 12080021539) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702322573477) (lf 900812289283194920) (lf 134702322573477) (lf 134702322573477)) (node (lf 104576584825608356753915930) (lf 1099008065611399276) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040563618513076) (lf 127555160834096) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88521357582479) (lf 927820693310242832) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630403) (lf 954863182198341686) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 78074720927756) (lf 1925283) (lf 1925283)) (lf 1148555360443547838))) (node (node (node (lf 4764803079) (lf 3539279) (lf 4764803079) (lf 4764803079)) (node (lf 8560081976655523119240) (lf 927840484519739420) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1062962225558880396) (lf 1135023662652096576) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943819) (lf 134150351650836) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891648401540) (lf 3441023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362477613) (lf 1144052852273938460) (lf 4362477613) (lf 4362477613)) (node (lf 778311) (lf 127557510103144) (lf 778311) (lf 778311)) (node (lf 62129722499121) (lf 11006509092) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5704491029) (lf 1597504) (lf 5704491029) (lf 5704491029)) (node (lf 12819292311) (lf 100067101294636) (lf 12819292311) (lf 12819292311)) (node (lf 1810525) (lf 765699906710355976) (lf 1810525) (lf 1810525)) (node (lf 17114783987) (lf 129755526299716) (lf 17114783987) (lf 17114783987))) (node (node (lf 319523) (lf 9297978747454954586128) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 14227767360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 7010528436916257636364) (lf 15638241445) (lf 15638241445)) (lf 3375377))) (node (node (node (lf 4899282953) (lf 3375457) (lf 4899282953) (lf 4899282953)) (node (lf 3020251149) (lf 14227767324) (lf 3020251149) (lf 3020251149)) (node (lf 1071978770998051014) (lf 9371954912317672259668) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507057873069) (lf 1044928582776586282) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 927828394321764490) (lf 286748) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 132503030800529) (lf 10603724830) (lf 132503030800529) (lf 132503030800529)) (node (lf 1630359) (lf 1062965521677123622) (lf 1630359) (lf 1630359)) (node (lf 132507124957360) (lf 127554489745446) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 450583) (lf 16644595832) (lf 450583) (lf 450583)) (node (lf 4362444829) (lf 819754092523339828) (lf 4362444829) (lf 4362444829)) (node (lf 16980353229) (lf 91268592222216) (lf 16980353229) (lf 16980353229)) (lf 1121531563521933528)) (node (node (lf 125906229469349) (lf 1134986279256588304) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 131955086458956) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 9395896332) (lf 15638257863) (lf 15638257863)) (lf 3408159)))) (node (node (node (node (lf 1335435) (lf 3178813) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 1008893184392282140) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231115) (lf 138554572243056) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 1071934784022380558) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476770955) (lf 3375473) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 1135017065582231580) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418129) (lf 1071972719187050508) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 1310800) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 10603487262) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852171315) (lf 94569274638376) (lf 7852171315) (lf 7852171315)) (node (lf 778333) (lf 1071972722945146948) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 7231979457584931782704) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86871821664394) (lf 1008922877850550356) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341855) (lf 12214337590) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 107761266884616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 139105000063196))) (node (node (node (lf 10000343173) (lf 3457353) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289447) (lf 810742494416699420) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344827885064449117683724) (lf 1117004865827602496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8855486620552901755048) (lf 8707655917696434176020) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95117487743115) (lf 3473785) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449600049) (lf 1080980466318344220) (lf 7449600049) (lf 7449600049)) (node (lf 102762974708232082422267924) (lf 950350790772703252) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1080995317913796814) (lf 792723699739787300) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3422724115) (lf 1008905283517022260) (lf 3422724115) (lf 3422724115)) (node (lf 134702322458773) (lf 1008898681950699560) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 16376291444) (lf 2056413) (lf 2056413)) (node (lf 9298276040562678857908) (lf 134152230699056) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191075032088930599054) (lf 1143993478645252112) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 1135007169977516086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 765699906978791436) (lf 7315726437) (lf 7315726437)) (lf 3195139))) (node (node (node (lf 11208302727) (lf 3424597) (lf 11208302727) (lf 11208302727)) (node (lf 94569476931722) (lf 1144013269854748700) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695823) (lf 1144037459110920256) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 90170691551268) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301739535) (lf 89619861569552) (lf 5301739535) (lf 5301739535)) (node (lf 7583703081) (lf 6641602572536254922782) (lf 7583703081) (lf 7583703081)) (node (lf 974871) (lf 950350791846445092) (lf 974871) (lf 974871)) (node (lf 111225344864161882050265136) (lf 8781713118765142343716) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 117110136283283) (lf 13691805772) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405033) (lf 113261241024556) (lf 12282405033) (lf 12282405033)) (node (lf 6510321693) (lf 1044923083607834632) (lf 6510321693) (lf 6510321693)) (node (lf 16577781943) (lf 15838576720) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368227) (lf 116557896908816) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 16912449600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 93467883945996) (lf 16443547845) (lf 16443547845)) (lf 3522833))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055082509) (lf 16912449564) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092016033906830) (lf 950357387037261832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091621) (lf 96767761317936) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9346855575561) (lf 10939269148) (lf 9346855575561) (lf 9346855575561)) (node (lf 131953274978448) (lf 131951999451166) (lf 131953274978448) (lf 131953274978448)) (node (lf 5973385289) (lf 14161362986) (lf 5973385289) (lf 5973385289)) (node (lf 16443662515) (lf 8560081977201117233194) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546503) (lf 16913031292) (lf 10671546503) (lf 10671546503)) (node (lf 8389042221) (lf 123157382692916) (lf 8389042221) (lf 8389042221)) (node (lf 778271) (lf 8707628889501600137224) (lf 778271) (lf 778271)) (lf 8523833451)) (node (node (lf 8412526040113757855906) (lf 8265060158517142978576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99135754527527676485877828) (lf 116562057658446) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 129751768203276) (lf 16040911015) (lf 16040911015)) (lf 3522847)))) (node (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 1144001175226662940) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 139654889193596) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803301) (lf 130851414065166) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 1008918473160097820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192721) (lf 950349690858405902) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735147) (lf 15973220462) (lf 8523735147) (lf 8523735147))) (node (node (lf 97316511015049) (lf 900809546275553310) (lf 97316511015049) (lf 97316511015049)) (node (lf 3557072917) (lf 819747495453573160) (lf 3557072917) (lf 3557072917)) (node (lf 761883) (lf 129756532932688) (lf 761883) (lf 761883)) (node (lf 136905641205973) (lf 882802289357127728) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478164980977407000588) (lf 1135039060579942512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139650796011678) (lf 116560447045686) (lf 139650796011678) (lf 139650796011678)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163)) (lf 14093884496544902529118))) (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289445) (lf 954857684640038940) (lf 128104984289445) (lf 128104984289445)) (node (lf 112713566560397) (lf 1008919572671742016) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 882786896194338836) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 3219847) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228210703) (lf 1117015860944044060) (lf 4228210703) (lf 4228210703)) (node (lf 9003002018649834406036) (lf 1044951121959649300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1974385) (lf 9002812838871671652388) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 12214255651) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 8855446054063609479208) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826971) (lf 8559919828922833928200) (lf 1826971) (lf 1826971)) (node (lf 8523800691) (lf 1044939574134571070) (lf 8523800691) (lf 8523800691))) (node (node (lf 8191210140077751713934) (lf 7527028265980833103888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 9298086854736732602422) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 10738565132) (lf 7315693637) (lf 7315693637)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (node (lf 128654337392778) (lf 918834384642424860) (lf 128654337392778) (lf 128654337392778)) (node (lf 100948774286038799349235726) (lf 1144050653250650176) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 11007164452) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 87420906365063) (lf 900827137522073616) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055115281) (lf 810734798640676894) (lf 26941055115281) (lf 26941055115281)) (node (lf 1777863) (lf 950367284521107492) (lf 1777863) (lf 1777863)) (node (lf 132507192107241) (lf 792724799251415078) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 116560313360530) (lf 15033172003) (lf 116560313360530) (lf 116560313360530)) (node (lf 12215287976) (lf 136350985551916) (lf 12215287976) (lf 12215287976)) (node (lf 8389369933) (lf 6272631650169745866760) (lf 8389369933) (lf 8389369933)) (node (lf 1693419988264583272) (lf 130857722298476) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88253503491431971867082756) (lf 138548129792016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503843527) (lf 123158724870216) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 8560081960708442816524) (lf 1892455) (lf 1892455)) (lf 3424537))) (node (node (node (lf 756683911430455428) (lf 3195235) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3020201997) (lf 113254932676636) (lf 3020201997) (lf 3020201997)) (node (lf 44535523155985) (lf 1062965519663857672) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091565) (lf 11946688562) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44531361898505) (lf 112161125400604) (lf 44531361898505) (lf 44531361898505)) (node (lf 11289920812058490978322) (lf 900806791725056030) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8120967257) (lf 1044951123838697520) (lf 8120967257) (lf 8120967257)) (node (lf 66528306159701) (lf 104465013653546) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 153933104447496) (lf 109964249595968) (lf 153933104447496) (lf 153933104447496)) (node (lf 1423205655460020252) (lf 139650057355316) (lf 1423205655460020252) (lf 1423205655460020252)) (node (lf 1826975) (lf 792708306576998408) (lf 1826975) (lf 1826975)) (lf 17114816755)) (node (node (lf 1368103) (lf 8855446040869469945872) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 138552290541646) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 738678309348737038) (lf 1908841) (lf 1908841)) (lf 3457321))))))
set_option maxRecDepth 524288 in
private def p32495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x418c457485f9196217c26c50df8e9e43763a985b4a1b741a41d350d98a5a416286bc5790a1e1632413c829104d435616c83a6a1a72344425c89f109543460a787012089433e3bc87aea19b01ac0c350cb8e5243262b68794a18f053c0c150998aee0e5484c50c587223daa861c4ff0aae161a832c7a120ca161a09cc33f068a04e417f50c18a0642fe3038764a17b15d41cb90528b0713f424c8582a177038c7c946378be218da85cc06b1aa942de26983fca16b01ac0c050b38cd61df43c850b18b9e07da84cc77321323daa857c4fd0936161225fc56d097d42b62ab9054a01b129480650aba0aa05ac43d81a50fef20a43fb50a98ace163a853c54b0f29429645a8810a147155c280905503064286439909f916a1f7a84ec7092089426e3a587470b6942667bf9058a12f207441288cb10f21fb443b81a50a3e161a816d02d11914256356846ea0df41bc3f650938f021dfc2da509189521dfc37d508f8ae212342c2508d81c611c2845c4a50ad612fa844c4a5097d421e1dd84baa10b129425d508390f221da80cc6450dbe4062840c141060d3e0e7c18182a0ff0a9c73a507d82ee02261ee84f0810f021c0018088a0f715a43ca50398c3e40e27fac5eb0b923fd283cc57701a606a283bc35907351c4e38987210b6941d616d83a6a0e71d242be870f0e321de43d690718d4a1aa42da50418aea4102837c8cb10dd41b60bc81b8a083161c43788cb0fda2324820506b832a036c0db504589f6128c822481590522052834c87710f22092833c4a309f605ac0a881830fb61f7446588c30fda21540d2851f0969411e8238854a0cb21bc831c8cb1191418631586f0a0bf03dc0cf505d8ade19f43cb505b8aea1d141c487a0a0b315d43a283950f41415e31586eea0ab14042c350538d361e8a81ec579207941461ec8410a09f230c46043ff87fe413642a8833918620ca42bc8b510ad412e2ae9049894613d425a8f9d1edd411e46188cca08b12d40c1904390aa230c3ee5041834a135c3d0503f90aa230c3f7503d8a22164281dc5eb0f5940e63a4857d0c2616d43c086a50f5940de252871f1f3e16d281ac70f0e3216d23fac8790fe91f9e46187e68b2315a42c850338ec240c643b8879117140be3f6902d9196207234ac57d0e921eba0f1c5790d2900ce01981e2a05715ac1dd84bca053141c0c3502788423e322fdc0971f8517e62fd85f909e1409632886b4a0471d543d748ab83ae17ec45550219172407e43c87e2a03b025c062501b8b9218d280cc5c90d1d0976325809705220972067c0a10a99032e0658005019d405e3258258a02b1b942e485f1046e18d2809c645054540460d0839a9f6b137c2708fb4a01f17ac35a500d8aca12fa805c09d04b540262a68099087e0332803c00301d140161ed8410a00700f40ad50018c8219a27ffc5ed0b693ff6144825c9fcf1b047f34ffb87ba007a1dcc3a9095e0ee27fcc08d01f202c27fbc50b09e13fd636f86369157018c10744b9808a12e23e0c7c111551a36322868c9fe716ac35a4ff180ba096c2d182108f6f1edc0004fef8baa1a320dac1b501d12296329854c910f229445f888687a30eb422383d09fdb142c25f443d888610f42a64805917a20127f5c1870f8b1f143f24fe98a8e1142454c70d02aa1efc4544fe78c7e17847f2c665111b165c44688bd10f93f767ee88048f271e4c29b879a9fc70eb41e84fe180c613c27efc5eb0c6d229e2f58634912b22544534fdd917a205a7edc05d04193f66104820b001a168c12f48938f82224a7ebc1d5008e176c0fd4fd5875e017c23685f507c53f4e34586470c92153222ac22d03aa3f4c0fc85990b3611527e9c003000a08342d1825a9013192c12d42fb826e0bea3ddc7bb10113f461d680470bb60f323ecc3ad008e176c1e747bf8f7e1f6222ac20d001a096a227c4550a6a113a7e7c41d08a11f3643687cc905722b44154fcd83aa011c2ed81f89f97223c3fcc8ad0ff13f262e0802f03c93f1e32a80a304b93f1637b830c9f87194412d4801900222f444646958aca14242c746918d22166c34a4fc18f9e3efe46587ec81e317ac31940ef81de00340784fbd8b6a1aac3474fbb813a192c12f4fb98e761d947dbc3a7116622d44104fb58af21eb42a3846e9f67227c41b463d8af2143c2c7463b8c7a166431d4fb18af2129428484f09f5f087410a8d649f5b15e428885909f2315e47c84f8f8af63e3a7d5c097051203127d4c6510d6d3e9e329825a9f4b3df40df8fa3832a007a7d0c3db07ba0842209c41309be103225cc3ad0972175c1e84f9f8c9e19342a64f9d90e23e6e46188549f331574259819f10ae22d43f44f978aae067c2c287e7118621c2426c41708691f0e3e1884c9f2b143c2bc8f8d0a6a1632268c4d709a21e827c9c57b07b23e4620c84709f1f0f6423a4f8d87b215e42384f8b8af2159c2c64f898832112a35dc65104bd1ae635d85a30d713e1e2bb850702d606a47c2c1871f071fb446587da9f031e847bfc7f510f2234a7bec173032606fa7bdc5cb0c653de633886830b693dde538836f16b53dd62bb818d0a2d3dce33986850b693dc628387608a2f0e1c7b544c58946131428b84b49edf15c427a85510b0d3db60dc819302b53dae0b881a49ed3154c2b884951ecf14042c14099812a02642a64f65839a078a7b1c03d018d) (ReplayFast.packedGroup 6 0x1bf425d51a1913e134c41b83fca33f439c3b1518d81b6037c00f50ed8a0e158c876518b8a0e01bc306918a8b0f15c42c3517d831a43128a2c73d0ec1446e25285070c1a43743b284d5116e22e444f8879106e1f8c1fd817f0766051c25e50dd8a0e01bc30687ed830e40843b2458d8832159c225440da23610342c6851116b516363f6857d22364632206d11b0fda10345a8858d162d431e2bb816b034916362be8b5f16ba2d6c30482e50a0e15a486e8821116a22cc3ef858d0eca142426b90c716b14376496892b0ef215f41d3836b07061e543cb8b430f5e1ec438b87270c8a437288dc7ed0ef210345a88b17228a1a541c1857116ba0b9488d514b89321b6a858c1d52161436e86d8f6ea28b15c43bc857d16be2d7427f90c305ca182443b911510f20e0c45c88a10eca1d9c39c86fd22fa1a5c3da47ed881a2d4458b914522962d443f68b16a32f051c0bf47ed8fda465a8cec3892337416c8ccd02d074d464e0a39088a28b2d7c5ae8b6305ca18248a251898c1a1d928c0c77d0ef616d28bec6db0daa124c32c90f516a912fe29c854b0f31103658b84bf081a452e28685130a22452c5ad517b916a20d28a5c57116a62d64037814f215a4486850817e897f12fc20687790e9215f43d686a90d4a24ac496903516cf1dbc36f8792897f2d4458b84bf230a1fb45ad4b578b6a40d43a3876e8fdb15c48908b628fd719dc8a547e58a0a061a25fc40d162e465c2b88b5300de42b443988b50fbe05fc0a3814f097e2d62206cb51162e2d9c20687e50a1e1fb45ad47e5962e2d9c206877909c213743d684f30fd614243f2482981b23e1a3f2c6ad16a62d645ab806f10aa053c1ea8b5502fe11e41da87e507f220a441d48558ef241723f5cb5322fa2d6a206c4f309be45ec287850b081912ce41487ea881b2d7c5b18b5b16b21cec2ab84a3029e3dbc438887710e6230c43c88b510aa22e43ef84b30eca05fc1d985ff00ce10328bdd17b09e62d7c5b18b5316b61cec037860d0a121d945ac88b9029e21e43f1817e96cf2d4458b8b67230a2d6c8c087ed96be1de43f690232311463e0ce810a96cf2c5c5a8918f23262d9c8cbd19516b52d9e3bc87ed22fa2d9a8cac56922d1464e5af8b63110a2b628c7d18f0ef2408c1b251918ad2164a8c7cb1722f615fc8c6cb5b0ad216328c5d161030d452e33585b48fdb15c43bc90c310de232c3f6857d15b23dd45a7875522961eba8c4c571218621dc43c8825169e0b4c8c3c385074d46068c091858ad2435a8c0d18116bd460e34b85ff0ddd46065ad8571218621dc43c882522462d8a8bfc765115e2326465857511921e828bec4fd0afa15c45af90c30c1a21bc43b88cb10f21fb445c876522ea1ce426b8b4f0f5e408c1c18ad9031a06928bdd17b16a5201e4568806a2f713f42b88b5f16c6430c306873b22f340c43b250538aea414a820d041099613247c045938af207042c9513180da44c28bbc57d0d5a1eb43d88755073542362bf83d9211945d639e8764a04715fc1cc9022a2e7029c21c51718afe1ab407187ad09da11d2418c845106145be05f801ea2db128c259516b8e0e41128b4c5790b19459e2ae9165829e4112875c57721d5458e2bb83a7103a208446588b50fda22cc0d2916189ae1d92408c7f1116a204488b5131a262044c41a88b50fa1457e1ea83fca2bb21143e751018ac244028adc6dd1166456645a889aa2af143425f515585ca0e9a8a9c3b507ed43e629c8798910b0e3c39d857702d6141c44290f88f7b000443687bca2a3155c0c690ab8aee42aa7e1c1d91f85453e2e485b4a25f0e2c897514d80d2061a8a5c383225d3dae2bb83951ed543162bb90c4a12b0f6484a514987fa451e7d987e0a28b141c1c68fb88faf20a43eb5143a13e1f42422c8cb108944fe01a80c4901315d439d913e83130764404417f8312132c0bf51418726445a89fc69b0db61e9489ed063112d44ee3b79091207144e6407881ca26f427c41044bf894a12fa89ac4cb09920d12843c4a5210d44ce055847f022140ae252902aa2631834281806d07aa12141fe512f85a6445244ec89f113944b63a586130edd44ae278876f0c560f8a894c16f2145449e3048764a22b15c488a43c1878212ea7f6c4a50ada1ca47f6512590ee21e4412912385a60e341d344bf8e3612fa890c2d3071a446a88fc81d074d447627d90c6a237436c85651198ade1e5a401c82910052216465881d115e1f6c1d38765044e061a09cc5970272221440d880ca22f08041a25115a1b6430a889c2d3074d44460b78343043e061a887c67d21eb15bc3cc48c1a1ea23027c0c5751f0143de28390f6a21b141c2b184a3029e1c0425a910ba1ce1d82884c6fd0f2943b6251814f21d9441e0ac8157003d441630383fca20715b43cc51018156067a87fc4190a9943f638a85b4a1f71d841918182a06713fc7b78707206541962b885550ee6419287cc7ed1192069429687a090b7156c42d50f7830640843b050f5918622c242dc7730e76128c27c870110b543ce2ae814f02d6411285bd0b70eb93e067c081a4a1e31d54867c57d219d43be25190ed8e0212d2875c1a521d340bc1d3506d8a7214c483648c78af2164a42dc4b510aa216c461887911622334463875d0f3e1b043c550e79f3622c2872c4a3076a12c2407c8cb101d438e4588760a1c3)) (q (ReplayFast.packedGroup 6 0x413682684b0860305d4180524d813a3f0a7d7c7f110923eba915d23b2042471282cc39524564162925c4d5030d492628691570e36051c84281810766491e26a83f8a48b1cec3d052438d461e928c9c6fd232511ae7cf846b084549061ec84709c2f1a7406b8e16a47f44b48c08794a47b0ed47ce523b82de061a91cc73b20c948de1ea845ea46b00ec1e552338e0242de30390b6a4630b74089522f85de01f431781350266104c020922d812603327f8c17b1fe148ae46992298fea06a2913c51122d1489626f9168a44705ac0c681a2a4431dcc3c54f9d8aa21c047b78f9d0961487e2ab8587031a21bc7df81a2a43b01f4289863120a1486e7cd88710b0d48661da916d0866485e4218858a42b07fc1275213a2da3e6c438832a8fc715641da87e322d9484622e86d30f871f0c450520f82e6007a906c73b24171dcc3d052098cbe1b62903c50105fd0c061808144a40b175c1e65203814e034409650e7a1ce12c2900c41908dd47fe1ea8462a3fb15a446347378d3a118a398c7370b3a1cc2871c4fb0e02156c25a90451f36135c87151fb8a2216528fcc73d09f6128c380855b238a22bc458885f1f360fa425851f7882e117a8fac173028947ce82683f8a3e317dc1085149a292061a8f7c7790f61428e2b0814f223a0ed485151ed8ee21e52433c7bd10cd47ae86387f511a647a634d87a4a3cf1d543d751e58d8211728b0d09f10d6141c8b0911ca3c7141c0a790ed23c3410c0c051df823a01dc46551dd812e03328e9d1d30eb9476e2b2850922d1473643591cd23a20ecc37e84c2a3b31c048e251d7808e176c0fe51d5a0620bfa8e9c4d307ed47463038766a39f21bc17f51cda2f621ac30383f709a61d928e5c6ad23931de43d651c7a34e1eb28dcc41708b945de2ab834aa28342148448159079944c602283cca187106423850af8d360e4c3d250a3a08645b284bc631082541f62e683c8800300043e547b78046052c03887b70f8d419e01b803b097941260bd805909e140de3919084a02f1a7436c4ffd8dfa051c2604ff182ea007a7ecc47d0cbe3f26219845d108a20f27dec711206d3ebe2b991b89f4b19147de4f99890a44c27cbd17122ed15c62b890a29edb15c484b48cb8afe3e92461c4a31f3122fe2b88f96917b15fc7b648b58e8a4502459c551209122b62bb9066913f15c485740338b8e00ca445c5712185220e2bf907c910307647ec487f83b23fc243ec1d9202d21e60ec8ffc90db086c7d742fb83a60bea2c4c1cd1f91069e2bb81a685ff15c42c442fd83a60bf2129c1d305fd07460e88252876f0ea41db44b7894612da0f0c1cd03c107960e681e488bf15cc22f44b5894612d2258c4a309611e862ba87a0834715dc0d141a98aee06a23d1c5750f451e7e2ba879e8f4f15d43d344658ae61192231c57308c511762b9845c88c315cc23041df839a077a3dcc8790f711f5643c87d4907321e441c4001915a0002432c8bf10c91ede45f87b69087227c42147d3913e1f4a3ffc89f0ffd136645a84d890d722d4459482f918620ba41fc8c3107d218646588609037206c44543d790da0f5a3e4c86d0f9121a645e88688b2f22042cb486990fa165a433c8830b2d219643f85968a5f21ac297486390d214ba430c8650a5d20be433852e89b3218426c47b990c613621ebc82f07ad00063dc80008b0715c42c1458582e206962bb81a486971404195c5710b09050e19586f702860d2c18550878a1615ac84347a58aea1e928e2c73d1ee1145e2bb8516878315b41e0503b8afa40ea840c1db210116462be8590a01707648054fdb83ae3f6a2fdc1d90bf53eee0ec8fba9f8b076c7e24fa183ae3e827d3c1d91f4d1aee0ec86ba83fb07540fe41fb83aa07ea1e4c3ad07910f3e1d683ce8df712a437d4145895605120fbc1d503ed07e60ea81f883eb07540fa420f83ae083a108c1d70421095e0ec82568b1f15e42c7420d83ae0832105c1d7041508260eb82088987129426144bd894a12f2260c4a50981108e1d8842287970eb41e543cd875a0f32238c57b08e116562bc859487c70ebc1f1425f83b2097a12cc1d904b1096e0ec825a88e715ec239446f8af611ba23ac57b08e911de2bd84768f6b15f43da47ad8afa1eb23d8c57d0f610c360ed830c861f076c187430b83b60c2a183c1db060d0c260ed8308837b15fc0de41b78afe06da0dcc57f037106ee2bf81ba8f5f15f43d747b38afa1eca8e1c50f213147063bc8694a1231d3c848425d83b209727e3c1d91f8d11561438454a37f143c7c54f7d8afe3df28dec0a7022906fe2bf81bea3770f6c27851b9834614ac22f51b782de3d9e2808571030e42847b351b38a0246cc7b751b5883211428d9cfeb10f546c628991af8c561dba8d6d0e10ec141b61cc906ca357019c0c251a982de0d121e0c4a50e4a0f0281dc7532075469e392871520e146963bc9022a2d705448b543fb8c1a0fea8d1c66b21bd1e6e33b87270f3545662bd83d909e144a61c99064a0d715fc835511b80ce0ecc20550ad880613c2854c4af1a0542662bc90a8a0ab15e4289859490ef15c48944837831a426241ac6db22b220d2419c3d5109a0fe4419883e8fc741341fb47df8ae2415443b887310f222d445c87df231512ee2b890ac87f7129403785072236135c26981870fc21f8c44f8879106e22e41fd87670766) (ReplayFast.packedGroup 6 0x31a9f0cf7d27be06fc465854907c211c29efc4ef02ee11c49eec421003d4f6e23a847309de4f662a481bea7af142c81553d58a1610429e9c25b0ca2192c37653d18b4618ca9e7c03d008212f27d1d3bb1f45471e3bc91a3238d46362e4824e914b096c7e388a49f4746349dd81bd037605dc7d153cda1be1eca9e5c07700e6007a9b7c03f26dd4f2604980eca5434a8488e44b7893612da9e3c555278b14042c353c38c224ee640d87fca45f4ee491753c18a8e112a837c09d0d7516168378584a063471481884baa77f0f840708470a42b17fc90a537b80fa4dea9dec74520c94eee0c9817303714dae2a884f526d5486e2a8921aa6d705bc9b551f5832647d29dcc67f0de14ede1c88f82a76b15bc3448796a767184403887c911114ec60c9854ca75f025c9d6c035018d4eae23d93a9882e11829d3c29d274b0a949d1c09704bd4e862839278a73f19fc3cb538182a24e029cec50f25bd4e6e34c87a4a733034c16e8110a41f05dc907521980d605fa8f2c48f082e479490c4f83829e13ec0c68f82a72f1cc47275395a5ca1d929c9c14d1c494e4627087aea2171c04885538f8ace231a9c6c07d2717143c208519f89f2467c25a5389829e38928b2c55d02de45929c3c18d218d4e16283806b2475443639d910ca217442c258509d82a242729c1c7f510254bb62ac83b525d94e062ad90449f0705c47c18584a6ff1e043da537d85363eec152537b8c5e104a9bcc67f0549370e6e1827504d209fc6e64dc3a6f2370c1378eaaa6f3099413c8dc0a6ef17640fe5375872e2b923b1c39107262bf21f3c4a307ce214c42e8f9b10be1f14458818507da1d8a7b3c67f053913160b58f83218d12de0358f6687d31e94870876487cf128c26284b707d206143ed87c510be22ec1f343e987d20fcc42f88af0ec54dce28e85868bdb17bc2f684f0a42f156421c921709694cc62e59330a6e309a413a8efaa6df175414c81fca6db05bc0c1536b830642842c353698e0e156494d5367876a45b28d6c773235a1e829b2c76126c740c419553618a0e21ac84f876509ae060a9afc00504b542762ad909ca5d70ed4975535d8a3e14747c0535b902a235287bc16f21ed4d666d48d45020638029abc557031a09e40cf531da63a10229aac7af0f621d3c8d1907126a71c9c3c95351829a060a938d1850ad219f4938905ca69f19f47c4534d8c1a367a9a5c6970dd14c1e0b5818d260e4d263f89347a13e44729a2c41701b24a029a1c06902fd05962b7867d0895057e0b2800702bd22fe24a80ab117d4d069598462a67f1c043b0528f8a2618ac204509d82de42728f5c39723d5417e0028080896705ac0c684fb029e157494784b510a621747df84b320be068a99ec4f724314cee5af93398ad2489a99bc14d0ae14cd601f80c4a667027400f487f813a21fa998c5c90f254cbe0b58570a65b053c871532b829e21da994c16b264f053c2b84fef8c963fba992c18d218a3efc43784baa64714d48b45321812e096a86cd0d910dd4c7e40787daa63b00ec7f1531b8762153298cc0d9034547668ec9317a0623dba98ac06d022541e61cb9078a627154419553118d5a11ba837d06f1edd4c3e380922aa2531d14894530d8bd6424a810c06b0c0e4082985d0930f5908a60348228a613204c85287f51ed7233c7b55307872e431a982c03f03f94c0e39d87608c53187431485b4a603174497fc6450b694bf63048766a5f701a48db52f99e4a12bc71c52f78d621abc2da52f58ba60f32979c73d0ec54bc60c681a4a5df0f8c27852ed8962485c21d52eb8ab2213490b84b0a5d3467c25852e790d61d92972c7b911714ac695881a2a5c7034c0d352e18bae0f2296fc62f08214b7645c92dba106161a96cc67d0cee0f3296bc3d908dd4b562948438a51b197c9468432a5a7420c1a551a38cee468a968c67d0de14b3e02083caa59b152422852cb8082175c1e752c987aa46e2909c55109ea12341da9212a437486c25a52c7879e174c22852c580ba0842961c0d708bd4b069448798a57f1de495ec7490f594aee3a2920aa573189c2da5233a2f621ac919473787aa1cda95bc5db1fc54ad634b87b29cc73a4473182191cad4ace4258874a563135422f52af88f646e2956c5ff0eb94aae1c186970f694aa6322868ea54f143c2ca52a587661bf484252a38fce067a950d0a122ed49b6055926ca53f05bc88e529d873206e21ffc3b50ab20ffc8b6529ba21612d294cc6fd09694a5e02083cca52b15d40b787450f72234c3cf529388ba434c3cf4fafa13e3eba948c09301914a3e8f084b4a51b14a43c5528b8ab6054438484b4a497141437e84c30766492c1fc52898a8e114a103c2070eae17f2943c03b01014a163aa83990f69494e929911ca507003c0ad52818f5e1eb41c186970352118493fc84b0fe5022602d8088a4fb0544822527b8ee61e7a93cc18324ef135c3b05275807600d422752738a8e0ecc22552718a8e1144937c44b00820f3a936c5610fce20fc0cf852b086949ae821817ea4d3106c2da5263908a418c93152679ef2499620d844a86071d4418186faa4c71174930c5290f3d497e29687a0a1b33efc8318f6ba1b23daa92ec41f0d4e11ba92dd2351e9149663b992578e761e7a1f3c3e70eb9408691d902122e9495600a815aa4a71f1446a5251806a1132927c5a50e59))) (q (q (ReplayFast.packedGroup 6 0x18347a655019b1e3d0c1128ec2a9ff104420585cd1fc527ee24b849308fa27ea482c4a30ab220ba481c903120a007aa7ec8ed11d6007a826d3a90f861b6a3ddc5030abe0ed4380904d07ed165e3dd85968ebf1d7c2648766a9f7123c30383fea9f31cec34c94f78f4a53d686993a8a1cf439c3b354f38cbe181c247841707aa4842a78c55f076a442a9b4c50702a24da2a77c4df0b1d53b62ba906310be149492254eb8b1e137c271847129d315240db54e78ab24d9aa72c16f0e7a141c3ad886b213e4294a718185068a17fc03381ff049e079c1b141e184460782a1fc755287d438639d90e0a7031c249c0535182de4d42915c507245548f627e923ca5fb141c97e446b8a6a11aa82cc17120b10ffe27b83fe8fc713dc3f151d189fa4742979c50725e5531632594c4a15f1d148575375a6ea1e743b14f9d89ea3e72a71c50722e948ee283923a87af0eac1eb54e18ee6416aa2ac09728a950ae01c942aa53b027412b528b82f24a7284ac4fb251507362be90948067073401954df851621f242dc57510b552fe28494be8783142c1e050d18ac64342a6ec69927d21e8a9eec47508e60f849ee46dd8b06126443a889d0db9536e3a9874f212641c43d84ff7894a3fdaa6cc48107aa1172235c09f08d53f2620b8fc89fb3105c2af8fd8a46301ac918546b882e51aa75cc3ad075e169c2cf850b1d71535e38e8792a9ab2334a69d04f0f15510e284856521093ae6204840b00fa18d2753c23d03f135b60688067025535762a5879690db357475c886d1d4e08846b64dc59b8a510aa68c4d70349533e0ee82811b914bb624892eca99b0eb41d88164a9970ec41d793109dc319fc3c94eb99aba360475c82171dc14a3e1d683af251d532611f94a8a98f143425e54c585161a3a43cc09710f140ce39d9032a987037421084708d17519c34586470f5947961ea85610a0a0ed40a7916d0fc6214c42291e4a413125c90454c18d2e17fc37454bf8aca12f295cc61b257152f62f5864d0b6941060c69040a4871fdc46a9242a977147429690aaa9730f3c22543d18082174c1e854b793d230cc2488c26a96b1d8c5d454ad84ae096400294aca9670e9c81687a4a9633db41d354af80120332a1cc03f287152b62cd81f8a957025c12b54a98b9e529e01f81f8a94b1bcc12954a38b9e0914a50c03903f1527e3e487faa93b168c347549b895e2aeaa4cc3590745525e58283b515fd0bf6379813705f91fb60b587eca92b31843518c44a92717dc1054381870202c440cc7cd1031524602e8208a91f0e5c5ec548d80ae0832a45c05704115226280936ca90f0e3c1c48ae4a90b15e466accd50afe0712a41c5790afe071a820c773208152062fb820ca8ff0e341c58afca8fb1c743cc547b869a0e8a0f0c5bb0d9217849e181e0a8f3015c00f46758cea16d2a3ac65128e951de0c68557033d4c4e27a9312a8eb17dc35e54738056077a19fc09d00ba03ca19ec33f09ae0cf2a38c06300ba11c2a37c64b0516402a7b2c02b1ec951b635187a2a8d70f54240845ea8d300d408b9410a8cf191434554658a1a15b438d9084a8c71aac1ef846e880b10142e6803b079d4bb627b92eca8c317242e8876ea8bf13f4240832a9fcf13f417f45b78b6e3f9aa2ec2ed0dd5498e27e83d509021a8c17f926310dd516e46888d31096420c22e84c706554e969d28258a8b300ec2e684050799515e32585d5051e1a3aa2ac28d007e0332a29c1230899513e27f944f05fd514644e8874a89f4fd443a544d8ada15bc7f1544b8ba6175c3c94d6b952618245124d61945e181c5124d5d9ac2088c10e82271ab935866b08225043235aa751d44b289935867518d60a89b3af413f8de2a89709d413c8dcaa00f401c06354498bb20ccc3995447800e031aa22d4451d6a09fc6eb544584de09a46e54dc584de09a46e254439ba209fc7574dc99b9209bc13f8eb29b9337541348dc8a883000c007815ca87f25044a290dea87b3c441348ed49bcb50f477e826f1bc950f613882851b9d50ee2ea942103f150e62ea81f8a74719449d154378fae21eaa1ac0ab022936de2ec81f6815302bc05489d49b6b36dc1348db4a86700fc0fa54319d7a372c13e8ed8a85f36fc74e82731ce94d8e9b18764a85b194412c4ea3843e3a8a8bcc4ff0c1245e42c3542b847a07d2a14c01502c5509e00d801d21bd50962ea81f6a84700f40b154218012002c86f52c58bee4b12a0fc4ff0b0d50762b686770e4a1e42a0dc4610a360caaa0cc7b10f661d4c84954178aa60caaa0ac55309260caa847c553211d039e07380e5003d504e02094118126031aa07c6fd210d503604b80c6a817140424d806b05fe5026850923a91132224308540783ae075412754058086130aa01c043008e12f2a00c5a70b5a1ada9ffc59b0d6d4ff610887530bee1ed29fdc6ad0ddd4fe61dd937aa6bb05c439e84ff072a43669ae90d90b0d471e3cb91c70f2947563d791938706454287bc86b213e464a85fc4ff0932475485f502b8a16421c81586fd028e43da9fbc1cf03a60d0a9fac89d0db14fce2859050a7e3148c22e53ef8aaa0caa9f6c52308bd4a8e95187eea7d7141c0c150218a0e40828c9c507232647129f4c52908b9464e8c98182a1ef1cf487b53e5a10a4f9484453e7a11242140a093e5808a056a870c7730ec243843cf53e38006) (ReplayFast.packedGroup 6 0x58660a39360ac0713fc1c381712c05439e9c790e6a61f03bc70347c38d3a1f0a873d0e706e629aa88dc50f2235439e1b995eb0aee05ac28392a703c6439c5348a6f261e2962873c35714d229bc8738a20ac2f01f409a561580ba03a2acdc3b52b364b22b09d3cf018d01261e19067279e500c024561185a628bab07cfb50d5a14d429b846f2bf713b43d652c988f24b22a5dc4ff071e1cec0b592d5297621bcafd8f80ac1b13fcafc50ef8ab643bab05c0c1089d58261dd8412ac0f030409a56058ace53bc900560385b652c21e3c3c7288557f639e81710682204c84187f52bf958060498134abff451445788b91f7e420cafec5172bf7147c2c355f98aaa161a9b2c4ff26c91f0e36d87c308c5438e0a890e2a4ef132c93b55f796fa57ccafac373148d57ce1b5836d14ed51ae06c946aabe339f46ad82211cbd1d9e303850310d61d9c26990c0abdf0db45ba55ed88fa2ac2af5d5eb06e60db452355eb96fa57a61b58a76abcf0634af2c38b0349578e24791d2a4bf197c92f55e185c60e9aad6c73d070e05c4ad655df8e7645e2aeec47b23ed456e303873d22b5575e1ca8b96ab37566caeb55db876a575aaecc7d710b9474e2ac83b50c0e474aae3c4172b8d575e27c8559096157566f18d8501ee384a3abc7572375032614680c8aba7174c1e451d38a06474a873c70121cd57463bc95cf87361ebaae6c6fd1f6d572e39387170b694ba627c92e8a2a7123c8a95173853a0a6c32c9172a3a712c442c8f9b1f6622c48e94fb79f6e1d82211c655084557261c7920ca3330b648cc555d8e025572ae3c47f08bd571630394e2a61f47e4987500d8a124032ae1c50f07b2102aae0c16b29c956fe0f383649ff70ebc7fd52e587da136288dc4a30a0e446c3b083d325c94d9e2ac860726ce1f8c7cd84d311624302acfc509279e55d298ed1812b3d4a961ec850f263a548288dc5070ec222c445c8f9b203e12c488d81868ecf21ac8bd8767254a0fdaadec3b5181156ee41083a6a4bf0e2c16d83a721d6207c29694d2a343141c39d838f24bd1fb63f691a10fc13ed63568fb522d156e683887acab6f1d543d655b58c5e1baaad9c77317b13dae2e48632978f0e3c1c38bc69eab565c5d08c13110a3dac7aa8b24ab631bf497e4b3f85a60b6c59f537983ce4de2ad1d5a3003d56be1cb920cab5b06a41a282b1074d56ae03e812ea9cb0b64a72551f9f7e418ca8f41838e7a141c40e8821101e21ac84f8341238a0c740c155a98c0e123c36d55a78ef24e7aad2c47d01b2549aad1cff1040a01cc07095a187c20192acfc7970f2a1c547b9559d80fa1042973c6d32422226c26992e6ab37212c42c452f909614baacccbd1071e304aacbc387174156563568472ab2716842d9872eab230e2c5e8558f8b3619ec12f829eab1b00fcaa9459f8b3e16c4397447784220f7c2fb8476ab1717b431946358b4216a431a529b89f24a6aac4c0932b0f014c0745585a0c61e9295bc047256d560ea2583c8ab03450c089557f866255f602181faaaf71744a62525f8ec222bc7df906324be431a3c1c59b0b3a1e0a186c141061955e63ab87511ee555de2d085af0d1d55ae303956a8413082410580610bf155d6284900d240a52faab9c8af20c642baab8c0a304bd55be13a8ed8887707540ec829a886f10dc28d843aaadb181c7a9556b85ba2022877c4f921dd55a62ea81faaacf192c12f55658e7605ac86e556380a601faaaec7732ab955862cd85ab0e59529e2ec8293294d3f767ee837caabf1d543d9555da9aa483226ec4dd0a991e2e37b878aaab7105c23d86a328b61e92a0bc47b282d55660338412aaaf17540fe40c9812e0322a9ac73b072e54d2aaac6590541554e2ec81faaaa31964152459786820d1412985e90b2d3dae3f88f6aaa9f3bec13a8eb4aa9b1de43cb554b853a1df49d255498af60f647fb50e78c1a15641da90e6aa8f1dcc906866329a9222639d90dc87af0f5c4445545973201ac4e6554387b617f2aa0c66f0b6954fe78682711ead48863808663244154f635687790f5a468c3cb553b88f6310293cc4ff0b0e21cc435909f24f154e61ec94c2aa6f0f64a7f504f876a3d22213d04f1f36157c27c87010962109c482478b8bb21cba213c4270f1554d6a5d87a0aa67154c9e255318a5a069aa97c3871751521ea438afca3330e348cc920caa5b1a74a9387c30db145ae9b484d722d554ae16d873b0d360e34a595529892e1a74a9387c32411549e34e93a8aa4b000c00280e8aa43143c82854e581a60e2c87481a8a2b7456c3b25139874e44e41a050fb82d61cec87d92d59f7e418ca904f5583ce05bc39e886b214a53948e28341028e1bf417c83389e8f3d5472284af1e8d226644b889920c620fc3d0851d25a945ae2ac916aaa471d5c1ef8fb0a1f7141c45787db21f5232639d838f074e43ac40e852d119154861c7951fa48a14b486348658cba196c432551d8a0e1d923f6c5070fd9546e3ae88c191821e2aa8cc6170c46424aa8bcebb04d23be2a8ac73d0e762ee2a89d5130e061c045c35513971e1c1c62755119a02349c3648d2caa1f0ebc25384f09ad7542423d8a8e9ac335ac3068d60aa1b15f4252856d0ef20262a85c0b7017a007aa84c479091a2aaa873c4f921cd406e80d85c92939541e2cd85a30c715416a1281f72a0717643c84f4d876a)) (q (ReplayFast.packedGroup 6 0x18749338628aa6b4224261850b1fa1536ea6d87aeaa37418cb26550985a2546aa5dc55102a21c1c93c544988324efa955c7392555509e24c8493184150862e98fe2a5cb30ec6109565166147560a3959109894046aeb8bd89fab00945334f7ba0c654d27b5c6fd2289058e0218162945b40ec7b58f7b0f21009686891fd004a0e2c8088e86804b3f540128a2d06ae2dde1b58b769fab5394012430f8ef24752012c30f004a3f54868507f8932140c83f52dd87ee051c2578a6f20ff15b48e648ad8e0e22b27eac5031faa47f45384fd582d6596a740c49905fd35ae26f847096831d84302c8af289222e2187c30f03423a02187d0d10ef21d6c7ea8363145a0bbc8fe802503423e5cae8907f0bfe181418795971d0e1eac377430f8e9e1ce418887790a061e146b58b4110e63a1c43587ab0ec21ba437e866b0cee1e54865942728425134187815d1d1e39fc71286f3026e12bc01888a8a0ff0684ae887390a061d9445c90832c3e35ae3bc905d0a060f9417f8d6b09022a6a7eaca2d05de434473e87790afa47f4012875b0eaa3e5c3d687af0d520d341a78e6520fe334c17783e50a2a13c41f18fd500e604ca83fc56d2b4e50b483f52db8d2e452e303914aa5ab0f547f3886f108a4aba8bfd2db104944be39d912f0eca147496e512f8e7645fa6b0c56f01821a248da4b41870e2962516d0d123fa0094516818d22c63584a72912f1681458e0b585030aee1cec96a838f1f0222bc3ed90c70a4a1d9481492e50fe144be0128a2d02d60634281806f030e1f6c7df95e4945b35848978a2d297628d2897c88514f1358686891fd1ac13a160a784c49ac3358401290d11d0a44bc0b58b3f2b22598a897c503111621cc8978b270c0e05ac8b085711646051c2b6961c9d0b06343bc875b06ca1d543d787ad07060d343548e6522a22c9428183e50eb6183474d91630c7208542e78e5e9ac30094a848d6121a229c4b13856f14420fec3ef85511d0954266b090d1004a0f943ad87791f2e334c3bc857d06ca1d543d787ad069e0d3435484f11cca3f541f18e07001a1aec15d8e749ac31d6c1b390d10eb600941f285150e5215b427095090c7635845388e912ccb1264539562794421f7c2a98a6aaa131de47cb87910f5a443c36f8e9b1d2e1834a848a26aa67356c72f82171cc9514627f9450aa5f05c41c381a8a8a320744129449a0c6420cb134f7583b6075c1aa4f55871e54ba742c4ff1646301416b86092cb20e2c8b188250a3e4b6a740c3a107163a1a730d4510db5009686891fd0049354e394900c8f931bf4806423986ae4b120f0c18d029a1312012d5332b223dd40b581e12cc60b347bb80251eaa0d5c1698b24804b098416683112b22434407a875b034208e459f807d03ce0d5c1cd802484731de433f90cb1dc21bb438b94490d4a4e9a0f0cb7706d629c2012c2131caa354c01281df0ff61f24038804d009639847018239258a3a040f08e84acc743ac0c68a70acc313fc1c395ff062e57f2b2fc60905ca1b6aa99d5331ee95976a258fe2aa6754cc0b584ff21a21d6c917965b87163db4b2e522f86ce0bbc31792d1245d54ceb2d90d12a6621ec413965d871659648a88a72aa6754cc4458f6f14d629bc3949086a2071ca4881565bacb652eca728a78acb743443bc8f971d2e4174a728a6d08f629aab2cc38b20e93dd65ef90d114d2222c4378fbf1eea2e64a5d915117ce0e0c87856578ef2443aaf3c16b2bcd595629b87aeaca706746df56518d02593e17682a4ac970e5c0d343f987aa11e41fc511782e20e4488b50c58ba61744842481182e20e4440890c4aa370f5406c87c2830b06148a3915ea23700f40ae50d1a1a2439c5eb50d1a1a2446aa78c8452b49474e3b9873b2a35446ea78938f21ce29f4873964b15021c04a78911b150a4a9c8e9848f14f5592e0f194f0ac93079c17482a4a3a7474c53d56438a0e1cf49ca563f8a6e573a88dd11b21a3439ca78816b21a2078c5e754f1a1ce58fc5e8511bac7e590c9c7963f2c86439c88d8a8b118e4a9c74b8a7d0a6e29ec23c8f9714fd446e873963f2c861cec0f18a7d0a0e05ac2bb855f15021c04a78911b14f5590e8738a82ac7f439c5eb90e72c7e590cb24816b2c955936a9a8bd8ac9736fc0ce8570ac930304b20564782d64c9c5e753a988f603649d45643ac7e439c5e584ff2bf221cc84f886f1f7e439cb218bd309263a5ab22c6fd0981590e0c6816b034603440c3806702660bb4b20c37b16a158fe8738a6697b72f6c24c848117f52f6e5ed848717c158e6b1c88b8ac7b233c435875cac77483482390eeac73420cb065637a106517a7c2c16b1f0a068ab1ac3bb089942ae2aa90aaac671f7c5905367891e4d9ab18c053003d4cfe27c933eac5f1c04af1528d8abe4a32b16c50329e158ae05583b5118558a655d8a97076a2a92adecbe52b7a2fcab13d37324894b1e963844cac4b0b4c59547c1901a1f04386486990d2228a873d625031a589c8738507071613140a781e31811589e87396271821221e38688870c21589ea729625a1ce29dab11c4ff2bf221ec41395ad90de203c7df95aca9cb0e2c8a850e786e6439c283816b2bf221cc84f818700ce21ec413886f1f7e0e2ca7281a9074e269c06882cd0265439e8738a70ac431f6c814561fab2e0e6c743561d89324732b0dc5bb03c9) (q (ReplayFast.packedGroup 6 0x20be24d9266899b0e1483a445b899a116c417565b8eaa1ed2b26c46308c2134c93054eb81c653ac0e085350a7211c4b23c4ef036d58ce2e48638a9671a8c1c682d92965589e437906310f6209c407873b02de0e241a287a52c470acc1d350d38352069c26a84d70a5614b423290d30f4d587e1479556a9e353c4857561d8c96402ab0ac5570b0d13461c784d0ac070e6c8e05571a0e6595a268d0631f7e134298ac2e32629469e3f991a71096131c23155278aaa0d2aa43c47d2a4d3d567aa9486a9d70704a75446b8a9211aaa73c4f729cd195632a9570a25744b489552498ada49221f3c50507cd48ce27b9232a3f305bc8fc53df82e64f7a851c4fb214520ce23c8832a3cb11f48f255ff8c321dbaafec71b210d579619786f70e6938461cb8e10aa6303bc70c4e119f7e54c47084bc1870e0e3c5e055d7813a5852a98c0d32a6113460d381a90a5a1342ad8c49b1fcd56b61ed8408a9a33efc83187a30f4a14b4a6855998bb21cd236ec60b0db941e61509569053538468318fbf072e134483c4dad9b5a040c708486990d21c2aacbc7a52b23134ca6e55858e921dbc316835ea7af03649eb5565a10657e2914d46d11a60364914555b8ee61e8a28fc7db213e3efc439851eaa770f7c23852fb893e4bea9e2d0830fea147e9e2851f218d4366280816b072a1d1486c551b8a1a422aa84c62b082553c696988d2a36f01bc8db54778bae112aa0dc39728d94fe60b581a88c0b13fc30247598be61d62064c03f01914f5e1c581a887d759841f553b78716444a1f5d60307d54e4620e80a4a637129c98d538384de3bea9abc68108a13db624f82fe910f561443745e38bea1ada28cc6070da5145e344879887d713fcaff83872bfa1bcc0b88f6d074e588c39e85772b5a161c7b782ff0a3e146428b87f110d6429426c8765068a0fac2dc85e3043a221a9a3c16b27d54c963b88798a5cb106423950ff8af643fa958c8451f7e14b429492b0a39b13fc3038e81093221ccb0c91cca16f01ac85b523181a648c294cc41925ad499e0358112a45f4e0c0d451e7908a4756437834aa34f1fcc7df884b10de506a8a4c1270de1445e1ef84749b33366476582171dd543762419508a1a3181c36e5011883a03ca404c2d710113f56022840a9ef7154caad4eb9892654ea6b6d4f110dd2ece3bc941d234e424483848898e7a445a187c889271e00945e88fd5061e12ea4bfc14f09690c3e439909f061e3f54283816b004a2f3c0a7818100ce35b2187c30f1faa141c012897f17662e240a690dc976705ac25d933710de3dec5c8497f911200948688729210e2f245e8830f1faa00948a89011004a3f542ab83572c650c3e0b58fd5004a4524187815f27123ae2187d1491faa0094187897f23ce31224bfc02521a222247ea897f22920c3cab2920316a2155c25d887110e61f9c435909f23aa2ecc30394e3175e053ca3b9357050a1b725d9cbb3253e312a8eacfd5097621c47cd855721a245243bc850711124754887814f25310c3e8688fd5004a1d541878bd0a29300945e8802521a23f548a4897ea4071a240609648a3cf4edc5d851d5804a31249928bae9d73312499b8b869adb053c2ae816b031a21bc4388fbf0fce068c901819e984f053c5c3497f804a3f548ea8889004a43443ad897f17924f5c8438eb90e522cf493391e6967b002400d815a92ff43443bc88891faa0094917941d27f225fa444c88923fa43424c5c7791f2d22267ea8889004a2f4425d886f004a546a04cc09901992226444850702d63f540c6802513164b9459e8c331892053c1da94e71186214c42e80a7015e3efc3e28b51034606041748d6c967b0094283818d02d612ec4378fbf03460344439909f10e21f9c59e8c26a5cb00945e8818d02d612ec4378fbf03460344439909f10e21f9c99b90d10a0e00946138b7322a20e0c9724c2782d606040338c26a5cb1ca42b68779028e4e448445149897621cc0b58571028e41fcac8498b91123f54012898b17a205ac0c684bb10de21c47df87e7034603445e4807d167a309ea3b80a702560ba45a880af17952cf60a78bce931700945e88025184e05ac0c690d1097621bc4388fbf0fce068c5e48b7300fa03447f6814728ee029c096488982d63f54012898b22920f949728561167a2cdc4448c56967b3f5401291510fbe0e5c59e514993163f54012914921a1479e3ad8366a293141c6138bc916e643740a3814f1fda2f3a86ec16b031a15c4acc84c49637053c909498ba1a21de47ea8025184e2c6c86e898b268d4376283816b23ce181cacb8b3718664374037848f09a64522acbc5572c65479e8f38c529317262cab251e78ef2479c8a84b1b804a3f5461390d12b2e2c6c8ead64717a124162148904984f05ac99b8bd09637141c0c68b1b184e2e248ea8fec963705ac25d887310d62f2458d81470ae12c6e285856d1fda4224ad88b1aab2f43443bc8fd5004a565c9a3d34723cf0e0c8f39564a68f05ac0c690c722a21fc49a38c48ab2f05ac7ea802521a248bc6298c290ae24cdc0a38fed171548be86887791faa00943ad941d12fe55944c58311245d55963ad836493171de4a0e87550f5e1eb41c191511316261c5c491a7060641c24bfcc2712fe25f4ab255918ef22f4c4a58bd1129e5074ab2d1510706536a933c56f00fa421c1dd87150826) (ReplayFast.packedGroup 6 0x4d3e2b7934e8caf14dc32b56a182de22d20bec013003a05f4a87558180d60f5406b848502264574231530d8e925a8498687ae8fcb01bc3f24833876a20ca104c57d292608242a192bca6370d34a494e85831a13ec74252d1a5a2033291fc50126a145360b7914ca38f519438d856d289648fa0cbc019003a065c98d51a38dfa41ea1ffc06f029e0ffa804c5cb0e5a169431c48bda84a36dc3c943c38a16421484483c311793ed603596a48f231e4433b91a29ce701acac090cc9cdb0e0c4568b6307322b62734c56d0ef2471a733c06b219a0b6406b95809c433ed4356853725792256850936c905b1a8cb33468f8c8a1b84347481bacee03ba386c4710d79184602090088773173494b426d90361842018c27104da19641308e510e1a0f944168e6d285e00fc13d8e67047600c40fa83311c4100c601883b8905b09b472882611f9a08ecb88470d84da3944b88823b04da394432c82610e1a39bca54942e8e1b09b472882610e1a010c19881f48e1b5c346a7826d1ca209847e68e6d07e6009cb8886591c4250bc1dccfcd1cda16fc01f94a703ea39cc18884af077220b444a87890e1a1bcc1938e68ae1b5c34b88c27b1ccd5c361368e5104c200e432c823d285e0494b86405580aa01fab87c00d01895c3671480c48c6f08dc31b54a5826e5292136c26d1ce95c2e72882711cb55c2614082691ce13a9e01c8ea6ae0f00ec97a570589da1dba4f9c42d020a27cab81c26f04fe3942b80c33304765092b7fc26f1cdd22a66df8e7d04ce39d2065c2610195200609b86f3063a22a23f6c16b0a0e181c24e806b0fda43320e8c1d10b82200471e56fd80d6127430383a7104245ec84f96fb87fa43320c1c16f03055be61f99028a1ef05bc87b56f78fee23543f9884b01aa1a64b2656f58a1e4c8c96b56dfadbe539aa02c04728095bce945854b25093e0e1c38f82ade301ac242810ca9a3483c278543787aa12142315313a9a24c4a89dc74922754c56a1b93149007200c42756ef85b25bb6a2883a6a35b13e4380873b23595ba6b748d00add71b143668d28add31e2468156e78ef60c0ab72d45f0d4621bc422906324c34984a6c56e3829e45b2b70c1c5061d221e44384baadbf214c42292c892ff15744bf5137a26e05faa8dc7232a355b7601a80812db7003406356d98f1210da0cfc55d029e067ab6bc6312ca9492e2429236a32f465c92556d5a20e4222b69c56d0a995b461f283b5092236ec9678e88a5d7140c38092eaad9f034cb2556cd8a6613c2971c38b25c55b2e1c68f7aad93034408556c782d62322addd09f2b751f563ea8824ad8b17343b756c38b3217ac39a876ea58315bc34492c0acab144c208557d8bb255f2840c32d21013d763a496551f5936667ae8ea5043e36627aec1dd044a36626d1cda31eba0fcc7a84f018e761e926b9cf0107e635cab60ceed058e38621f4c38d0d461cec1f456bf8ad60eec2255039a0721b9a85ec397217a3dfc97842cb85ae1a7416556bd9b860a6c5a856bb829e01bc7715121a242161ab5cc35d08193e667cc8b2a8f87035c3e1551393da0b7462c4a0185b2280204fc09f01d936e66dc80f71aa131361c5838515c92e36a898c5d189a1c245c645e389e23e7c2f156b7acd250b43d644c5824e046c0db415389f606340a984c4ad6b1b8c81c50b1847e42c29a9c67726a55ace35392d6ad6300dc123811f2ac51e6e3bc856920f61e5c3cd87172347468cadc56af908a418c8dc84d30f3d41962809064ad5b468c37091c8a0a71dcc82956ab8cfe535a91cc4ff2471018e031820ca07340e43bf92bca357051c8d556a990f65a9e41384cca9a359ec43754778d365342938c67d0ad21e5c3c992710a8e51da33cc6790b695a960a88ee2ad4702ec061801ead431d243d94ebf8be23f6a71dc5cd079d38ae21583f1076d1b0e130868e89431b0c22c84a084af098412b458985021622030c5f100c1083e340844e80c322ac107806109e138a6006800501050c5e18b831f06420c4c71d4317862e0c541918ebe862f38a418b8e2aad3f03ec6dc569d801a001403f4dc986e62d826e0cdc9050a09c46e04407880e021a019c027006601c2b4dd41328d2102ab4cc1792cb65a5e2a581bead2b0704953569382e206a2935c5cd0c71433628290cca12b197c16d952ca003064c0db4ee3a4d6539a760c15124d64252708c38f1c220b6488f4e3d84da400210bc21704423b8a18cce25063239fa716ce3d1c5a0c547604e3d863e0c4c71e5691801e005407654f988fa53e254ec5510aa6155c54e549f831a204639e88108067527c019536389fe4d8ab47c4ff243d5a360e0863cad173da4088d43702215a2601c96878b9e07ea184c6f706115a1616c9186a1fb15b4a0e90fd0f2155f619b957cad07091c03f5681813a097ab36c053010200140765431acda50c21fec4cb09aa0ff2b3fc06d2cfb12446cd40498a1601220aac19d02a933366658ccd0a9959ee42290632c991f260a387c8acf31ab495f567788de11cc1f080e8aceb003410640b18052067405856738666554ab38c05704620212b37c19d147959b613a828104fe3782977c5f925dd41ee3bc907aacd71d141a256698ca6096222ec89711422114841834b05fe146c263845caccf105c23f80d708c245748995663827e056ab30c4a509521cd2933c38d23d1))))) (q (q (q (ReplayFast.packedGroup 6 0x35c70f40f38696246c4a792d512de03cc0a9897b2e4a059c3a685112e5223d44ae934925e20e0c3d788db8a6e45a20bec953076a255a0a9c96f25aa03cc1c788db11be05f448183591216054c49c417da51e0d6c0be933923b6244c4c889272d76266a46fd2d512de03cc4ac8773071e5c940b3922891b70e3c96a896f01e65c940b3834b12b25bdc46d88df11ca1dcc91448df838640f246dc959071e4b544b780f32e4a059c9eb86990a220eb41d883af0fe61fdc42588d527361e8c269877329ba11f424193391326264484c856728a6102a079c0f312891e460c681a682fb26742889195132503ce00985a7042200641a580f3070e25bc96a85110af225642d680d90736097c7058e0f057a385435e874902f90d2e1a5879112c923660188e788f23385c4b7800b003a1444b91972902ba1e4446c89670a225c8c4ac800b0032004c4ce928f018e23f44ae945b01da053c06b8da691b35ca446d89d711b2238c470816f251e428c46f479192de5ca42889723129e385c4ac85ad0b4e1afc48086b312f61a643c888db13ae23641c4874502de494c3d247918d32002c00e815d1c9a1e44476814f128d24064809416a8b723d40558956a5ab0d2c4b252b38ace07047d64e17869625bc2938964869725bc70b834b12ae4acc96a54158a0213348349414a5ab25644bd894f0a0211ec2a9832b10f6209c96a89530a264a3cb918967099a251296ac47b25aa1a5c95f941792ee0dcc47a52b392b225bc70b834b12ae253c351847b0aa6105ca2d8d6d0f4a0e244a297230a264b544a951d5acf647526b6c47b0aa61324269832b256646e21a5ce1712ae505c4b3895908f6154c48d8d6d0695505e48d895912de385c947895712a613f4a0b886f108a51aa4cfc4fd259221144cf479f8aa6105ca2d96af0f3e21bc264832aa80337bc07c8f2aa4c30b64b334e179c2e25ba8bbc0d51c0d385e8bb926112b22374244896711ba256400c801301da500470b5261a2ee4a3c4a988f511ba155c44f8873213e01aca63971b12b945de4ac972711ea531c4ae932711ea253c1d6917712ce083c1b7892ca2ef05ac48d97230a26254c240917710de418c42284d724c225ec1cc91c12e730dcc4bb52618d324982b93c94511ea05bca63932712b9592e06c964aa2bf182c8af54c7875a002c00e850d0ad64214b93856b298d4c660b5818d26315cde055819eae5715b41d6800b003a5cac25e573585ce0e9ab99c1e7049d5caeb959084ae63505495992c8ac8705bcb21572f875a002c00e94bf28865cae394815aad3307049c7420f8182083a3eac7d5074d4b0e23c841707aa4b0ab4bc1c103c5543e2c081c4a9fb0e64b4c54cf875a002c1d880190ace3e2c8df8509258e112c34080c49f670e6481181792d2d37063919086933f21bca0b4999a99e3702481c3ad133251944cf49018e925caca8748fd8016007400c801329fa240c46c890111fa05bc27d90cd00d60ed43f08fb307f12386470899d8a223e2a4cbc3ad133a51944cb572d87324702b95d1c1036240f2b94c3ad00160074a5f94432e4f1c8c0ad57258e9a543a219c78908655c2e1cb8152aa1f15e4288950ead130914b445709ae125c2ab91c74d0afe05e4a875041872e4102b90c5430a7a13c2298c5310a6617b2088c1110655357629c8d5cadf71a7462356e78ada4212aa0c67b2a81588e288876eabcb0f541da8fd88ae3155c8bc84d70ae1565e2ec95e4a7d30904b3951e189ee4784a734d3981f234e29f1d6730edd4cee04993e3279120c61ea83b5082e0fe4418845e886b210c21a50a182de4fac850941ea38f471c1d69464a38f14348e3531780720212989c56f21fd447e1c48745110e12ec0b79622a0cf121c34c93129eab4c5c7b84eef85de39b631686f096a7234442592c8804b00945b08a3916a22d4c8ed8b5896a715a48b2929f0dfa1f6c831907b0f2a2d8c3b8905a95b720842664ad782de2452516c15f1c7100960128b4e938b1c6c3ca491580d61414add81868f230b9c1c49597223d065e1cf8f551d0d00965b089c516c61de4adb933b004a1aa43528569204615e40cb8a2d122a2b5c5b295cb0f2128b651c91db16a25c345ac402596ba1de48118ad916a21d6c2b482db15b60f943038a2d1e5e2d4c01282f496a72d4416d85690ef2408c8788adb0c0e1d6c1f28a2d1e5e1d54b5b8f110386048470d82bb069a3bba516c77914592b6e86b8b5295af2d844e28b6323b61de481190f126762b6c7368ad6a0934124833807e91730f54241869927d2495a45bc06b0c0e127486088b711723ecc80f96fa96cb1c5cb7349c596c227145a897210ad2435c8ed8a3915b20634b86916316c95c8699d8b60ae3f25fcb7188698b8621a2b8ec357162d27165a891fd038228e44e282d9230a2d4c035838d074e20848ed909f16b25c6e0a7817ea68f051c9a35719aa662c5ab8bc0d3243d4c260b893092cd5588e437887b101e209cb118344adef122cb7b57158e464032acbd063108a1a642459596adef0e3c34c96f701aa434ab89c73b29655c461c78e8490b7053c42d51f38aba14148f996e28a4f07048fd44d98a4e136285ac50521695c361c58e84aabf0e64aaf52ef90be214caed4faf81aa12141ea816b1f5e4332733c16f1ccd3f867f092eeabb3053c03594e72bb250d29d8c4ab2761) (ReplayFast.packedGroup 6 0x1fe413382a50b89099e10981d925f2099c98085f719ae088c676426786220ce41338cd70692524a384c37f04f20df4015823919ee0c443df8ff90f961fe4a39870919ad1efe65087098bee1aec006870904190df611c8cf706fa41bc1bfc2b1196105560ce8279014e15042528533026e0c7440588050f7e205c0aa837f095e1e2468a838188a24ada1bec37d19de08e467b8333196e41bc1c04cef845e4c6a675c7cd10150e060ce802904f20c442a1853327d250b435d8cf319420a3c0f3808b01f21e64677878914660b4c1c0437d847233dc188906f27d209e49e18ceb196e32841d28029033a0df47fc53e98ca2076425484a727d15086130942ca82f173c2da53e98bee16d40f9942ca7870abc1588ca4903333042188cbc8b8b08e4a168cf684cf586c0f285c51a5500ae01580291969094625284e509b65084ae9803b082108e611c8267011e094416680a70622067451c829b03ce288416a82d301620df640c837c84730ab46618239054e32da11cc23927854c0625484a7260108c6118948ca7ab087467042398bee08e47ed53c3855632729cfc0f501f2020c0298c9c9fbb0e945eb42fb9fba0bea9cdc11d2ac54d9e1219686a693139426d8410a67b12942558162a62b00e40b0c4a509560cc40b052ff8076508297cc5eb25f12da625484a50b961dac399470986ae0842381c7090e062da25a3cb4b0e022d1a97cc4a9094e172497f4ef98c8a1ada6f0c035094e12ac049963089bb136c26e442b81fe10aa250c56b08a110ae21584a09b9b378414282711b9937866f0826f1df14bc613b827d19c54bbe7e8957d21094b862cc859b0d694b7e0f982a2a5ab06cc09081c2a1cb13dc87247ab89da1eac237504f8922413a7a7c53508dd10b62168deb1e9210bc7a749f387e227ca234c57b09ca11a42a6442da5aa3d5c2168df6a5ab10ac2188deea51f0274074527790d6427c8c5524989223642914c3a7205a1e8a910c39b2b6e0e8290dcc2d076a313a809d60f074138ae35a9025202519a6449866890a3159c2b49466894338ac1f8882b10a212827ffc7511ffd468e16c82db13fd45de1e492e12d8944beab288d2905f1c04aed44cf81a220ba22dc4cf08b505560148154a25713fc8974e0f85ba383a6d3c55b1b4d23f627a88fca217141c9b650e78342543a870c4fb2dc542f63aa96b6a16f5334ab84e2b8b7e38aa829c36f1b91413609496829c7b170471e4fef851e3fba814c7492c450c7618e94a49ffb045cac4497f89f625fa2c4c31f0b113e0e20f96b2880f09342034f51807259c2775c78521cd11ae2a0846a9d9700e49f44eb785265322752c2992871108e05184229d3f532c005459789aa165a744c00b22553a0628190b69c83141492441858a0a061270fc4f926cd385e2af92209c2b11f4a964e0f81ae54a2705c47d209936ce39d94ec9b4f13e488549fd8ab24cf24cdc0c12ca1264e27e8e80932301f496f49678ad658d24acc569273d255e2b2959e92a71254b45489fa62a227a017c5bb005e4f0c0ef4945848659ca400c789100124e67ad8ed9044a368248dc04107a2111c9ea92f491db4be479b48e391c623b475b821d1d9523b610c82151e4d238e7758edf04463a920fbc47b13f907d60fb81f50b364d7a46ece9308623a22359cdef1eae0a0c76744599d3e381c22c8e968b5b2c3458287011615169e0f18567238652e22cfc38d20a505f63b980f3872e48a2075c16b2179007627c84a30ae60f5497740198ad2004e0e188c68017004c4b2894f001603cc47a91db12ba4cb47428f8312ee0e0c1c7894521e225ea009c00b034203cc009950f061d004e00585810342071c00581a112b2006400980eb22ee2372005c8f511da259449c972f12ba053c005801d02ba246c1d68e251c8207042cf94cf230a05f22cfc0f312b2246c47689650b3e25ec39d88f512725cbc4ae814f0aba4a6c37e800b003a05741d685ad0b4e259c359869911c524e649c8976928f053c727493991ea0dcc4a7459f91ea1d6c1d6893912ee4cb44ae8509297e510c19a859e927323d4b978779204625744a28933a3464592493c70121c1238e7b088e31ea1244ea5f8335288522e642488cf1171242e39e816f10bd12f684283370979240e2578db28b3f0eb4005801d02b6167c2604901829a49e247ec14f243523b648d80f309fe25641d683af11da23f403389010b0e21cc48186fd12162574285840f098217fcb0c490b92b203cc476890309fe24042c38873213e21bc831870112ee23d488e929f09ae25148d2894f11ca25ea481c0f309fe24042c3887310d615fc1d791451ee249dc4a2873902f23fdc4ae916711e924062ab88f491fb23d427f83ad0aae222c8908873028e053c435909f12ba40a4285964524ed23b64a9894f120223d42408fe710e6427c435918b124613fc4769277228a4cdc4a28357126523b647a855709023f9c4388f9b09fe23f41f996e312ba21cc84f886b2316248c1d6800b003a1bf447684c3028e056c9b68357128923b62ab84811fce21c47cd84ff07e65b8c476895c920323d42408fe710e621ac1d691610ebe4d844ae86fd028e23b426148fd89023f9c439909f10d645ec814817f24ee053c4ae919711db15b4b9c48e58d460e343d248e3895e3932470d1c51ffa4db246fc06702190d2e351925882a7)) (q (ReplayFast.packedGroup 6 0xfbc74948938b32493a448c697289d223e029969d01d9223635c92e12549220634e966690ff5b047ac482b802a511a40cc5a51fe5145e2b78516902f0c4c73f48078e92015c3d748018ad6143484247fb9f3625fa250c681041e03044cd82a10fb2195425042e5911621d444e855705ca45e4b2f92ab22291fe60e0903c8f9b41cc33247cba27a1b4a3dfc2d9070a44e2384cb7b06d629d2362cc4d172e0e445774667881a28da332c5130e9246ba2f8d443226240322f3d36d213e2b6a2e5c5cb1b36381407e8e768b97172c08081091a89172e6a880ff1c01171e73b8d55020636ea2e2c6e3082117062ea82951d4e0a543ec8fcd047e10422dec5992939129e278812119a510be38786fa876f15bc22843a582364f221c0c76f06ff0d74b3041b58a1a13c202dc4f100b606d21bec56f08990bf6289840a85f723746dd42778efe1e0483893cc84cf000c94142398d0203042284221800a49520aac50d03be1c7c3b7405782aa088402b837916e508c6b1c9144845f01a45104223893246da110c05714cd07960a88a8083bf17342e5908482ab015c3bc8bd68107001c04140578ef2015c0aa8b7c830b14dc913415580ae57d209bc5f507c502ce59e8e2c80af0db402b40b180de182c0c2408d8ed617b418b81d5282d022e021968680af1de4af4402b8baa4632010c41924de46d2000c3110002008401580570116077c3fe889304ce02341888001004200ac02b808b047233dc0ef87fb0f9a331c0ce8ff91f7632c2046cd351a621704362863f0cce10bc692408b8042339a02bc277004208e467b92f104c2099c672961d00ad008613c808b00420004133823919ee0b3458b828f011a3304a8880b0811b08e467b800101162c5c14785330042099c16685432dd60c9c1998799011a02c60ce86eb145d02366618cbf197633140e986f30f1224942db408b86ae022c13c81e70a66099c11c8cf70622150c046887f064e0ccc3cc8b61016202cc6608d0902aa34ba059c789056633ca058cd2d0f1234ca046c267045e023467882b11959023615982b91941022e0108267047233dc27284e7011608bc2fe402d998234bc2578d148043008405381370462082ca518261048a00e40538533026e150411884530002099c0f2819d1986330465e8cb30b7e02c4016888f112220ac3e683b707ca4e7c4df80b3023a023464e4021814e14cc09b85410462114c0008279004231cc63d8c7f033a10c40f24021814e04dc11880210417346c2188d30804309e40538533026e150411884530002099c0f2819d198633040108cbd0b7e02c2010c021020622443e682b3016632dc04682330be23f6c64e41e5944e079c51e4137847233dc147800104f2090c58b400184ce08e467b84e509ce000409b821b03ca082c045828f0bfa528c642420b826e085467341e584f204dc10d8215059a029c2a084a50a66079465a837d18ea338c202845319be10c4152966e83cb09e409b8267064e0ccc05385330a8208c422985430f3234c40e781e5198632f465d8cc50bce18fc1d485bf01621bcc44641e5833a07941598d3283cb073c3c485bd12222a942188d171a0a179c362863f0de63f9209bc00119e902c6362863f0862199a02bc2b9193d000600081e5062209e402b85f1033a02c4109948b0676082c1a4834d19b604dc66e420b8676088c1a4834d1a0e344409bc3a505f502c60588223044231f2058cc75044e338202bc0010426099ca46820b01620d3402b40b181620adc67240b184420adc640405799ba088463c4001847233dc02b81e50426099c00081d92cea02c46408fdb057231c2058c4a7095600e4a3c40018116084c1138333033a09e401480a7016234ac1938ebf046234346578d1903a604dc046804b1ff20ea400040b18a66150c3cc819d014e02c475f8231033a129419382fd1a1234143c4949a85fb067401481d3026e0bf425785c3100234c217ec2791a2a329c3c4808d00963fe44888000846315042528533070102c61668d291a4e1b143c486eb158d022e0ec84a9094e192c2ea85b480af07941098267047233dc25285df0be2015c1138d29064e0ccc6838d2b03a61bcc13c819d01160a3c7e68a3f095e344a045cd2b0a8614cc3cc8d270d8a18fc3c485bd0cca244444640578be207941098267047233dc2a1853300ae320463e8279033a0c9c1998c771906074c379808b051e31fc3cc8789122216da045c4a51f9a28fc2578c7a80af16641098267047233dc0ec84a7095600e402b81f9003e0a3c04e808b1a5a0ae4655408b842608e467b8599007207e425384ab03b2015c00f8881013a0a3c2a1853301160ccc1a68799195e32943c48fdc8117084c11c8cf70b3200e40fc84a70956076402b801f1102022c13081e504ce0cec1888327066603e405887cb100e0ae468582fd1a650796133823919ee076418884a70956330c0f282310be232fc1138c730072015c00f809d06fd08c6188823919ee07941338cc3042608c46398227197e3afc1bfc2b91939079610981d90952129c252802b196a09dc1118221197e31cc75f85f1080a327465e808d01f2171c0f287fb0f9a02cc40c864b229d099e663823919ee41bc133437d842a4f52133c37d04f206741bf87090426099c64f8ca1044217dca468c7084cf0df4015823919ee0b340538ff90f96) (q (ReplayFast.packedGroup 6 0x8cc05993cb025e00ac35686df049e0844a8580bd040a16ca108c0e307624f2c177824f025e23a44aa8211069238b2015c2ef01c604bc47483b125ca4f6c23993dd0a6a151c20f80bd005616d434987950dee38b2015c59d005617441a6830b062d02ce17781d9147a119c0918dc3053602ca233c00905de501c09786df0c5a4b94ac9867f019908ce07183b1037a02341778321037653ac119893708ce048ca0385ff0dbe18b49ed870312760e0c895893c88cf07646e1829b125108ce07183b1037a0234177832111d24f2c23383630c5a093c11980e311d20ec43568211000616ce1ce93e088cf023417780e307624f2c09781bd0642568c12e80bd19c62d0a190c1d526de4f2c097423388ea0f84108408d811a0d7a01ec15b147e00f4097408d837606f411980e311d20ec41b3874d011a4f6c23984750dde0d1c29a8547083e137c2e4876b27ca1bec0af85b508ce24c2046c1bb037a08cc04680e311d20ec436f86bb126a16cc333832112a2048c4be89211a12255400f497d92a202f46718b1692a3370c14d8b16864321b451f8e2d05a63f1479b83211d79199e3338b188b6707542d995688ccf21b40918dc30536199a49ac1d7041a4c6c00193e091d31aac88b45b3a84a00e46844467947a0c5caa09424811b02342338b50811b06ec1af83670e9a05e40de823301c60ec4a75857f0d0219bc2d993db08e63e3c23a86ef068e14d42a0854709be1dac9f286fb02be023451d45b3837a038c0dd823307621aec2d9812f2d7a00e483c45b381c6048c05e815b0b66342498d93e088cf06ec0de823304c250940c48ce28467038c1d894eb059a049c17686e10dca4b949ed84731f1e11d420f8fc709be13b41ef823306ce1dbca3086930e3640d451d81e5130e25f44c09213130508ce1c19425126a37141b3876f28c21a4c4a89034837b06ec07194eb037a08cc23382cd024e0bb437190b125ca4f6c2398f8f07063f1c4cc893516a1119e376846701c604bc48083b10d561a9c51b8a4301660d9c39788e8920300fcb4348e98d4e038c51b8a4316a22d841b6866688cf038c1d8812902465a24a1882a516a2119c37686ab0d4e199c1b3872f2be5119eb4480b2846706f412682ef046607540ec8ce1053a24a4474836b16a108ce17780e3025e06f431183b108ce08cc684930488cf0bbc071812f037a18b43818a4308cd1c0e0718a4488cf290417780e3025e06f4311862f0c2e18b42ff83b129d61bb435385b50f2612a423393bf08e2542c00f84df12022d8401e804109821c0c5a3446781c604bca75857f0a6a1064233929706c605e4ad18fff007a13c4261851494830bbc071812f037a18b45218a41148b1ab4a7e8362948709846708fc70bf611ca520c1bd0c5a038c1d886fd05de04bc2ff94eb12020a7405e86bb27b924065a88b1b12020dac520490194862dac52285571201290e1c6912b06d6290a58dcb49169a2d2c1c6912a947b076c0ea8316947729245c18b8917022c6c5c34a3785da4e9a0f2c14d03c924d633383a7104a420c1b58a41147a28ec2d0c501211d06f60dd94eb22921b9c378812905da0bbc7e181bd0b422664333836b1471199e3338dc9146d168645e91d7089e10b42d08b9306e22d122d0c36906da2d820decb511332475c2278413085a2e0c5988a7d184230cc280806f0aae053489041bb81c633cc35581bb000600246868d0b05da1b847e1820d0b4206f2397d0350f251686686942b007e04b20dec1bd025a266401d9275085a2d520dec0352e125c620ddccf30d5a038c0de84ef02f211c42a4839d037506f607183b119e207640ea8cf30d5a06dc0de854902b642342d0839d19ea04cc17686e12e1202ca2d9c1d503b638b449a45a186ce0bbc099813105de09340ec81d50b423d9c96845a18b6607542d081db0e5e0c5c4984d0d826600d40984d0b87620bbc9e581329a13038c09780bd2a164f7cad048aba92622ac23a4d07a2ca2a224aad3bf08322552682c501224133d6004801106b60212679c0e308e611d42a4964699e3038c00f93df29d24efa676c73d26c533964cf8bf6864b3a841928e2496b72d6c5a78877147132d6aab93770f252556001800d0199013602685e5276525464b08951091a2552154c2a91e3917f626f84e10bf90abe15793831bc50ec61d88cb4855f099413c8dd685530abc77382a91db90abe15382af1dfd338eaa7937104ca3af21d7c3af076211bc0054ce199c2338c132827b1d65338e75d82711d55338613a82812a2d337e04b825d1f4e1e5a66dccdb08dd337626f970499b749347e3847099af4bfc2044cd3a6be07e2661c55921c932fe9ba94b4997b0014b3941e18a0e078265dc87d2cd21e5a65bc6ed0bd61bc265ac3af08e2002a639c221002a00142b693e518e6142c97a40b383b602cc4944cb38c0a4c0a656c017295d329e603897f14e932964bf903f270d32860978c9fa0de1bb264ec54728c64602642cdcd04ca09ec13c8dd498f7057c59e8c7a9903173c2ea86f098fb16642cd86bc8ea31294b6943058b661d4400f83050df531ee8c090fc98f300c473842df85be354263bc0e308e531d60af938898e715b42614c718c8a1b7c80745ed8bda18e2024c56d009131360029428947f00dc0ad49bf8bb24c12492c0411c752446166810901fa36b246ece991d1a) (ReplayFast.packedGroup 6 0xa7e14f871d20f51cbe397893101ea12b40af81cb271124c61ac814f0bce1cbc2ae836f06e624c45ad86652d5630445d38be5096f05bc25b49318e3a3552397cdc5100e1cbc1cc893098eb0dac56e4931838a12b463a472f8bce371402b92bd0d5a002c35486a5029e0dbc1b587f916b624c433f872e9b8b179c6e283590e92574414f4dc58bce12f41b7829f2d565ae214fc373095a414c6d78ba7053e05bc8b28bf30dfa428c3328be49aa316946a84db3a1264af24e3c36b138d344e7e58e3c98230dcc6084bdd85a62c9a3fcc36b0079179e3fc8d13095a053c2f381c317ba0e6c7ae45e7897a053c27d85e717464db484f89db10425a1225ec3990979179e99c814f09f60dcc2f38ba69b5f0dcc4ef4d5586e62f6e608932b174d20365ed8c0d17b62f7c5ed848317f11fe64068d130ff20704b4a85111f1612b43a4851122ee3a3c1b995bc9aa316ac35b4d139a2620326a2c0e325c9344e68984fb029e351425d887310f6427c413936d17460dcc5d391c1070641d26a2cc0d029e13ec2f38ba09a6b038c8614d3389f6053c2f34d2f8c161b6a0dec483037934b61b98bf29a570dcc60b4d1387324704678c37306d60d645be4bf79d0a2bc25eece2506b2057a588c69d29b12bce16d84930db520364069339029e470425681c51c4a41dc0af4a3789261b62406d70d0fab0dcc57d44698aba2e641da90e0859f301c16787d5038a2f3c2348af28fab2f3c1678183101a1f52464c67b0c461bc2406ca410f0a15a41b795a700491f5660588c9230a29023dfc07d273a3e84127426d85b2141c1c2816f0e7a2b5c1d387bf1f6e2074410880f10d6427c1a2951d26da453410185b904da0c72167cc0703062f3c3ea880d148246945cf83851806445481882cf0dfa3b845ac480d8faa583c52091a5232246144eb8bf7173e20345ee42a78f5a06dc35292c52d02399473a8365054e0bbc73e47d5946e1f54601911506de290416c8c0b16b2275c39d912b110e19fc2ff8ae18d2e51723eaca37148246448c289d705b22f74035927117d612443ea9434901b035c2cbc5730a0e4e1424283d50fb621149f6890a829312ec439909f10d621bc831880f0e76141c1c9816f206248fca71910b248a0d046d986f30b7205243bb859684db09b440648c995e633c48b18bdc90470e2456b47eda9ea49623e0c0d7286d180e06f80648307301460387ed179e344c3c2873d0a0e05bc26682db070a207441081831f6e203c435909f068254749f5831d0de6180c3e047ed980e2f3c68987ed173e469469647ed979e34ac6898b9f0fda2faca9582db181615a43bc90f121ae56dc1c18697074e20744118fbf113a4e1cad48b108fdb2f3c6958d131192275c0e191c315e61fb45ee48c9919246fc8ca84e1219e0e0c16d83a7103a20847df886b213e4e1c588860723164d8456a814d06ae2b82464c78515e6302c0b590fb119222145ba82e11646480c0124d2b980a2f3c5a68d2b282a300a695cc07179e34ac696d52b181534ae5e78b9f169a344c3bc8c0309260b94591836b06ae2dd2440c2dd110134a63bc80e30d621abc0df8f732b9643e2692c5730e7a181c24190c107aa22bcb21884527e1345e0d081c31dd53456ad2927f2631344e5208bce9a230d5c17b483b9fd620ea404c60910113436a06829c9a1758040994ce599ca2f72684c3db0d7933d66f18daf020237ba310c67b0c421bc2679c0032db5226616e869b0726226436c4317892e02ac069831727311a2e3a494610d1533c60c68af292a702ac4a94b95a4720adc92c4b938a6a151c3ca4b71a29a4c7cb504b6b856a0b2436c4b19a69e512c64e4925996e1bb4492841916312d860c691ea96ab10945a6c93518052d2e0c696cf1efe56ba5a4cb4915692496378844b124a11425a4c15f27262e5213bc27729b5146624185188f87181c1ea82dd0f852d1e24e956a968b0b644eb498393064a2a58dd06f0dd52c6620d86bc880b1a0410784050de108a63048228962f0e6413b9022853f1a0410780c105da418437887d9080a328414f473781b21cda33cc66d0cf129161c282012bc22074412880f210644d42c34a43a5a6209251ec6510bea1af251dcea304ba338a4b9c7d9133524d6537893517d62f3c51e8a3b16ea29046038a43179e25cc1c691a5181525ce445887b104e444c88a836f16460b644b98b5894872f3c445886f1f7e579c5794a3d947a24d2520c373181128f651d835916e928ee1b58bce946f0e3460549838a96408a4bec557208124d649a8c0914de0dcc5e7493d817245ba49acbeb126a24f45374973a406275a4a8c3890a02199a49ecb9f097615bc5e7836f16b21a2449e954d181524f643790632c4e416c603877128f924ee3b8905c926f0e141a0493594de12ec439909f126a48fc5ba4935975e0dac5b849298a02416c8cd816f119e234c84f9083030e042417f4703872e51da333d19b074e14748bf45b39eda41a4b9a452386ba0bda25ec359100d11a618795c113ad119eb1b88d2864312740699231062f3f0491141bb846606ea185c30b05020a146e3430b9be209fc76842339fa212f2108d2930a464a520dec50500de457a0ddd40325de554ca9a40b38d3a53ca04fc05f09ca1534234809e811b23c44b98373129500f6afb8b728057038c1d881bb037a0234177803d0642)))) (q (q (ReplayFast.packedGroup 6 0x5548c0470b8e162764601816f22ae051c1c4892305ce24548cd83a717be14b440f95fd0fce44045f6492392c2471c606492196f6148a3e6c50d0e465b52291c2050276248429187cd138a25a23e6c9c51825148e60591c107322e7c291893512ea25743e64523839647041c189d705b22d2456b8e7d0e3a318c3328522924321a47598205182237241d481cb180a155c6d787f90e921434391835d0ede0b645228e7d1242248cb5a4c059a565aa425d4c018d5a4af25edc47b23ce4eaa5a6c2d912a5081629382048f4f121c7954205827608145a6836b16f6455c5ed84bb223e21ec4138c01167a471c3d38b78980312ec43d882706b225048e387a717452f6e5bd8b771eee0d64b558ba11ce230325bdc373182212ec43d8827223e2e9c1ad912316552dd630983e296b3422c198899a969b29045a68359173d2d563518b5328d92d361c4874502de0dcc601895110ee140425d93371812051c437887306de2dd4407909f16b21c741a0966b030e0be410d833903ce2c8a594c6a31ada5b2a4cac49329e125c660c869d1801256e25290c51fa50816293813b040a256c6098c0b12d3190c8ab814706b225a24adceb3040b081409d899512e11f36b3c92bf0d2e256c3e68ce4932b27144ca840d881a29061b58b74881b5aac1ae836f081927163bc856d138926568e0839917d62e7c6018975a82a30124b8c205027625c43fc8e9f0e922904252850d0e4619943b7861f228214dc95e91710f5e1a9436f86e31a5a25d41dc84c106620ca49d38cad227525d63b7861f0afe10b41e69459000604d40d88e8892e72fe49648bde92e308143fc8359182234b41b98d2b282a2e9a4b6c47d17f124be23e909490d304ec52048618cbe28da102d2b3084a04ec102892f0cfa21a4430871b0f2521a621290b710d224d44ca496990ee2ea2497cb550ff2546c198899b20a5081609d820516aa57f44348c13097621cc8bd909f18322f9c24c8e4100de0dbc3218b2d24062d8a434c71b10c715bc3bc8794840b3acc2128869298e1fe428684a50e92546c3918147210e24bc0ca8863094a15fc0bc83991eea38cc883820500c524be0a38749125e218e6088501097621cc84f8862925f15fc0bc83991c6606fc0718fe090d304ec5a64863a6da0ea2430c93518dd217e27181b6906313dc23c883088d3083c8e1897282770dac234813b16f510a62b39356853f19fc4ac82eb2a9504ee09d8469053e10a40a7819b16520d5c42f419b80d244dc891418b8316066cb6481be90bf11a45d2413b862204ec14f474389225762214c46913ba0a7cb88842908d237548c88af882770dcc09d469fa78243d22f4c415089510a61b5829f06e61a7c2348dd506de2d7c4b68969071a17a41c6846912d225b47b788711f361f9c43784f50aea157425684a3194e1bf40cf90e1014e0ecc9608bf1085221843bb87752e3e1d0c35088868e7f14e4853469f88d2303a14fc29f08d230722fcc74b0e8e55022f4cf6f10de418c2ae852d03321e8c3d0869f0d421cfc43445c38a8a06fa234c469267217e21d4c373174d04ee2ba84fb094645940b7929f0e8a0e246e387db0fba427c42f83a90b86203c8318f9b2cd64fdc09d834088d317a45ed855d029e218c8258f6f0dfa21c44398f9b213e438494f83b3125e11a41ad836f1dc21032234cb9b08d218ac28991b109da1022497c67d0f25228e33e94d690c72ddcb558f76900b1f6422745e98bf24ce42f4880517460d641b58b78900b4cac2f48c0c8f4f0e3483a470b86b22e822f4c29f0bd2190c2fc87850aba13ec5bb8f6f10de21c48318f9b21c20ea41c6869b24ce1e8c1b587430e7e1ddc497971e8bd30d6414f85f91a6617a4188878517423dbc437887120c63e6c2ae90e1075213ec49f8eaa8bd30d645d4413b8bd204ea321c36b16fd17e61b9829f183e25c44ba8e9919e22e9a1dec675089e11441de92688043159c010406389e217e4031413b8de613ec2ba855d09465c7c385877711461e9c402864304a604ec4314e998aea128c0b784fb0e8a4a7c3ed885f0712203cb3585e922ca0d0437987dd1f36418c2ae836b1d32416a459d5bb253d21a67b788711f3613d4459886922d92f6e1b98cf117b53ace1b98c1e9d570e3434d91e90f461d0c39f8e998eee5c7a738d0af2d4e235271ec6a3071a48a26fec3d508f221148fb4c1b8c5e1bc2343c4f72c5519d6343867497e70dbc1b9802494030b6c50047e387aa11e43f1493380ae408a14fc29f12660dcc60d8bf3053e12b483d8af90dfa579c81f8ca6926724cc14f8dfc9c6705e41cc875506520d52717c1c113051cde2418736926724cc5f94e219f36539a499c29f06e62e944998c1a9b9b159c8da48c985d623226e2c755073205e43d7854b251637140df4bf39b9a0a7c5f98dfda34a37561b98c1a97e70a7c5f98ba49b9b0a7c57c9329181d37260e589829b8f157488e904321c1371609081ca9aab038c9ec908c97e74cac6074b9da39219cc86f4b5ba82a2fc2498cdfd1c660aec717472f806a38a406345e7853a5634150429f8bce1cbc14f880707063a1449884bd18e924c614f8057257a1a5c4ce8e210a221d24ac289310dfa149c8b28b9d139a49845cd429f86b2053c27d899d1c420a7c1b78373004a5aac5d38bff17e60b649b680d7228644ca498d63f22d1) (ReplayFast.packedGroup 6 0x1a2428b927316291f768ed809f059e04ec3f486fd029e25ac39d818b116e01ac0bf8ee30fba1f843e28f9b0fa622ec5f98b152a3a0ecc1f78bef2582029c16c811492d7062c8ed809f059e1fa437e8ee117e523967a492cf1bdd1ffe8ed9270858b1ffc162818b013e476c47281828fff062c2b487ff058b0b140c5919115f90b1616291db013e0b3c0c588e591ca41ea3ffd5a717e50b165f989e123b6027c16787ff058a062c2b4896b17ea1d0c86b8be692d7062c8ed809f059e1a243c988e58dfa1fa23ffc18b23b6027c16791851dc21bf44f0814f12fe21743e2896a8fd315745cc813a858b0b6c16c8a0283371cf47db418ba3b6027c0c5819b071e3a14167419b86e6066c16247bf854e2e8a0cdc19b06e61efc57d818b071a04ec39d94eb0ff22ffc47288d506ae209c8898b2a8f7f1afc0cd91db013e0b3c1b9818b054e2bb40c591db013e0b3c35f82a702762fcc27c873b29d6070423487f906ca2efc5de83e90c6617fc3df8bba854f0a9c09d47bf85da079c3df419b86e6066c162c18b027654ac60b419b858a0dcc6d7818b23b6027c167836b16fa053c0cd42c586e6062c8ed809f059e1afc162813b04da2e9a162c13b139e0a9e94f87db213e418c410804e83172decb8682c5054e062c5918e2f15f50a9e0c582c516462bec59182a7174e2c8c5bd8d33182d0a9e0e0809f0b2a164c27084e30a6e14e4153418b9646062c4ef42c59646307a115c2db15ed062e16c818b031a0e2c87492e28453127491941dd883a4b1a0c5cb7b1d662c8c57d82d912ee2e7c0bc839917e61fe41ab813b029e1afc07a8b2b05ee18249a1806922c21f8441087e90fa2226c3ff9113031608a4115819f058a077405395510da925de09d8b9f02f21d541cc8f7517e61fe469589772c1e09dc5ff90230b3619ec0f980d70a6e4e9c86b82eb1f322f925cfcb9f174d1f0e24587c2973f0e144594b99829e2e62591cb2316f52e6682284d725352dee8ed809f059d25764ae87f296bf46044914b5b813e0d8a4abc5090aca4f3c063822112ad1e7e23d879e913f126c44f4395872a4c22500ca012a250ebe1d793dc96a702e47e74b4985de306a215c02708551d1e88a813a885f1d1c217478b865e1e2a59ec2952e012c8e996813a962b1574870446b8a7611aa445c88b0275027e3ad809e96271aa435286ad001616d257cc6ad18ee151c7cb4ae9a57e1a943549679001640d2470c50711c12b9625696d095b712747404ad58ef24d52522c6e12801290e1d7903894830e34b77490b8a0e242a4eec38d1825265e27e9730932b0b9cb7e497580ce36623dcc47925d51a869ac8db901fa34e21ebc5650a120a9414e80972c25066e0cd83571655013e82d85250e760e243d283a702de15d4283911311ca1a84159966b1026203c80f87b9115e48ec027951d1ee20fb42dc83d692df0b644f0496ba4322f9a4b4c38d183d257642587d4928303e46a44935abce2bea490d52b02751ff687b8ada8e570a9414d866f04bd19a633487fc878f1cac1e346338d462d4c47241df83be18ca267d15d2de104ee04f84cf0276301a434c5091f15133e8ed84ce8f831a8c3e0485188ae035c98747d5882e248238fc4fd2bf1133e26789408e131dc488744cf813e1c2404f895d0faa04ec167871f126a0e3425d887b0fae21bc831886902f221444b487710a8e152c3d1946d0d2e2ff496b8be318ee072c4ee81b705b2133a4b4c09f06de440c33f8b5e90d32574434871e92c33a7cb56495d8276027c167885112de027c6ea896b1cd1214642889418e3e12ec4378fbf2bce027c57c4869813e21a45d2485190a2027c38448518e3e21443ea813b013e060c394856d097621bc8318c15183a0e3434d91ed0f4524d604f8c1c90d3027c88f8c1c90a3027c09d81830faa1de4428871f10d2557c34b836f220630545af86590d1212ec16d8bf110ea124c9fa49239ee6440a434c09f1749214638f87d50ef204ec04f818306de440c60a8b5f0d122d6a3eac09f1ba91c7e04f8c0e881b1d2438f87230e221d2402b95b8875b46044ac409f813e476c04f933910d1065e3a4851128c2214204fc09f0faa248c206850d0ada1c6c8ab9465216644b41d68045032e1d341ac871f23624b6463d4197838a580c0cb440d8faa248c09d840c92471f5404f813b124624d44a08c7522ae051c997494192462dda49aca4112470d64491893529ca2b948ab814710ed24d64918941126a2f048a84935926a155c5748b13132a2c524a0c779219647041c189230aae24d41ae915116262b542498a4322a9248e1ac892315ea2f1c1ae818d02d62cfc87549238ef2432c601471f8a1a1c7c30f876e924311e491b47d5813e3044a7287d48a470f6417e409f813e4ce4291470b894a4122291c09f23b621a2102d6911ef9027e102813b0a462484385857f0396248c252850d0ada1c6c8ab94652e5601144a093e504422cf4b31800f027a06dc04f9157028e21dc1b58b6c9283455c0a3946507660d644ae8877128212ec438887322f6427c8e38ba3093e49b45cd95fd17325514720495d90ee2732491c70b13ae24d47b4887b0fae125488f8b9f05b250d4034835b16451c2e3858785132e1e742bf81cb18061294286856d0e36455c9f28221167a003c0c9813d277606dc1ce809f81da1d3427883df013e)) (q (ReplayFast.packedGroup 6 0x2d7203bc36f111621ec413800b16c6447c891971d169d009600580251eed01c6005836b13a900ce39e816f126d009e1e0850b0eae2d7a005c5e1111621bc7df95e70bc2222c43a889d10e23e6c1b9800b027601dc2ab82270066027c32187790eaa0ea428b822b0e8e196c1c186590f6a246448b8af715e2440c34b914b0926197457982cf05ca1804993814f0fd21bfc58a886502d205b468280270f8e063c038422b8c860dcc00583a9044e08aa32dc00b06e6178403b87790a2e0ea40198755111621d444e82270e8e0e0c3da8af715e21a5c51b464386e6089c019864306ae0b4c56846438bc2089c4ed87468bc317841c585e10276009411381c5061e05ac0c68373006643ac1ab87dc8bc3089c2f0437386e6222c4378fbf2bce0dac1138adc86e7009411381c502760dac57195c1061e272a113c64305b600cc11383730c860d5c5ee464386e6002c01280330c8601dc3c9873f02f21d1c1c181b9037e072c08c81211f76378c14d819d066238e2321c03306e6089c012864306ae2cfa321c09f0066009411386c92abe05e41cc87551eea002c3bc864306e62d9409d85070e0a0b3c3f486fd0a2e30344b28bed1a522fe423e84170cb612fc9458775037d196e34b865925ce182432d477581a20464090906f2aaa3852382c033004a089c364955f0d2e05e41cc87551eea002c3bc864306e62d942bf87290a2e25945f687051a52248c44b85f5108a3fdc4b947058ef2440c32c87290a2e1a5c606896517da1b64694896c8d9304ec0128227181a54ac609464380660dcc01282270396468c6888e7c86e7002c01991a506e6222c439886b0276089c321873b2a3a0e34445886f20c604ec1b587471e021b245bc4227801619fc019817902761c143ba888b10e601dc43584bf0f661ceca8e85ff044e0bb43bb8383037206fc06d81190dd61aec15047778276222c439886b0e7654742ff877710dd089e09d8775111621cc43587b30e76547400587050cfe01dc25f88710fce21bc8318557006605e4012809f039606e41c18747248a0b34296877122060b3c0a7819f1a0a029c081822726f226ea3d9c00b0e0a19fc3ba813b00ee12fc445887b104e21cc0198b65234a05e404f897b12f21ecc1768357165a444c1c181b9037e036c08c82a120de097c37585a30ca617fc4919161059d1ece01281cb12de06e41c187468eeb002c0198705234a00944ee867f0276141c4b5877505da196c16991131f7220742ff8777a0c64d2c7804775804a258c4af813b0e76002c33f878504c2141c04f81cb13b20b64a5983a71f723edc5fc881d0dfa418c9228f010ee21dd434b85b722061e6428b8e79059e14d45f682eb029e4b5c3bb4705801600cc8d2867f02760dcc445886f10e6418c43586430e7654742ff8705071a2b847804705939a271a1b9c02516ed002e4e783730016222c4378fbf1269002e019817906e6009400589cf0ff21c141c189690eaa1ecc3d789830a961e040e581bf2d02048407181190d6e17dc1aa832705351c163a382db1a55002e1b989cf111621bc7df893500160dcc4e7888b10de3efc49a8705126600ca005c705006600940054705939e0dcc445887310d604ec759873b2a3a17fc4b48747110e0b344ef400b8eaa557c1cc8179204637144c186ad1eea152c0e5800b04ee06fc08c81f301b6563a32dc35716490a9e0f382eb049d01de04f86fd0e5223f4167403380ee2d6c15383a90ef2098409d809f0ffa155c44589e110e221cc43d8ba31f36209c16d83a7070624fc4a1865b059e4c9c3f4814f0dfe1c148b08b1502d205b437e8d050ae217fc30086070a2e019c0138b1d1736063c0f389c100660ba4713824f28824ff232dcba30ef21ca488185170cb21a143398b9b287e22420c7c49305b604ec445887b104e0e9c43a889d0a0e22fc5a6818f16d6196c4334891892622443d947fd80ee2d6c153802517420ea4012813b013e0e1460682db099a22cc41082cf10d615b4ae287fd0a162f7a1d4c779013e3b8486586fd0fd20b3a153c07716b604ec15389e117521cec1c6952b110e44ac3a38ba30d2e17fc166867f0dd50a9e03b8b5b004a2e8409d8025013e0e14609952b04da0a9c60689d9059e19fc17691030ee21df48cd93a705a6079c592407794060ea2039c06700ee01cc0c38fa302ce477a501c7f9139e27861c2888b10e6427c09d923b00ce141c43591750bfe05bc39e886f101e027c3a38345059a07fcb99836493bf1a5c37749db871a2bf24eac36f16851dde27c877717be388445848aba92222aa4e7c02518211dde5ef9189164917860128af4827317843bb8138939b0e34445887b104e43524e0c385139925de97a82a483bb00140ee496b804a304a490d08b1fa1207e16c8f1c8fbb0b6416989c082730acc3ba81388f7f0bb4b034025813e476c012970d059d0b164578764831715742b08bea804b009449082c4804b0b14012896b15ed0096490802512d6062c2b487bf2d1a2f823dfc02512d6476c04f82cf13b62f84287813b09f21cec16c838d29663ee41d38bfb0bfe207c1ec840907d33e6c1d98b14804b04eca95813b004a53ac4b591db013e0b3c27c836b16f22fec3df83e90c1a0d5c593402592d6476c04f82cf02761cec0c585690f0a053c3f486fd0fba276c1b790c11c3e009445889d51f36) (q (ReplayFast.packedGroup 6 0x78c23443058b620c12202c2ed0809009e2528b65004d1ec685e839b0f610b1e3ea82c7133d36ae6d58499179137165ea8bd32b8a452c5cb86972abd36e60a38daf9fda060a6d5c48709262f3485d8bca9b3342bc5cb4c5d8ef231726c5c6a32b01298e5d8800b14c52c3e50f800b161d35665d48bd89a9325f45334d3982421bb2583c4891861285e583800b142d34ce630800b159d34b60058a189a5701c45394d29838a3a1a692c35d1441342671b8f23095e3cc23e6d08d2a7214d43e64cf18a1a1dba672cb9726562f3a111cb971642088c5e44cd3801629c2653c50b00fa26443178fa1054d31ee8738eea8223154c056811098eb126c24a8c2098df0684b704c63a3b62df262ed22123dd316e34b958098b32a6c39b8a8c98a70f4c4c84c11876a156460847b1a85a1ec200ec16f0e7a0072620cdfd107910d642c852b0869307e83e95d30de1297e1ac8a5e983b0ed41fcc06f07f120ce27b88329837051c8ab81e4907705bc1fcc50510760fe260ccd8b246a3ce24a0c9411a8525960348964982f1dcc53b4c159b4a361c18d8d689827002c5e54c1187aa3f2206ac0d52a612ae61678ab8981f0b3c5374c0b9596002c62e4c099562002c6224ac798b6002c5634c07961a002c50e49718d3625c24eac9d51f2130166f38f41020e3c72601c2dd17ff1a74ac04bfd80162e5a5fdc3d500d612148f94bf994f626a453f806b090a035c6cd966d1c312fce8118bb697e317fc3734bef801629a25f6d28724a12f9e0058a7697cb01647c8455f8ab6157a0c0c4fb029e06024c0c00b14d923fe4c0800b11fd2f8e582800b14292bfe5d089d093c72bfc0058a0e9357278c00589aa906b140c88246d5912e1b520dec60b106a06f25f0c18d15dd2f7e2cd93d08bc31784b7d4bdd80de47825e3c69d1a492f0639e91a8977f002c53a4bbd8016282a5ddd659205e4f5a5d4c00b14f124be06c892e926f002c49b4ba78016291a5d2c00b14d52e8600589a6973f107405d8428906715644194b9d9d2a39ec0848d588abf157c5f54b9b801629625ccc36d14ad04160828daa96fb0b3c5404b7b8a12159487b4b7987163e1a5b1cb6308e92dde4f68c2b092230da5b1c47309be14d42c74b5f96061a8c5874b5d851e3f321a9c16b0a02487a1a8c35106a52d6e2ea82990d2527fe0fb89fe969f192c14785d519a52d3626f84ed28c12cb623f8495187d2b165968906814312a43bf80a10f5d1ea662c800b158902862be87a901412d0e04395630a2600ec2044b3f807207ea59bc05908112cb6005898682e705cc8004af78b922bda595c00d20bd1eae23787ab07be4c2a57bd0df15ed2c9e3428b9c964b19449d24b23851a52aa001c0032e1d2c76130825a95f7025c146933495ef54643d640a18a9a028435d4af58ef24ed24d8c29326691db64d8800b13d51da601c955280ab1da43b68055215a021a062c26101892bce4f7806d18592bc629b8fe895db14dc9444ae3801630d2570c539259928be82e8547076d183e59c800b145d1796289965520a234221d2c5cf1fbd017602e83a48b7717942dd860f27723d923d8d6690f612b7604493c8836b12940da4ad98ef64cc4a5e41bb8a1206ea568d56111261af2564c06b153126f6b088a84925724ac4de46fb83aa426c38983270df5280e0068005010927e64fc82d905a626824fcca2305aa26a2433c8671511279e2d285f306ba5b0a4e1c9c305a60b544f549c393860b6459c49e18b4a5b0a12cc26104b1277e2bf94d093bb483c0df49db8bd6173c31c46f98df25c82386d06f0ca2195438649d9a402275626f8f8a93a71dbc3a6835e939f476c95b49cd850e194466949cb8ca221e24e3c11f05ed270614685fa937b26c416c8a84937702747c1825e92f7098411d81f886a70d4c27841f783ee27e24bcc5d5052a3a9a4b9c287249925be2e9929692d72a6c06c8a1092d3057c7164965934201ac5124963967e2cdc16b8c5292bf299c53c838914b1250e06b8a7e926b24d4533493f94ce24de1c68a78926b0e1452c492d8ad25532495c2dd05b626a2448c69b1121194e32996809247274c03789ba9233246406980d913cd24664dc80d71605245e51891ad146522fe55291ad154522ce5088a0f076a285244cca191436181c507489195921a74559488b954e0ed454c48878c961954067825e90cf2a1c3808a8090cb2c0432f8b0c8ffb2f541878aee8ff31e9439d8bd48fd3002c2b0856318711f7662e830f16191f1ea4b8b00875301ac282917b213e0ea23d9cbcf17aa1c045eb4777801626e40558b008eeb09843cc8fa719c10bd613082f48e8f086c7544705872e490cb2546ff97060ed45c046c980162d4232ec00b1791196e0058bcc8c87190c4de806f13c5190e0358069165d18060d58f8c8bc31a6c3518c408753491c85a437387b23e54b4d8dee8423120c108413d827a4f92108c5050e8a08421b7c00b179d0dae84f935084231a641ea821085cb4d445cb422b919e42ba113c6a308fe035ca7b418f80162f5a0b6c00b15dd05a60058b728277002c5ea409f80162f6203bc00b17a101c60058bd2804b1d1432f849701562262005c00b29ca0092005c07100160dbc56c407180e200941b78077111621ec4138873213e002c04f8b4f234a002c829409f801624b4495809f253e133482982cf1cd2) (ReplayFast.packedGroup 6 0x29625b5c16f17b92d6650590d914f11cae00281f1017a1caa5a8c5e704be32f49d24abf8a02141c55f4b1f829e2f7251bcdf9033a39323a3c47108e60f7c8124217866254d210ac215146e085c3a3492789f2249a58cc50f29fd294e6d28d97095e352a10aca371ad208546b74a379b0a085c75e4925a37e1a042b38924922f295452991ad14ad12d648b8a34821b13ec25a406980d20432460c73b0ee61c04460933e92435a841c9935b25751fb635187ec902f205c72f432d865a24842604a2f8896097422647f98a0205acb8b414993361a04107814903ce1bc465b83bb24d5020e00780828fc75b7ca6087e28ecb0bb4830474ba5b6557a291cd0d05490f0e00f8ffb0c050dae2c184990c1639820a6d6531c4900ae3a591ba804f1404013836b0a45009e013858100563722013c7f9004e160401581cb0016148c5178a3702f2053428085570976027c4398bd513a221ac84f94bb27421cec6828765059e1bf4033806b0bfe15b45e483c3210e4fcc1c18bcb1ef62f3251bc00b12a528be51787f886d7002c1b54a2f8056148c0a6800b097621cc4e8909f268628da499c03f018d23f66718cdf1d4500ae3fc8027126600ac3fcc027001605a4280836b897621cc1b58b9685cb503c167402b897621bc831884502f20b9401385570016027c5178523029a23f45ea90330e764cdc93c8bcf09aa1bf40158b19179900ae2b680e30ff21a5c63b84751f1e151c21084df00565b9c00392d90f311fe600587f907061cfc0df4b198d46498c9578bc9210e2f2a47ec14d0aae002c3a688fd06b646c45908bc900de341247ec00b0dfa1c6c47e4a2f8016254c291c02702d10b962808027097621cc84f852305ca25260058b8b26a22e8a172c523004e12ec439909f0a02002c17289488a47002c5e9800b17b2009c4bb84bb10e621ac43790630a02002c5b9869b0a462f54819873b24ae1d845e787710dfa4322291c00b1b5605e425d8875113a21cc8bd886f20c62114280857f0e9a28bc5e6837516a235845e58523179e51940da954907660f4c5e483f70c1628de1ad8b208a47053425d88711f36155c0058b1529ce0ecc6828bc900ce148a517c69b02f2155c8ea80d1145e0e0c5b581bf0cb23572517d59123d125de0058b7312a70de45eb4949897621bc8318b6d215e2dfa43bc67f018228ba111c00b16410526286872316b1009e0a4800b0446009c5cb8bd50a0212ec0b7873d206221bc4398877264e1bf4407886b213e051c16794e3247617fc033886105f20d041a1911103fe2c8415381e717a6093cae282cd05d22f244e8902b0586254c5e54861ab7e0ce2013c94910c2002c58c84bb10e21f9c437906304462f542c08179029215fc5ec89770cfe009c0e58a3713a12c6600586fd0e5223f647e8bce946f002c5ec8bd50e7e06e41c192450a5a1dc428b910317965cdc5e740278cfe002c25d887305da2c644a5894f2206009c3be8bc9274e49dc51b4b198e7612ec4388f9b10e6155c0058bcf029e2c541d98dc5179236e42ff916092ef002c5ea8bd90aae2f4caef8357164125268d288618016253c0a48581129225dc4308dc8946f079c5904977844612ec4388f9b00162f5c5ea90ed059e252c4a7858117a6260c7d981cb01b6037c08c8dab220e37bc0ce8e469293088c0058bd517ae12ec4379063029216045ec923924b20d2c5ca869b05922f345e989490396274473e8b1905d62c824a4c2ed01c6384a430c75502f20e647ba82ed03e62c5a168c11d0395088e0a4822306b2002c5cb96ab17a612ec43790630e3a42bc5ec87791822145ca6b8bcf0cb2053c16847cd9fa225da168d2bf0d2e12ec43a889d00160d7443b8b1f17462eac16b8a368447002c25d8873213e088c1ac8bd712921c8c5cb816f0a020d748948b2117b219940c3806f1791088e005835917a62f5c1688749097621d444e894906ba143439184a500162e5c4a5894f0aae088c590908711060b5c97d8bcb15fe21843e6869d179925260058ce485a3002c5cb84bb10de418c8578bd8829305240058bdb0ef246948658ce48293366400582d1129225345ec8bd502920d5c5cb4dc5adca484c5e6934f17950b4625d887310d62f6c6cc850105a2002c2bf8557129225344a7894b17b22f54590873b02921f7c3b28b97179217fc0bc8b651b720b3c25283c10a161d5c8c087eb220536e6439909f10e23e6c0a78b1502fe0eccaac4d99801612ec437880f06ba0d645908b972d422f622b8c00b253e2eaa168c00b17a62f6c6cc8dc700162d442b882d1097621d444e8873213e21ac0058bd51b8a2e5c5e4929f1b72442a2b8c3570ae136660058bd3001612ec43790630ae22f641ab8d989b8f0d742b84daf80160dec5eb45718ae22f6c005855717a62e5c590816f25f627446d594f125422f645e78c118ef2432a2b8cbdb0016155c5e98b2106b22f542b887df028e053c6d78bc897b7063c005964083e7166c0f9867b274d044624a8110963321ec3eb8873213e01a48c793428bc303d44b245bb8d7e178210cc2190b752b9627b915292df2b9482e4929871224a21c0c4e707010ec61d893e092ab11e460841bb8aca06ea001c95500051336223896e885f1dec217404f899a013a572d4cd1631013610f804c89430bb4250438189b60e024cfc42515c916c62a98bda88d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x984656400384c2000a202c4050d9132ee1308cba99b7098466d45bd84c216f24dfc261137d128625086c89fd70984a554e2b9c561b227f4d2df0d910626130818883eb09840fa4ee19dc21b227f2c2612c39083e10786c8917b098445e4fe184c24aa2347c2610d1d184613086109fbb09848eb4fdba2e61b227eac261216136de1308db69fa709849824fcf84c242f27e6c2612cd1266e4cd86c89f9709849bb495992b21b227e3d5a70d9121f6130887c9f870984abb4eb19d621b22755ceab0d913f06130901a9f7b0984a514fb984c252a27d3c26129593e96130924c9f4709847e14f99a8ba1b227c3c26128753dfe13094249ef309849e94f7784c24a727bac261201517ee13085fa9ee709847e64f7184c23f1a72dc2611cb53db61308fa69c83390436446738ce61b2214cc2990d910a5614a86c883d307a436441f183e21b220fec26103f90a3614686c885270a4c3644297852e1b22061c0c30d910a3e14786c8850f0a1c364428b85161b22144c2890d913da61308f7684ab095436440bb81761b220f3c1e70d9107e613081f885e3098417842f384c20bca337c66f0d910bb617686c885d70bac36446818d021b22348c2610d211a4e1308692819b098406642a5854a1b22342c6850d9107ae0f586c88cf719ec364429b85361b22174c2e90d9102de05b86c8817b02f436445178a2e1b22344c6890d913d9eb66916896db1dec3c68b6c9ecb05e43ab4ab7956e002c62543958ee60e548ce40c181821b227aec171245d080e101802e96db1a145b64cd999ee09941348cd89e6f15a43cc4f2d84f637c26a1cd7904de350a779c2711de53bde79b8ef71e593cde132827b1e1d3bde1388ef695db3f34a12943315d9339632885b49017202c67243bd90160ef25b6c80b16d92dfe4058b7e9e63202cb5140e79016039a1e1c80b07852bde4058af695b3202c56c47ab90161eaa5abc80b16ad1bee40586fa9df7202ca0c49df9016277a4eec80b13b936ce4058db280e7202c03943ad90160eb2206c80b081917e640585f88ceb202c33a4b2790162c9a49ec80b127932764058c9c8cf3202c33c4b1790162c5a771c80b213509de405827695ab202c56a4ee1901655023f5c80b0fd53b76405930c9cd3202c7344ed19016572a75fc80b241d3af6405913a9d77202cb5a479b90161e6a5d9c80b17653ace405953c9d63202cabc4eab9016542a753c80b1fe13a7e40592b88c53202c3144e9990164bda74ac80b23011c4e40587129d13202c8834e8190163ef273dc80b21bd398640590929cb7202c7d248cb9016232a729c80b1ef139064058f728b6b202c2da401f9016007a71bd20d26b62f02717c14f2dbd389eaf68aa49bf72a548d68a9696d7053c5b54ddf8ab655726e5cdcb1da209a47874dcb850209c47584cfb84ba35d2636c125089d2bb6576950498d33cb41428dde84b7094cb27825a86ef0ddc1b48a8898cf3f0c1294c659602002c50849ff99f642a465c49039bf6240c6f549fb85263f324fac9f51b960a1476c49f5850227d24fbc28329be2c524fac27f1bed07de4fa81f713ee11fc2448c6893ef27fc4fac9fb13ea121c24589f693eb27ec4fa849f18c907de63681f7092a319a710c0371fa900c60188e928cff19fc364431b9cbe39fc18d8ea0921b002c48643558eaa075c0ed839902f20d526e1c94b19c3002c478443b83b2075421d8dc30d910a7614e8ce10d911bd640586450be646042da86f50f29387e2cc93fe8097012ca974e158a6e4f026dac80b03b24cca28fc50102d60e1c28f81869b1b21acae24c85a4b2411c4174afd871a48324ccc25f04a5253e16d914a91eb0e0c3d787550d89202e47a800b129d067e0cf87ee8f7b5aac364474187de363219ec2811d790a8664282a10d910a8e6da8efb04e23cca148c29123b9094e15189990d9108c6118838b291d08c657e838d15dd074e27f8230839f20848c3414b839e074c19e404b8096052c011880f02de1ef440582b1068a0cf43a082529bfb0c6472f4a398a0201ac24d95b110e621ac8bd909f232e4c0a10dc4f50aa2161c43d882710de203c1c4816f2cd60e9c10d91b2872b1dcc1ca82b120b11b263648a389bab05ac5dd4dc98a6e435a6e3d41b1efe434a6e2c4890a0259ec8e74db9ab92468446786fd213e4d1c8064db584ca09ec7894dab9b563b641388eb49b5709a41408f129b33088c5104a9f9866002c54f4d6f80162a6a4c6cbbf17a9261e4c3802711ed24264c6800b12113586005802717a134de1ba836914cd34be05c841d076d25d64ba8d9a98f3350c6e582251be5236646c826518f109d66978275050239e2697ce5304f6396a68dc2851e65237601888dc9a1b09bc7794905920a29e2452c09d114934168eb844f0de2188c982432fa8624074670432d865e0cb258ad7031b690a0e72f8e9d050636fa482c39714151f9e16b8d2e833f3e6c3f3819f120a2c52400c18d25464e1a1ffc48f0c160ffa391c7231001200e401938699cb15b498e4637a66218da00bc0170012031c21d4cdf8a0e449a4a0d5d51222250265ecd371a3612bc6634c1180ce48aa5edd043216900ae289802a900705ac3f8909f03010b2e100948710060b2a5cad02727592e2e39d87012c7a48325bfc543230217d44ef4b7382a234125b6c6731ee6426caff4b5996b2) (ReplayFast.packedGroup 6 0x526b4c80a51a560524005802718ae07f40ab837906f62e2406081e7146e55f47b087891ebe258c14a8f3483fb1a5c34c8d45187d05260528d2b02921a5c6a288908293055c0528d2b2d3205245618a8b05b615540fe80e325ca106469a908d0bea2a6435a849906d619147958f57146a198417441fd9a561ae42cf8ab28293055c0528d2b2d3205240ea8449065a2a0c0fe86b914fe167e2438f5883fb5a645418d2b01c64b9420c8747211a4b840fe8a7b01821264346953e865b055c052859f065a34aa224c4490b3f5a64538451581824002224c7731a560cb4224886f20c624fc3d144498a9e14d42c1952714f6121c8468a7e865b1404897859e82af029469596990292055c5608acf15120cb42b58abb0d360e347b7886f20c6305c3d1432dad3205240ab8a89065a2db4060432dad3205240528157159e34ac34d8ac103aa07f46fc832d050a09bc7af8fef1e290cb65678a89071a1a6c7a282db1e6a0a5417491b514663024243880915960e7415dc3592bd507f635c92e1103234d48da83df0d1a19d20a4d699029207f2116c2db1e4905262b7822d15da052465a803f04760aba116c0a51a561454170864f0016052422485d5045a0abc05f832d0f4e29b2116c1490892175432c856f014a34ac28a82e10c9e002c53c86f50f2a2e4c1168a6905761544537940503f20d74a958a748577434436e8d25131908b6843908d1d9229bc53681f9090e419c1168f0d05763bb237ac00b0dfa1c743948a7514de1cec7aa44498ade07543cb87931aba0a8c2248679898a02e405f8ebe8c9f334c28acbd1004e299a196cd3509be106484693bf03aa02e428a893d065a1f6228ac56f03aa038c97284191a6a4efc7c486f509be2dfc4c844498a8e15bc3c68450829305240fec68901822bc47f941498ade32ea06dc499090e2a3a052c0a501b60bb434080c1025e07f406d82ed041e3f5c22481490fb106d677181b48893036c06082ed041e029409783bb080907f612286f081b7029409a867d089207f4097844f15e23f747b9910301b507f609a844903aa19f469780a501be130c3278fdd10aa14542a581fd13b9145609a867d0ade1452327c1350cfa15bc70a85158f320ccc4df44c38ade3dcc0fc8e152a0511262b7867d05de3dcc2278e15294e1e621f1c00b004e0dec62a414d817206549c841359b5e130a06fc03f007204ba06dc07d0fb1029606d80df0d0206240528135024237aa09ac0db01be1a040c480a50892407405280df0886112433686810baa15bc29b80e303d63fec02181350dca1b840a640df814a15ac06f83e30232048422782a11ee61f647d295b487c7037c052856b07c611147b987d905de585a1f1c0df089e046c3768fa511b1055e005802718a9037e052856b041e1f645a480db01be07541078047003e19e47eb40a5814a055c00381eb07c60bb411c80c108365a0415043e3814a055c00381eb1ee607e422785cf02361bc20f5c5d503f21a020abc0a501c6036c06f81d5003e24f41f18043008e00e4764841b041e113c0c4867d03d6055c3728121029b05347c387ac829b104c0a6800b0a2a0dc454b45158016368c1b88c090d462b3a0a6c413029a29fc53d8a8b0d46368a0abc1d501be24f406d801f008e083c0ab844e83d71b84157415781b6062415740a5814a0bbc0ab82430dd5055e06d80df03aa055c0f686f882af02941778cb7014a055c28a81eb05de038c0ea86bd0de209dcb4481b30f7d14561778d0482af036c06f864f0c9a2642052c2ef014a0d740ab44c396da299a0abc0db0d0206240ab40a581b61a040c482ef014a055e9b782ae814b19f406d80df03aa07b400f878b014a40cc223811926f6055c261938f0a29055e0ab902e9bbf2a1c5448ddf151540ce06d8681031240723c5c3370f1647d2817c5930a29407617782aea0370cdcacb91f4814b037c05280db0d0219b458e82ef2036264422082aea037036c340866d163a0bbc6f5c449055d26462bf93b107c7075400f893d1bd50296177866d0baa07542a380a5211a18bc4c883db1cc21af437740a59d92151c177868103aa029436f8fbd0c2e31dc1f18ebf0172036c09740a58d02175405241fd86ae0e72052cec90a96151c17781fd0172036c05294210ddd3b262a38537007e37ae023844c83fb07540fe86f98cf2007a196c1d51d120cb48fa467986620c9c8fa43e38cf20f8c37c4b6d86e229da295d0c50d2509ae7838deb04d63b220d3c52b034d2d0639d84ff16811b265b686c884c309849904aed84c22bb2633c26118cd1a36130868c914b09844524b5196a21b22405c80b0d910ef61de86c89a0b0984682432f84c20cba00bc0170d9140669ab86c8a01f582c364472b8e561b22806d37d0d913cc679886c8924b2494364423984721b220a4c1490d91148e29186c88ecb1d94364486190c21b223e6c7cd0d91402e130929083e707cc3645001ac921b223d8c2610f6123f613088fc90ef21dc3644ca7994e1b227ffc261227d2e7e5cf86c89ff70984a504af595ea1b227fcc26120310a9e15386c88f7f1efc36443ad875a1b221ebc3d70d910a7e14f86c88bf317e436446758cea1b22234c4690d912c9e59386c8885310a436445e78bce1b22310c6210d91232646486c89fe74ed4364409984c202627f8c261245932d61308cb4995b)) (q (ReplayFast.packedGroup 6 0xde44d444d989660de453e849114f512ce61c8491185911de0af8a4913922e1c5c18b810dfe053c2488e3e856326dc0cc92270a6a4974b4084708333476c0d4815f16fa1cc45c6819903ca393a0ccc9471491006600c8567002503de1bc8ade80bf06648774019803206a4b0781c323f6078c5be805f1816317c4f68b0b186e2a1c2af83970156020e0a7880080bf020c0d481c323f6078c5be801900be583c158847701ee004c2ca82fb8a6a35aa07bc1c303c62df4158809d2a4a575c80395872a420f2c064870109b20a2c07b8b01096629f207bc0f705f513662e38b9d146e1cc4199886c88ef0bac23b809d2bae561c1538731171a2e7223bc5cb275e1a6423b8da9020e380223bc1012d3d0ac64f889ef137226a41cb814f2c75020e0e18f7119b6137c2ca405f80be1b8c4ee8013013a14d440d405f8032583c02f808305620274a92852318e21362158c2b108ee11c2158c4df0386165207bcb77092229ec4f18b4b185d03266168c39243627bc59d8af32491020e4f989fc80bf00640d480c900be3dc47de8cdb07c24a3c4a089ef06f626a202fc05f019200640d481d901ee1e8c01c82b101063e544ed40839f1e020c1d747a3819200640d4960f128227944f889ef137226a42ba8773031a0ac44f695af119a109c30fd1db13ad0ac60e191fa81ef18bc12281e701ee08664a089c906f227ba07bca7d14f626a407b967c80bf027402f41a98432207c04e81a90562017e074805f1375184e005810489b3206c23bc535002506a60d48219013a159c20c8429031246d2158c7a305da136415891db043207644f584771f76489c29b861f03b2184c4f5907d03520a94376865113221bec005842d154a0db452649eb8cfe256456c86ec88ef41f40d48219103e583c4f591690a6a518c23b86392c6632041524477a8fe002c806828f03ce10b445f847693d7086426f89bba4ba5a023d1c2191ee2336c26f87a3024216523d1c219013a3de226cc219013a13647d281890dcd136617684d9051e1bc226cc2ed0352403410c4105820a2a4225ac00b09690ac64dd82188353086440f8ffd0352143c1ec95c3008246fcb4d95370232078a0d4c21903520ac410c809d103e10648379676856304640608fa52c0906a610c881f04ba0274803811b16360ee410c881f013a401c08c81e323fa47ec12e960f28fe0344158854f035111de00595ef157506a60058bbd02d60c3c0d48c0b15462a5455c87ef0a0a0ed47cd8e8d0f1212c2158c219103e02748038119118d086610c8f71284211ca10cd60f1752583c40f947f15da0f641e98ac3001615d415882190e76476c4ee86971e02233446788d31f361fd41d18a1d18ca285441789e28433583c40f947f04322efa1d1c16b0a0e136486342b1a5ca2e7c35d421993ba1a5c913853515da0f644f591db133a307c8fd875b07c22b0c40f960f0af21afc0e182b106b618b477783a308ee0a3c12e82188563002c1588b0f159e28d455e816b05a6222c9c08f172932295a158c4ef09be13b4272806300162bf4b1287730f46234c3fa82d3144e28ac5028a25076a4fe41588ee895fb0e8478e49eb95da0f6440f960f05da0a2c14482eb1b9a195449b83a108e61aec8ed80051c520f2c4f54af780162e6252ac1e90549245e00590fb14aa245c6dc95ee95db19542384acb80d612441da925b1b3512d625a8a2a9587583c8ca89dd09be2a66355870c903f207c4dbd19509be4974b4084710a8e3dc44ac481fa9d6583c56191fb15da26dc0d98acb174224dc005837115320bac40f4a99810e17846c749b795da2b0c91385350a72476c4ce851129d6002cb0784731f1a11c434b84ef09da0f4c0df8383153226dc4eb8773094613ec94a836d134a0d644d14a99a2ee002c57e8aa7157a2b2454c888b2d4a124457b8a5695fb1dcc16c922895db2b0c913853523b6267428894eb0016583c56789b515762a941c68aed1f1a11c454b962909da01ac7da849122ee295457bcd9106ba021a576c99d154a47eca7589b523b606cc5658a972c5201ac2488c189597489c29a91db133a4b5c31583d9254a54847d288c916852b0e4c694eb15fe2f9c8cc960f175122fe45f8bf4820b37ec54c40f781ee041251bcb2f09222cc24fed431065e032c020858c93e7192c2e4869293d73d0479e8d8f13e6379a4f4cddf1501277623a847309be4c8a4e3c689089d092e12589c684fb36fc74e827d1cf926462f58ce492c7448c8168afc922311e47a44891871a46b2404cd3702d11f8e5d8802714b51efe7f2812e8f4f1e9c5f680808f4f014c5f242199d8608647a1478b87ca02123a3c57f1ec9086677382191bcd1be65f589d7092a11fc63540ff87262f6207bc0ff01ed04166d6810902091bd636f8af68dbb0af47544325864a397a34cce771b7603e4702468d8d1a27a424b8c0c8d1b125424989ea8cc31afc24984871ade3ae42438c308c9f002c54a46038cd62d5a2cfc40d1d79112620b89fd0cb21f8a0b4c169148d03de4888dad01ee37721efc5cf1faa3f4c150432d865a3c6c1328efc865b09ec77941fd9d7e180c00f41b794fe0b6c5564157926a0e9a0a6cf6917a101de03b8a70829302940a4815701c6106469a93bf211a13bc1ef87470d6a0534322864d132214e42b581b70fb2113c06081270545055e0a480a50d71) (q (ReplayFast.packedGroup 6 0xb8e15480510016004c99c82e3154a1dcc1b682d9233a297c52642e38016014406a82a926720b8c54b877306da0b648ce8a4b06b22972171c01300a203540d483c885530aa406a80510016004c171839514d6141c39d8051035203540058013079223ec54b8a910ad245ac5259353071a0b6464e91091f6d0f2607a806b0922366c04396dd048e09041d1c2af05350e560058c0b15722a8c3279583209d0b8e06a805100260b8c1ca8ab91596193a1cad19900a10b8e028800b0026466455142a993022634b89805081ab014400580d5072a0aa41719199155d0b8e154839501aa0b8c02842a980a203d495381c30f3a24dc15442e38ee6002c1b68a4f06b20d745308a2905c646721cac05101aa1dcc16c8e3c81ab4a9c8c280510016004c5528395156211fc06a83a3071a3d021d1c1b30852386206ac00b156203d406a8c06872b4614028838d0552384460342a98026143c1ec805101ea435c29a8f8d2d364b5c0d492a7230a06cc6028eff1bce1b8c370826f2bd63fa4952410586b61782028c00b020a014499c89b506da268c1ac835d134a24844d0417d876a2442082c0512672002c53b80510a4e002c50580510a4e476c2889169020a06a429a93bf28c61e74a3f800b02fa0db41b88a5105da0d7410683a1055105f60b5805127020e540058a4700160d6452c41058f3a149ca3f933923b6004c082817d04d61dcc005838f15362a3c5548371076a0e541768a61183e3c941ad82d314510e3e06c86a31b8d09ae0058aa5156217a412dc0d9054905f63ce85112672476c005801316da18ac17687650dde19bc35e85f519ae1792082c5272672002c603836d140e0d64504835d12422812028c01300a205f48ed826b177a164c0e094eb0a721654271969520d606e41c1825b0746002cb1487730f3a0e3c0828b5507570ed4554425baba64adc96783c90b36096a1d1c1c11d1d0e3e00588bf17d509ae8ed879d0016004c8c88569230a560c6328a1b11ce278c4598be30a0e1cec7a4936908f2281c509935303523274783947f12b21e5413295cc82fb002c00989ad1366235c39d817d136a15a48c289ab23b6275cac19369076a268c9a98633135e06a464e89590f2a032c199826a82fb224430f4051977e1cec1c7951f115e54742ff816b0fb64fac0be80672d8e0b348ed88850aea002c37786971e02233c46987f507464fe486383d3075601441f68191271623e43db8a90854b25749fc40f9906203e4419417d82d60e3ca8f962081e750c415240c383fe019c15340138d32004c06189d080271ffc09a80c31742004c5d4899d0ffe11a40e08bbd02d61a042b380c1236a002c0798c0b02fa2aba079c013133a1ffc23481c1177a0e3c4cd800b110a245c0f380f31465030e061938e879f01ac61140c38186206c4ea82cd237e1ffc00983cf181234cc6c585e8879f0f3c061881b13aa0b348df80130f060dc41bd8a7f1b162a2a3c1c37106f629ea37fcc2300162a3a1e7c3cf23b6030c40d89d5237e26743ff80f50d020bac37380870c86402423b8c090bd212142148d46879f159c8ed80c3103627548df899d0ffe004c07a86e1079e2b4437f82eb010e190c48a46ff8836476c20e82590dfe201463346ff883a03d44d88daa879f1b84228844b008231f41e744b581ae2f32214c0d71811101669986ff15150ce60ae833882172ee45da910d176d030e25a80c305d63e2c00985091249030e202899d0ffe004c25a8681100210a4061881b059a029c0d580d10ace15e48ed9169237e136c321810b0f9e211440f86e71f3e224c87f87830041224e35e8893122b11dc6cd8c09090a17a240fc99d0ffe46fc32191db0ace1b8c71d900913b2112c23b84151812492c2f4481b802612d48ed8924900349d49cd4429a37e12d42148681089e476c3ec44298852106c3408b9f1331190e07a8643001625923d3ca7f090a29ea3d1c00b06f60dd45c740f7801603da327c64f18551cc620c85670f4d1bfe0058379172117a654b800b185910169c7826d81ea070a009d38f0d32070c4ce898d0bd2004c005856721ae583c3ff826d152e302424280d705b25604739869702de557c532426d8bd2004c00587ff0d7e10141b8808d119209b458b8a588bd31a6457f413ba4fe1192009c013133a2a1c009899d0275004e37f80130ffe36ba009c731133a476c37f82cf0d32159c86b960f0ffe1a0400985e9185a31145fd80d70766165c70a8bf28bd343b45e68bc910a6035c2428bfb07aa21141d985e908bd1cc634c89d08dff1a642b390d72c1e2fe2032c065003d1a668ed856721ae12d410787d913351016005899d080a29d2309c129010d101625a91db0ace435c3098405010d184e0058a210d02476c2b390d72c1e002c4ce87ff17de01bc3068d9b1b3e402423b84a1136a121460444b58ffe04d2079c99d01e62efcb4c89630016267434c40f3933a1ffc5de838f0c2612d41b880f2896b0e3c0058a311b7212d2079c6810182159c8da899d177a05ac3b9800b110a03cc5574613977a05ac0058d17038628c44d981e323860b8c48a86128d3328c48cc89a089b30fbc1fa8d7104d2358a23bcda50f123682158cc3b092230ba0ccc9b723b606a40cc8511133a057c15884ed07b245dc23b81e509b1172e1bc8a808b8f29f41bc8c3889b30f6472384d913de) (ReplayFast.packedGroup 6 0x7ae0b4816386f2299a0b0d0d70a6e03d482a866523b64af435486a50386408c2a791850016058452c88f114de42743898ba682c3002c37e890f14ca2aec389816f24fa2e9a084c0130e9215940aa85f11b861032080c6510dd102d611f82f2811f049c17a402d886229aa014c02904760a4c75285430a66529c3cc8134805308ec016808f094a12ac05a8163005102d62a185330bb22452014c23b005a00a4047cf7f052900b611d84a500021f64198833300520a545a78cf7005a249400584a504de323c64384af179d00b625280010fb212941378c8f190e32642578a6e805314cc25280010fb2150c2a084530f32063c014895d0f1224945354029894a25940168a6e8003000411d85168003082c0008f730482090c9a4400188960ccc1058047051e129495b81d50a8214cc0f3800103d6406411c96e9011e1e246918aff021204041468de1195d0006105844b03ce0ccc14784a5256e075400083d101825ba4014808f9a3e2bfc084810118fe3784655402980521e2469140298d9e270a000c44b03ce0ccc1938161051e129410592b7084a258c3c48001197234046468cf900522d740ce8cf7011e02d4675831c8003112c199816112c60a3c3c4820b03ce129495b81d50952000464a8b5d0cea33dc1568c970bd617dc6498c8b0d9a0874307444b8416011c27284db1fae4d9c22545c193ae2d1416e8c4a82c3082c02381608a2f082c25292b70a82139429984db0b8227ec228428f851e082c02384e509b63b2c4a28410851f082c25292b70a860a3c1218f730a2e063e0c78a76851f082c27284db051e3dcc225c24108210a3e1058047094a4adc9a4824111f20a3c0f586f0851f082c25292b70a86145c9a488f904823f5c98a8ac7051e33fc68e80010d9e324c1e88d26851f129410592b70482011c563844b273623e40ea854509561b2c1e8828f2722007c03a91bf03951b3600086d119211b2e36586cd0da2347a365ccfd0d96340247cc4a5256e1504272853309b6170414984508897129427284db1996333c36886cb19921704668440f89ca136cace42ab83864e340e2420b92220cc4105428d8f12320a105c9110666139426d840b081e0a3410582ab19ee340c0ea8de111f1103e105844b09ca136c75b8293081e0494065428d8416112c14689ff122e260406549178a86129429982990f3234043c489169303075425584e509b6102c2048fbd13210a3610582ab19ee099414642ab88965152146c20b03aa0a344c08de119ee0aac658499180ea3aaa4c0c4e509b6102a105c4e509b6082c20549639932000468149179576002c627420b9222082c4bc8963130227fc48b8001193126062528a6e92c724441058979094a24941b7891793fe000448b420b8896150c25285330f32258c005892512ca1e246278c390416245a4b2cc95033a33024b1c44b0a8614cc3cc84a5197a2fac55d8d3112bb257421887891a3125763c48c98922f321c2578c8e9223244448b4925998a067464c491789b61394207933d122e150c2998b690f2a24924a3c2d7137924965b495eb094a326c65e8cc7033a2a0248bc03f09ca136c4889367081d24563cb96609223139426d9689081123e61558cae88971504272853309b6112c226840b08123ef414c48e584d2322246bc493093e26b2402c8051a1923064028dd88ea3339c674854c86531e343a8430d86520c3245fcd6504d235d2402c27904ca373a2d7c5af0d691b1e36586c7100922566ce82711ae9224e72b82811d25019627484e509560192448c89104e20a0475748919e1609a476648859abe09c46b3483d9bda09bc78541f783ee3332411c5d5008607e240fd6ff1cde36f41348ea51cb1206e40d8dd3050a3c3a40dc27104de37c2402cdf504fe3b5a400c9f51fd636aa3ffc6910c922e4c2e886c28feb01bc23b47b78b921bba26ec56909ba465212bc2711bed033e7b88fcd019e095a3d5cba714911e0e1348efe8e9f0624002961e8e57346c6f146fb9a9e09a46a646f78d46371234cc49111c9067e0c6819f270d020e05780828ccf0e24333464f8a0222549e344b78aaa12da319ce9d0502397a30fc01301950b8e60085470d5a4c445218b4d05c51476b069069230d0f061dd908702ca0f0438a841b0b69061e8ed810481ab0e9c40e8821104a418c84f9083030e132c26b87a10a3a161c03b83a7103a418c410909f030e135c30f863323b603546954633874e20748318821213e061c26b91e88c3f084c04380f500a247a4695418780ce05fc0a38213030e132427d920b0c3e18cc327808701ea0144695464fa3b6035455b46338a0213ec0058abf156a455c560461f899247a21d5c00b07561bfa2f2c2ed0e55167e286859e8bc34e9414e40ff870a03fa1bbc37506ed164e0b787e488d3156c460443383b22642214c7791b862ecca0e86f716250fb63bc8ae9257a1d245b343c98aca2f8a1cac59d0df506f624181bc81431d3c0504055849a0152171c7ab1df5044e2f989e081fb0ed441e88530866330a07cc47f076a03e408180fd18822132082c2e30552144406a805100260e541e4800b07da1bfc23f86a301ae0e34b3d82270f9e1d14089810514b90fb607a800b00d6208c6c58aa914c20ed43a6835b22ee021c6cb43c985b201421cac05105c60354005801315360b640058d8b1519)))) (q (q (ReplayFast.packedGroup 6 0x8620b3c17d125a059a02dc46d013a016a086d2270aca05f44968055027656642d58537257a144408986950ace153c05886fd01fa029c01f8afb018e024c6268cef06b61adc0869027032e57ac53d8a8515122a0457f8a7d0cbe4bb20cbc00b12620794613410d925617040a7810d09f621743e28aff05ba252209dc17d244e14dc09d92bc830b201c0d881c282fb489c0b0c0fd0a6e065c95e40b78f562e9c5c3916516dd02c68ed851101fa3e2c99c868b0162015405b81c129d63eb429b92bd1aa2387c39a8145866604ee0c285e0816f144407e8f8b26721a2c05880551b86058409d91690a6a14dc29c93bf257a1ac4357871302be0e6c2f0959702fa0a8401f89bf016e007c753814482fb1784591906f284204bc1208b508277058409d907700ad04ee09d800b0a2203f47c593390d1602c402a86fd257a354470f873502fa31945848b0317c6219420b847d029e13ec90b8e45014e0cdc079417d82c20e0c2888f8b00aa1bf40db817d194a2faa0dbc0fd051d05f6005816107060ffa09dc161070604ea0b0c51101fa3e2c99c868b0162015434a88070f020ccc2f0413b8a2203f47c593390d1602c402a86fd0e9247ec8b485370a9e4af41f6869702c204ec6328a1902fa287209dce1f1aa21a5c345874902d629ac0db8ab7155a04ec27d93d707a61fbc7cd84b107660bf4204812308660a820dbc17d1812389c9a2417d8cbe3ccc7ab847d036d05868bb817d04d605840f581bd045a2a820f5c1b71e4906f60de83d51fb204ea0dec92f152505860b093f90fe6212c0de83ab054a521c54941bd98b22a820beca1318ca283c50c8a1d2bca2f8a084c35b073502c62888f8b01fa02c499c868a816324b402a80fd0a22476c8fd91690242070429a85370d2a4af405892411aa2387c83b8734816314448b485370d2a0e0c95e91fb0382049c09491db059a3e2c02a86fd1b8603f4058817d066608ec08481678f5657ac0b18a888213002c15681bd1b3604240b5828d17c504260058bc90016459c0378b3481631d248ed85111f1645dc8b48537257a1a5c34a83830a6647ec0e080fd0afa279c2fa86b109e2059c0588109001606f4156410982120c741d283d5060e2ab20bed1fb024e094c328876b070614440e0812923b63e2c389817d26360d7c1a3815f03d638b43d541eb80160ab40de8975164106f6005828d17d6123c612417d93ea0ba2058c05501fa354470f873506661dac34b85111f161bf4058800b02fa2adc3078aa115263074556417d801605f45138a8d037a2a6a0bec00b03d605f455481bd145507ae00585e9144a197c49c417d876a330c429885910ae211442188c525924a3460440b18a223e2c07e80b114f629f45448a851502579453f40b181fa14447c580b1186a2adc59c8b1f185102c62888f8b02fa2fac5988c211862053c058417d86de053c0be86ff17ba2cca0bed1e5179101562888595244e14dc95e869704721a541c190292076159429a8dc300aa144407e907b1f161a2c0be87490252048409381c1059618940f5924104a64adcabf82fd07a60e941f682ad081a2fdc5f5440d87fe2f8c581886508fa3d1a1ffce851a2a30f21f6ca0d14fa2a1453f816b082e036423e9280874b0c1c09dc00b14322a84556816b27ae036420b813a8663212c2324307801610b45088dd515350b2e83e82cb060e0c76005842d15190c1e005830714662a94b148ac700de123c6c84307801611dc037842d144d0b2e1658a7b15121fd451142cb855a0a3459a8c250fea313a146ce8518ca278c1ff8ad28473144411c828c855b2c24147ce85156d08e66e1902900aa144407e907b1f161a2c0be828f053a0a841d285cf04725a5483b8edc851f40a42f58dc30a2203f483d8f8b0d1605f414781eb07490a3e28880fd20f63e2c3458b2482fb090c124861b0c4e03cc14e93a31b650156814907b1b8603f4288828f00aa0d74121861b0c4e0d6c6d981851d3e424418380150d7605f20c2c6510c8a0a7202ac28f00aa40a40c280fd257a3f7c7fa83a5052b166c2f0428fa05203f4111c24905ed082e321892280ab40a407e863105ee03f481486250c32370c6d981eb0a2241ec8df868b00aa0a820f5cfa90d760274813405581fa40a46e186310c4a3b7417b86191b660e0c8ed851120f646fc345857d27460a744e78239007e55fc000835900aa570c0f5800b13f229dc5378a6b14e6197c68441eb97a62bfc5908bcb172e2f3425a82ca82fb0a747c5868a82c3002c4b588b301b20eaa07ec1610016144407e8dc302d20fb44a940fd81fa0d6457f874903d50586288816104460fb4544820b02f9088e99c890e841703f43a4851107da0d644da81eb8a4e58fc913417d9b860fb4af541618f0a03f43a48511134e149c8b485372b9e0d64af581ea821329fc53e8a8102fa29ea07ec0132c1e0584084820b0016088c2af8a6d14de29a45358485082e4b0c42280fc8447082c00581610212004cb079339152e302455296292bd60d641ae8a650c8620ea105c20b03d6004c0b081092c1e0d641ae8643052a0a3c1b78bfd04462dac32e4295982629f2147ca7f12862a044188a7a851b236c95e4239ab1a2404814420ba6722f5a0b0c0f5230a199486b905523b61bf429b92bd0d521a940e1902302c2082c0f58bb71a0e313a105c08d0e25) (ReplayFast.packedGroup 6 0x3a72048ceb51c6a3c1c78985890b7e18fc334401b9a261622007c01b0d12094c007900280371a2419a8792801f1a24129801b001e0bf43c9400f81d2024400d80130d1224b400782530176030414e82f701da0d6c0e1820502a61a2400982530182344414e41538706004c69586b905ee057c0a982470492582434541538016196c4e885bb02a503a6048801b0d1224b412980c1073a08140e140918d12094c060821b003624b40098d2b207a470c35c83a104621a2c2be8f4480372bd4007868904a602ec06084250f0a024400d80ed039605ca00dc68904a603043c284250176003c048829d003625bc0a081cb27760e7417b83571ac2205c3d54091838e03a41d082311cd639547418e030c8202440e846918ed61e4a345ca7514f229a45a38afe8d0f24344c746679e2209bc6f9465d8c4e18c631883f11af209946c246578c4e18c41f78f2f04ca3c42318cf2504ca3c1a313cf2b04ca3c32312c38113820a8a30dc5472509183e0058a8c81e346fc4ec899d25c203c2302c855019610ec1ba879b02d117de34887b70d2517a62548cd903b2192c2da45e78cfa19fc01f80cd012a52140658ea503aa19dc000862f26f601f4a26891b0c220f6c74a45e384d2339a2e0cecf04d23c322d9cdab0bf627d20b1c03d2bd6058a229c2ef024a3adc7b98412845b0dec11643df83b211bc1d783e11b6905561ae82f0816b094c1ef82a103aa08fc17880b51d760d641ce81551bca149c22940b584a602d4150425784ae3c4c1428dd684af09bc12b45ab81b23e122cdc497092a30322c6c47b1ada4d922bec00b0b75098e73a8e5f04c639f22b5c12505e1150e1208b3e820723b45298103120514be7258e4d0d8239220b1c16317ad07d611d81f48a2f301c6998105189e5c2c544410182020a82264c87d288902c613f80b087030e0439544c5907a0a141388dd0898725843c944bf92ea04a473144b18ae6571c20b852e88cb32fc229cd6112bd112e3548ee0886b10d46cd8f3907e63cfa21ac4351b120fd479d443587e21d02219c7150e4a16d2218c2791a8110b613d82851a75013640288c08047008c026442984be1aec9bf42739ae209cc69e43ff81ae1bda170d46506b63f5a10dc00f279205ca0bbc24705e104e640a87c502ee29ac2a98a6714f21d1419d895f11de23cc3d58139131a086c21641398e8a13fc8958605283e451433385b910de418c3d081390f49086e53382e114de0d7410d8a2085c3455c0a3948882ef05dc53784f514f21d1419d895f05c23dbc9de886f14ee418c49d87a085c305dc2068a6e82ef299c53c87450676257c21489a702ee29cc2168b590a02052433382cd05c21a241ff41778852269c53c87450676257c0bb842c885315ac5338a790676257c173842914ea13fc91c860514ee4514494867d0dfa4c92214ca790e8a0cec4af8429085b419453b442994ce0b9c38d8709125110365398a672d523dba1ffc0c101e50b9e539849f14ce0b9c1c283ff099213fc27a898d14de103440e882520c6420c933952714f2271453b440d874e299a1ffca67070a16ca1e0c177134e004c2b584e10a1a142c53483c12cae10a48e443c194ea29c451c8a7882ef004c53888f1078229a473491c702ee29e44c684df0e7631bc5058d3524c629b20bbc87711e239a400991c7131a19f42b58b5310121ca48819089097e31bc5788e89141605dc0a484c50ee90fb617686f08783142c1e083bb0c2a56b21d5cbe114cd0e9650b849318c907f626f81fc8403080452d438f817a29521c0c27904f637da1bfcc3700162a8a1bbc7a306ee1eaa19cc9bf05410cde1f98f52863b1e4c3648794861302ac2b0868729ce0ed421a43078016306c61341db83b6002400d833885fb46fc2c691db25950b2e1c1965b0d890ab60ea81d905390a961e99394851f191473d428d872e0e3a135c7cb0f4902b65b28e40815302a4056423982d222f41bb422d9512219c53e8a8b150e157caa34219807e402a0f5c481091a2fa20f2c885050209a46bb41bd9c0e03ec6df41b7965a2a7a0d8cc4713e211fc61d40ad935202b453e41979d9e09fc6f741858072021c03f850f166d05561cf815482fb151ca318e6082cf09741cf8cbf0f063b0a0b0c5130ede550c3894155997e37920a2c5350cad04ee4c68a210c1a29a2089c27f1935043601f84c282133dcc22740fd8aa22dca05bcc75296d02c676a8ea9043e35a202dc595024e032a02bc097019901561378e748057016c05880550dfa370c07e82f70056015c95e86af0d621c4c1ad810d021202da086c0551b861d242b281550e223a62084c02b00b602c407e82f700aa0d6c11d8dc300ae4af435786b10e260c244b4402ba67203f428880b100b60bdc02b92bd1aa2387c34a82f500aa1d242be8113021204340d8802b0a66159c2b2816109e2279c39a81371f52079c67982528213042417b411383c60d7439a405786ba015a086c51100aa03f43a4857d0d2a4af40d881ad1c3e0dfc2f1402b8162070c02d80fd05ee01546e1857d0c620d744038057030a06b495e8e1f1aa20e0439a802b0aca3a0202dc05502fa489c29b92bd028a489c29b92bd02fa015409d805b1b6e554c2f380050d75016e288874900aa04ec76592270aca05f44968537257a044c34a8533016203f42be810d05423ea402d81670016)) (q (ReplayFast.packedGroup 6 0x1dcb0791a5125a29cc52c8659093a456a0abc2d90016126c7f3887b104e461c8d28a58818701cc00e800b14ee07ac213919100ee030c536898b14e642fc4c982db0e7a21d452c889d0e95030e00e81eb0016109c0398a77232201dc281848107aa481c4378873101e2114435917b018629cc30391d125ba4d82061c855234a24d45358a59058e2f0200ec073084e030c4e88bd714ce009c03b802b038253ac8d2907b131a078c9c78bcd172e1bf45be801d1795030e03980c3084d017602e8a7e81872f5c533802700ee00ac8d2907b131a2e5c37e8229270a2f4c3e2860711764bca039c42700e6030c57f8077005626340f9822917a640845cb83990eaa4ad40ab422980d6299c01580132c1e2f2c5e680ab1066318a0f9c07300ee030c57f842703e6002c015898d05b201ac1148a73093a22dc26b84d3219a451c41a4229ac1e29b462d955e83e7002c0618aff084e296449a82d915ad055e035849d0c0e0b7436d88a11136407c41c886b04522b6c5be8565232d04ee24e956c818701cc213807701861e14a758bcd0ae6299c015898d03825a5c4c18b7d0f662e5c0a7816f0e7a0f9a061c02b131a070400580c300265a5c4c18a6b181e296439e962c818753ac0058a6d005626340e08a7301865bcc5e38a58818753ac0058a6d0056263434b94f32d3229aa039c427004e13f42aa807314ce29cc0f585830c0e21cc43a886b113a45d452c955f0d2e253a039c02714ce030c3a981eb06d6002c2c0813b0f6a151c03989a70a3a29640e596f280e7002c2cc8785011a0db43d583710aaa109c28185e505da128463b8a6b079a29b415d85a110de21cc3ef8845213e36643ea861700e60ae416483c28277002c21381eb06d6030c2cc836d0f560dc42aa83830732296439e851d134e17942508a6b079a12342d0962d19da21bc4398a6f0bfe203c435909f178223840ff85fc81871e1421381eb06d60234005836d0f560dc42aa875b02ae0e0c1cc8a59081a269c2508a6b091a1684676886f10e617fc09d880f213e030a0abc785084e07ac1b5808d00160db43d583710aaa12dc536945f10de21ec4228827057610344d382ed094207cc5358e610faa4a1415c8156896f1e14046800b06da1eac1b8840d134e179407183b0881b002c2aa851d14b253f494280d11cc2227c4648d9886d70dc400586970d5a0aee2aa842714da12041ea945f10de211495791ff14d6035c25089a683d7002c21381eb131a0dac15d85e306ba366428d855514da19a424091b714b10aee0058a73131a00ac1b5880d057607ac3c2800b084e0b6c34384fd27de21d444e83712bd629b4206869d132e18dc6cc8a6b0cb214521b5c2bb131a07ac2138af9096e00ac57c86790d2e0b34005837100ee29cc174855506d6366233cc0e3257a151c23944b7896e26340f5878500163cacaf5835d0cf112de4c684270056002cb3280768577263425b81eb0f0a0aea25bc98d005607ac2138ba1001601dc25b8a5883d707ac343c98d0a3700ac03b440d8d3a12043f3836b112e146c4228b1083d726340058427081a178c53b866910aa2714b3c835d14b22a740f591b71b3110360058be7138a5cb4537840d14b119e64a38d988cd30d642f146418dfa3cda213cbef17910bf627285411996343c17e8cfc833f15dc9c3819f0fde1e1c3fd405f9f36017c21346058ad255347e389610c09147616c851c81872f04061923a8c7f05c428094b08613053c184463785b6405a10ece131c36087470646339b0e0c546a5460f9f8a38b20dbc1b7092a2c1a2f1c1691b86058c69b867f15d21e4a2dfc6650d521a943894589978a2bac5d88eeb178515f653e8027153d0d8617783608a5f049c31944bfa84e124c24c860e888307fc15343c39e3235ec1f98f16867b0abc43e8380866b12fc47142fda5aa11c215ecc6705d109be51d815483fb3f3412e9119019505560fe81552add07f60aa8f3283b7032c4fa41d19f720e020b9c87d055d059e2168d8282ab09ec19e40db9e1a09bc6f7408f90fa000a007c56f1d2a003c38b8794801f3a547299118800703b4001871d011e003c2b787950e7e1de415e844728ca338c1ac815503b619e40b34091838a2c5202ec00b004e30fa001c00f19c6017404781d1001e000c4848687012251142238125024e104c9c78ac50b820c3c24c891f004e23ea048c00303a2092431a400380ba023c34181d1290a003c001801b271d000e0a6898d288a024422380bf0172049408d81270b820c3c17e8a73000650f480a8a0b1d7e05cc1e181fd2b15000e2ff8413113205cc06d800312790bf600580270ff90af6a22800e8177049cb84408f83a20a74129800f011e02ea10dc21b1e0a09a4763421b850209c475641d1801e19f46d541c78a2618648024153883254ea076c05d02d2003c6d5944519c619f408d812708821704695938f06d20dd45418499090e29ec9208a7e80bb01740078dab0cfa0bd2074ccf704de239205dd709001d02462f18cf680bb338c007401b824e5112007c68915ea02ec00982530f260bf48df800f23b64b2c6958425053a1ae41298785012203a402e801b0a5e18dc15e8e3080bb3b643608ed50c6e1b7200dc01b0582387402e82bd1de103a676d8f5f00363932048c0911e2902ee007868904a603042128785039639d47128e5f0036) (q (ReplayFast.packedGroup 6 0x583c2bc888703f653ac0708119046210ec1d1804d0cfe058c0f381f1000e007a0fdc579030a45a426d86df09be11bc2a38887244e5bd48ed86e52c1e2bfc2138659002607ec1a6893f13d20aa45648d8e869b0b3c1848c1283f719fc06582ae830b583c00981852a42109c8ed95d303f60b3437089dd0532048496a8aff086a476c181c93f18261d0c1b742998b2a231c26f8f4e83f7061437781fb053214d4181837f28e20d348f84303853215a429b8185083e07ec37786ab0c8a004c8ed960f0baa2d6c2da869307420e740b194eb060607c480d8aff01ce250214cc1fb2c1e0e8426588c703f6061400994eb03662bfc4a080cb0531132e0c281fb06fe583c1a6839c883f075c0ea837e835f138c0d7859483f7004c0c2952123b6574c213843503f653ac57f960f002624fc609836f0613124418441fb80260614a9091db2ba6109c21a960f0461001eabf800703f659cc193830110c10dfe436824f1b310bee08b812316c506160c282fb006a004c33d861f0246165406684df29850616009837f083e19ec8ed92a5030a2cac04382eb0dde1aec1d14185883e004c8ed92ff0cfe0dfc0c284b783ce058a234cc3b08d230e220fc013083e12dc0ea897900721bbc32286ab1cb6133c34944b7883e004c26586e10c8a12dc1d1441f8baa107c265c9dd0dde51bca22441f8baa107a222c445161d0ebe3258b1d1fca001400a83ae86ff0dfc2ea867b083e277408f86ee883f1b8451d437f8026476c97f86592c1e4a94213841f03aa25e401c86ef0c8a1aac2da84cf0d26132c005810506fe2a9c6998acd157a3d341988af689971bbc355869729d6132a267c1d50cfe32d43bd85691da21e52265c1d50b6a476c033960f08ce489c29b83950a8512de2508692883f476c00992a529d64bfc03386592c1e107c08e812913ba23a421d83a30d2e19140d484a10d26119c2fc85110ede1c4c0b485171d82172a250c87d0cfd119e5be898d08ce2c3c2248c0688cf11142248a89072e200a224c73b0e02156c3b994d524f511166998a8b088705ac8f1441f8786109a17dc41f022e048c2ca82fb118d107e8ed8013254a5b72191d1db00261bc437383230bba4a9420f8253024a032c175872e883f103440082eb010d103617682ef14063e8a191d1db002648d401d92a71f2a014c826413f827e446a062c0c50cda111c04a8259055d031604a8381012a031414e85fb0dd9031604a86250dd90256191841f0082025420680c51ee5103620f8041088614bc206441f88860c8c29f85450a72107a02ac0551b7d031617780c486470c8c221c67d026910f62fe9004883f033c12b432f8e521e4a191c32315e2417409a411393ea110c21e81130ea10c8e222844706460cbc5a9841f1ee611240938f6d2e1111267b6829c883f111c197844516a60c8c1778f6d05450cbe1978afb088e0a8c197823b1ee50cbe2238041065e111c020840d9f5636aa191c447064620041a4c4a500021f62191c43f088a52142a6410180de109a045c7bd02d2040419193390396022a191c67f0c5a0bac37841018cfe0bb473682ed0cfe1e4c3de869102022d42188cc1b0396057c6d84091a30a0c8c188816911460c4c0ea81d9130e32b404843118c56144c6e191c7062219f4335867716ae0f6c66b841086230c44191862b16921b9c45e85b2864719fc3b243138c56144c38e94d726a644b4301421f88ce51b20a0ca8b004e315a045cd9906be022c72f8313063e39fc7128141069228fca99408b86be0d9c6cc808b1c4a0c8c18a8ea11cfe1dac3b483491d36356c10f8e6481170d7c1b3874d02be55f40458cf087d3104c21343e78cb629b21e2c5350a8e1e5a1e1ce9b1d2e0fbc747437f830e00ac53c436b8eaa05e48ac42bd857a3e5219fc1e70e650cc60f38d98851b0a3429683308657470c21341a3831a155c8d381a3099613549a0832a86630364146964b0e0a14a43f984d306610b26097833f07450b1e2b38419271e3e2c26f847101a20464911844d07d21fba15ec2bd023a54da15ec50f07b201e4205804700820efc1e290512a7214d42b492d7114e519c15e80f2857717ac2fa8747082232a467e8247111d01261ec850f1f1a3e3c8138541083e1ad42f985eb13be223471080488573035c26792c28453007486b81f38a6e408a07cc22901f207ca114c0f504520dfc00991c30f52109c398849d217108a654380ab03c62ae44cf92a7084d03e607a80f906fe004c8e187a914022ffc21340f9950e078c55c855d11021ea4953842703d603e44168c5e83e72abc0058c4283d7476c00e81eb0386299c015801d084e0b3c5778013031a07cc609814f076a11e427b88c3089202bc17641f3ac1e2f320f5d60f0026299c015801d084e07ac8fe8595059e138446385370f5a1ebc34b838303e608a4618819f181108a6009802b04520c3c61b42298b2a138446385370f5a1a5c71741f396162c0458185ad2b3507aeb07801314ce00ac00e842703d624745858b010eee2c0c58286050f722c320f5caff2c1e004c533842703d630c461e80ab133d07ae2138faf15fd055e24183d50c0e140c39b90dd0d3a2124422917b112e0fdc28c83b30cb2403a061cdc31cd101ce17686ec803b00740f5800b00e6109c53b80c315fe002c0ab8a6d090a46947338a5882af140c00582d902ae) (ReplayFast.packedGroup 6 0x2a6202dc04d23b6007c003801307b2143cae194ff0b8a0104079404d805a01342138f832d023e3a026c02d009a02148ed92270352016c5be898d15fe001cb07801300e61cec049855f0e022fc40364085800e1e5c32989dc809b00b402d801915fe476c0d480072c1e004c29a85390ad211bc96b84ef084e01348fd80f903720e0c5be808501272a241848c38810b140c5be8073171608b42ff860d0dd60bac6cc407395160c245fa404d8a6a4b5c21384730ad2153c016805b00322bfc8ed81a9003e001cb07801303661b9c37685ff20fa0b3402680730c5a190c1818d8e809b032402684b30d660baa039cb7d131a1c045be898d00da1cec1a68a8a80db4ba48cf83b5029e29f202dc00700b614d42398d3900b614d496b84270ad2153ca7591db005a06a4003960f002647ec4c6830f0fba319458783c90f8e16b4417873b10ae4ba446285ff1c2e3e6202dc007005a007c02d8f7100e5016e237847309be163c090811901e500b68ed801f000e094c009802d259e01041ec8b18805b007c003829d04a6004c02d802d078a15a48ca91fd09be049c23780cb0dc6040202dc0852b86109c00f800704a60a74009878500da22440f280cb00b60fd417785112012372a036c0852b86109c00f8007053a094c00982ed05d62bfc6798d9900da024c913853528c608343b587850dce25d4353849111fe1c4c0b4836d0b8d024e6cc8785084e2634804934c810b570c213801f000e0a743c9802d08ee0184176806b15fd018600f8007100100b6ae1801f000e094c053829d002600b402680bb05d9013606582eb019100b6b078d33084e004c0058051154a58a434c401f800e004c00f85690aca4adc0168061084e02140268aff0126027406382eb1b3259fc03680df08ee2a9400580c881bf004c00f856500c2109c0268aff010a024c00392b7005a027406382eb1b3259fc29a94630ad20754b0780df0dce058c60986a70e2629f45518aa723322a9206fc093000e004c00f8565256e00b40308427010a013404e80c705d655f42b495970bb22bfc6cc806d0a6a518c0ea86e30c720514389863302d1031e178823f03e10276049801f0ad204d41434093809a2bfc042802d000e250464f82a0809b0214016801f0aca15a400394eb01263bbc17782a1025e06a404e8f790099024e042802d000e024c65082a08127007c6cc853529d602140308427005a004c2b292b70ad2001cb0782ed0126162c090847308e21b8c27681f103523e8c4e680050bb24f8c5be87f51a66301c9838a8881270bb40428061084e00b4009801f0aca4adc0038299025a1b8c4b981f0810b007c29a809308e20f84042409380a6021601c8061000e0214122823d0de101860168013003e159495b8535000e0f64287924125ae10243718186805b004c00f8565256e14d4016924128d2570a016c427003e004c01f85690a9e583c03080f529d600b47f8811923f626341878c65161e301c1e483b500a21cec3808a0d25d203dc3068330805b018400f801328aa14d423884df005a016c176402d803e14d4239847109de137c35394eb28c615a429b8533000e583c2bc86f1074208c4196816303aa173c01685b480c3007c009803f0a6a032c0638293012611cc23886a709be13bc00f853528c615a429b853303aa001c2bc86f10b9e16d40b1802d872a079c2f6401f8026037c00f818500c200b2080d227131a0bac6cc88c721ae0404309934d084d007e030801f000e0fb2072d4eb03c618f4187842718ca2c3c6038c8517c50376823925880c3037c00981bb01ba01840dd80df003e001c07282ef023e04847b995210b1e109c26f81f124ba3dd20ddc007003e037c009821903761b9a0f8c4c510360fbc1fa82731b2906ee072897304ad03963758fa50541037e06f80e50526187c09391fd02690396003802d22d2137c23883c5026900b600980df21ae3f4400f9227000e0bb41758aff0376109c6cc806d131a18340438d931b3a34fc1a6802c81bf007c00386f0809b079c026401fa44e004c86b801f01ca108406f8aff03e2091411f8933128107c62e7863913b617bc23a40df803e03942a385410026435c2e7922703aa15e4474863905de091406f812f01320eb425b40e5a44a11c200fc007003e1b8c46380e50232061e83782a081cb007c46380130dc6001c0e180e520de24cc150401f918e061c00f90d7244e15e400c8199035619542e7946308de18e427288a503cd061e0f8801f21ae173c9138007054208fc8ed88c70c72518c30983c520122bfc21380072c1e004c6cc820b2cfe11dc5fa8187187107c600f8013030b00fca08401f800e007c3764061807e0332026c98d02d2583c28b90e316f9007e09088c6800f061436f829913ba001c0d99012800f007c003856902c5007e00381850dbe15a400996f523b6574c14c89dd0dca1964b07801f0c5a090c7dd842700260e8c08c8aff009a0184070c01300160aa455e888b1e7901861a689e8809b263449f8937059e0c24234401f830a1724003853528c61b7cb7a8639003e11bc27682990b1615a429b85330dca15e41ac80611b3204d4046866f1dc20e5410a401f830a09340c286df13ba0a6408e96f5010d001e0c286df053227748b48007023a101a003c1850dbe45a426f846f084215242a384db244e0a644ee85c90dca))))) (q (q (q (ReplayFast.packedGroup 6 0xdc456740c5814a006c176813518ba1b8449640a580360bb435f80a50cd2263440481350f0a31745b293530192338458940b18cfa031470a9118814b029400d82ed038a0dd40b483590016006c3fe40a585de006c17680a50dca02c47b989790826109c0e283c28163061405286e5003624141778d9905da056c094950128f602c20adc2ed003602940c294450312005400286e103b20ebc7f2890503520d640b4815b037106a64c6830f08b2037a0c2c0a50dca1b8417782ed024e15ac08d8ea504ba0892052c2ed014a14bc17682ef014e366411c8eb708a606141ac81a8814b0bb44fa82ed05de095200dc2ed05de0294093801b049a09567d38256849b006c052812713ea0bb200dc2ed10fa006a058c0b118f1006e37282ed014a04a4177812700363dcc20984270cce036c1fa8d4280370bb400d80a585da0bbc05282550dc21b9412682730ad6046c112cd990df609dc112881e84ef37fc72e82c11ca109ce12680a5162a0bb20d4c1a9084d093612a80a505da3f9412e824c84ab0bb405282830a5e0bb2052c2ef05da3dcc05282551d4a3adca2a845311ba109a12ac2ed05de08e412a8273023e0bb41778f730dca104c213946f1b3209dc1ac898d0c1a207a13bc11f05da0bbc7b986e50826007421383650a4e11941ce843484e709544bc812c84ab0bbc1768fa7285d093e20981f1084d0936096812513ee0bb2122cf1f07e63c9a121c619087908b621f85a6843b1394254862908210866330896d153d085e61f800b1555085612e8002841b3a5487a420984de515415141fb8a6e191c74a852a83c715bc7b6879883770ccc10b41b99bfa0d1c72a831f1c4504ae09586a115fd06ce1878c64835318344c64199a1ae46fc2878007057906460058bcb17ae2e5c05584970cbe4cb416790f7108210dc1d98912830f00ac97e932d05c906160c282f11ee637cc09281270826109c0c3819107e23a2a0c8c18505e237cc0938e90830f06141788df3024a049c6ab4185852637ca0bfcbcd17aa2f4c5e594f917b1052e1b281e706c5012e1c385851ede18fc9e2864f0a3e064443788131f7e052c025416187b2109a0a2cf7708520954b4041378eba19643204117aa562632083c1e7049d0406287842681f741ec37e83a701f32084435875f0c0e03de86b842681cb05bc4378873101e427c1a0831526d903863468c3313ca127c61a40df9606002c50940c99a562f5c064918503d503265eb91a50191031e0d080c681bb211423d80d927525774958845a819331bc57740c795de160463740bb8c5619943a48513041216fc39081610b4636ca050c92d20f61744867828f23dd02765bd8c0c80c734b45844061ad1a007202cc76d092200b65718aa0803f33d400f80fb020e384a00fca451c310036003800d09be01642ca812900c2007c016813708061bc2030c007005628f4377905716e900b600684df22d214dc2ca81c1025204748ed805909ca13b4277806703b2001c2bc801f026e28f436f807d0f5e3664031838306ca0d1c7e7844b21221bf4016800b043a0f9c06c8a0a805b26345be83ab09f200b44bf8a7f0b562832016c85310ba3efc3e290c702fe053c506400d801a00b412e81250dd900b6006802d00c1024e559800b188d01868fd92a700c21bb437382ef05da280ca838b1c80c34a9c8fe80130c9601840c485f705de280a030c64b05165a04098402d801a04a401690570dda1bbc325862d1406097a016c00d003f070409480f500ce07648ed86ed0dde196432585ff0b92007c33f802d0dea09dc12f8a031b924882016c98d000e01845be8467005a1c04a4a4061931a001c0058051177a51fc4148ab2805b004c003898d00c22df423384f9088a15648e99494803f1bb43258013094217da006c01f038200b43d8802d003e070409493a3001901865f58c6500c229f42218c3880c3024c632400d8d52194400380130846076412f800d00c209dc2da8e7b073602842c5834f00bd024e005896b16f1018633d88c90c424c5c079402d803e070432880070d7a08c412f8259074200142f58599038204a434b80670026476c65b8fe30cb219fc016858b0812280c4f380e108cd017e2bc8f66805b476c91390d708ce51fc070401fa7464a9c206906f0261006602f88cc800f004cb078007003e00640168aff010a06a403082ed01e6045c17d81230d2e47ec8fe898d012611c429a80e4812726340f194eb07b2109c3ee830f18ca2c3c5f185ad01ba330a042c29d024a094a026c50f07b25a6c5ca402d805a109c07a8019003e001c009804d2d3a4eb407980850dc65bd2042c007003e004c00c91db005a109c28783d908124a942eb8322809b00b421380f50032007c003801300f62004026402d87ca03d400c8087003e001c009802d2dba0bac079404d85d6148a016c01f000e187c4fa4019809a1aac016960f0032137c386407396fa263403980930abe1c0402dc73b00d9006602d8427009a1aac35391db005a06a40ec801f000e583c009808509de0f84236809d13961b8c8b491950a7202ec06382ed05d62bfc00c820b1b3252040df8975070612cc15880c90e2611da064c98d0a0618345c58b7c818f109c633830b0d6600141fa83ef0796358c13f8d3c817702748ca802d03320ddc176409d809a001c00f86a70bc10216026802d2c1e) (ReplayFast.packedGroup 6 0x15041ec857b00fa4874096898d0c2202c442f840a80af006c695821901c60bcc058921d1319007e29a856f0ad2015c081801f003634ac10c80db248242341ec8121023e02c417996d71319007e00f856d0ade05f495b8057032e069408e842702ce0fbc08c416798d209e4796411d8ade015c0be856d256e007c0cb8167020614d42b481a504fa047492082190de234aa0d2c01f0ade015c0be856d256e065c0b3810328aa048c46c41678826109c0b3945501063bda0cbc01f0ada15bc0be92b700ae3ef40cb84270412059e08c83f102ce10b42184119823209e41428f22832f05f47de8103003e15b42b792b700ae15a429a819726f6425c695898d04324b5c920908d1f4a0694058419782fa007c0e84103803e15b42b7817d256e015c2b48aff0196069c213838105e208f4081401f8ada15bc0be92b700ae15a429a878f032e2bfc06581a7084e007c1788979020708fc209401f95fe4adc1579457003e1bbc96b8fbd0c5e208c08186f8803f0abc7d2801e834f126c2488a9e832f05f42b780570ad214d40cb81a7048217540d087bf055d069e2b4856f02fa065c29a80570baa06845a782ae8343006c3478d2b04324b5c06d419782fa17542b6856f256e015c2b48535007e51547528ff1032e179c213801b048218c20cbcd2b1fc211cc10c417d80ae15a42b78535032e05f40d081a7024e28ea0d3d4451d4651bc00d8d2b0432490406d41a1819613220bec0570ad215bc29a817d02a9065e13780570ad215bc29a81970342006c695821901b64b5c920868f1ff2047ca25841283432bfc065944528de06f20cbc0570ad215bc29a817d83b6006c695821901b64b5c92095390236319a06dc427097e123c54f405780ae029c2b7817d04f2065c06d8f2b0baa1154a37868f10fd05f602b82851ead015e2b78def0ada015c21392cf1e9205f40d085c10c4e3adc4bc83371b35068612e817d9eae54fc14094551d9d00c6093803080af37bc02b856f04de515431340578ade032c2b6801b024a015c1e884131d6e1724a6285c080af032c092812700ae104c75b889280af4adc0208057112104666ed827b1bd10236213818f0e3e21bc7df8845011a006c0d08581038a39f41f380d909020f542319237056e069a046c18f14ce04644c6817d011a0b8a0bec18d034208c4855411983722f64187801b039a565408c843b02f907363568a67031e109c38f886f1f7e06842a381cd01a20b2c3c841cd88321ab4533818f084e1c7c438801b08ea137c20a8535107e063c2aa8427179619541bd848d247a3f6c1b7823302c506e66a4818e8353220457f41a582320a820bbc8df2a1103b62878372816f1f04213404f803a1ab430d81cc8047254416d8501070a05bc65994512256013c2dc88cf11a6427c852908324764fac5e082ff07ea008a040c50517b645b2029c053007246fc04040a99fa20f3497a82948117022c05486910de1022e05b808b034a1c740b4871b00360a2414980ed1056508c30740b78152069438e80b7003605dc12b81f513e905de4df81fd1b5502de13789bf070102a60d2871d0cfe02dc054826f0e9e0aba054c0b7034a19f433f871d02d21c6c00d836901520c4205bc1a50e3a370c38c870f0fd619f433f81690352097451d868f0b82006c1788aff046a05dc1218369016d06963c9867f0cfa06e406581b915fe1e4c33e86770cfe0694178868f04761b941ae8247288a33746e181692caa0ebc0cb836906ea1e9a0d2c1b90f2619fc13782af08761d3c1ae8313034906e63c9867f003609bc0d482af09421e4a0d4d36f06ba3a920d2c08705e22bfc6cc81cb04160b7a0bec01b0d5a4fec7cb86ed0b9205f20c5c2411d4902ee2f180bb0039061673e8e970da23a6a0adc62d0ddd0326504800b15cd02c6695830f074902be094942e814b02941fa83ef1ac60a046ca40a581220a047628ed31aca10ac70440919b3a0fc47a5408387ea0fbc6ca82711ae1014621a83e880370144058801b0bc60d8200dc0b10122002c052808300a2006c05780c9120e23ac1f588e68193020c048800b014a02c406180af01924d4c16684c315aa1bf438b83831626472439c8fb6819313fc27c8ab481630244041805100360e7ca3f8d288123006c57782ef05da01440528d9901920dd40b48091172e527c057c98d1b862584a6b4091815e0e4404840af80a2006c1cf82ed019202940588bab177202bc1cb8e87024e379a048c17105de03240c68d99034a1fc484f90a5012222244c64091814a0bbc6cc80910b26109a064c2ed014a02c4041805105de366400d8a8311ee080452d8a7d072203241cf8a8b26ba056c4c680d9238e024453f8a81084e560c45583b51dc9056e9ae9693131a3efc048886f0b42109a064c05114b60e4447b80a505de36643bc84c301922ba44c68f5d1111032606880d914fe1ab4afd8474818b301c1bd8a0c8107020c052c13505d9020e02882ef26720d92028c2ef1b32006c17680f5014a004c8ed8007018a020c8fe9339232a4614094812709e6109cac180c9001601445fa8a1f157a222c049816b07f103265be80c9120a283453e825b14fd03260648c651862063403785aa819302bc1da806f1a79020e8ed801306ee03240ad837b031631845868c39189e0e5c041415b920a2a2453e866306b227a2064c00b00a2)) (q (ReplayFast.packedGroup 6 0x1c2c03f80111d61005600a8d2b025218f401a40158386163c0164005ae0e100401d80010d0a513497f800f28b2005425c91db000219cc6e184330bbe1c6c1f2850b094a19fc1b38363042601f41238eb10e8e00140e48ff71cbe38940c28e9b02860c6401740158a16005403e89d306cd00566e18001002a142c8448dc3000219fc342867306c60d7c03e8005027a06d200aceb10cfe00147fb8c731d4d003e01d85db256e51340dd8542800b15e429d853d0a7e15eca4181f6800704f4a9a4001800a000400f800300290006018825d00b20004002801f11f90006000800f15f60056002833c801f001415780551d4a00fc65a81d5000200140f782a30196111c338800f0cba169421380650825000e3cb877d04c20a8a000c091002a000426684270006048c002825d0cb9000600a808f0002186430e86151d4a08547e04001802a023c2e4800102320214007936e810b000410a80148003001400a808f0b92000404b94850109000600085e8810b00140428094812f005404785c9000a3a540ea826e812b007c04c408f802a000c0488123011e133422383d10082174c48d825109d60f6c656850b003e07ec04c408f800602440918005011e09942098427002a025404b80a307e2097478440a384ba3c0a04bc12304ca33ea04ac12304ca104c213809507de0fd412e8d70812b048c12e8d72811f104c213808f012a09146bf409587de0fd46be408f8826023c213409180620052047cf271b020fc47904015800a00541c040658b9e18a40fc4015802a015600282a2802b007c00a80b900c90056002820880070014001801511b100d606d9539043100560018055002a0014a2a8274802b00d4002800300aa00540aa80b90666078a01ac003000a236200ac055000a02fc00180b9006a00540f140358006001400f829d06723f7434f40159f9609d2001c055006a02e40c4803500aa111c00a800500063a947de807d0cae109a01ac055002a00d4148805983160014671401580aa005402c4085807e09ba02cc05500b2133421380050cb9016602a800500b2111c0208d0b0199016602a80150826015400280590efa1dec67181d50c523a9202cc4130b92015400f808503aa3a949b780590c3a003a02cc00100b10216002826280ab001402a827c8107022c4c64055800a21f44544031800a05ca00ac09703110016002801b05e208ec02a400585ea020c00a800500621312041c80900aa020c0f682f2810701542ea897a80b300fca42809880ab005400285c0805313a42e140159f9a007c43e8796800b001400a802900260bd2014c01500aa109c0028aff090a127424d801f181a19f404a8f89042d005602a8427000a2bfc0d38055084e001457f84850922127402c800700ad0016014800500360054abd8fc30b7a01542138d2b091e120c06d805720f640941d7401581060014014801b00aa109c00f8d2b002a123c24180db0b92174c02b9339010a53ac4c681290365021626c88bf07e23b141348f02810700140148055084e007c2ea801580361b0c324868f1a560684247848300ae11cc237812129dd0016014801b00aa109c00280851fa2020c0478015024a02ba047cfb9016a18ea042c42704a602140f283f107ea372c1dc821a810708fc11e80158106225404883f104e23c0a002d4210052006c02a808f1a56109c241848f000a005405183df00af35bc6184029803601540148d2f019e03840f18fa300ae029418586c71a55029600d8427024e049408d80bf25ca029440685d70459015e0148d2f01c2078c02a801f00ae113c932887881c3033c0148055084e000c070823d0206049c46e805500ae1e4a081c003084e007c0f88af100ae1e62070c0031ee60434636824e819f00a4697808f000608fc75b8108811f007c032cf6d0f2d00a634181190036015400f80291d2a0194093811b118e054c4064065819e00a43bc8f8b271e476c26f81211f220192014c055003e00a42a480cf271e476c09392c706fa011c04740cf803601542138d2b0932053202bc7d90e523f72014c0cf0232015c2bd9313289210642558029127a03841be405780360154067880d09ba107459e805680cb006c02a880d26720192067c01f0f29019602a8427003634ac2418093131a181c32c82cd003e077402b814901be1a6c38186d480af06240014055803e435c081801b05e601f402b8065000608fc20980cf088e044c02a8f928227040c00d81131a5501560908054819f015c03280030206006c179807d047e104c7ee81191a56007c06783b7236a2bc420d87991da20f6c9c58112819f015c081801b1a56007c093811b0c7a3e4c089406580ae040c00d82f300fa521408c801f1ee228bc1df80cf09b613a427384e5081e087425382370c9634bc03240cf803e5214067411983aa07640014113829a121c1f3410380ae0bd4178867d012a18bc0b2844f082610747ff40e18f1a044a02bd1850232015c0658aff003e00b4045898d023e040c08e8a9f11fe122454d8eb301c1047657f847f092a047410b411f805a032c57f800b036e04767c181cb04b250ba08cc0570196461443e81cb00a9040e53e8495150503865208bf4805b2bfc070859b00162a7c46b802c80af007c86b801b1a56007c10c8057024249043ff83c480af006c02b82f31a56086492085490a8e) (q (ReplayFast.packedGroup 6 0x1d143d288cf214a5a846cc800b007615f4113837b194e2bfa01dc62f0776421c6e084130dfa30444c6402d86f205a41c986a30e8a1e9446790a52d4236641ae898d124e0b3a006c0250016003401d802b0a2234ac009800723b645a42b4818f005a03245878b5f18ca037c5f187630e8a1dcc4908b55044e128c27d92951b32109c6298afe805b002c0168bb9175a00be351828c805b002c1c888371876067c628400d931a0034016802f18de2bfc069805106a6298a028c98d18de2bfc069817122fa5a3c3f8909f007b01649c28426805f00b40068001131a009400580c91612285c33f8055206100b60058aef001a15a4000898d004a002c0c6802d174625647e3816b0ee232fca8a8f81177100b60068001131a00948be87f1214a22246cc8d2b0cfe256414f87930ef623248ed833e801b2634012800b031e003457f802d1746018c0b8917d265a034cb4787f1013a312a016c00d0386002c016800701de2464703402d801a070c57f802d01a600bc1a98588805f003457f802d01a606340c7898d0e7a05c41c8917d10221fc46cc886b214a141c1bc8f8506f6538c1a2816900ce0bac0f385ff03fe0dfa016caff031e158c4c6800b0192285c25d90312142502c43886fd0b5a051c213883f210e142c3bb8c65098212541d996d8801b063c2b1898d004a34ac0068c6f06f2032450b850102de42840b4873d097640c40a3886f10e61bf4407886b213e538c91d85ff00ce00bc43082f922220d0c2208d98801b063c4c6800d265a476c5f1400d831e2634005818d001a3664408932d23b62eba006c98d061e00946958013031e002c016842703d6140ca8a837902d200342ff8623007a22bc3ae86fd0e0217c4167403d931a002c7df906322fa56bc5dc400d804a34ac005818f005a07ac1cf8007003600f4006837b03ce01441648013003602f405440518016244c02882cf0722042a006c01b1ea2003201ec37b0036079c153800d824600341d1402d8c5e01f4155837b1f420a9c1b140258d7e2ff401f802500ae00f44c68183005a4cb40c7402d80021afc0c1855d131a1cf40059185084e181c0168af520f61bf4036402d805a2632040d32d131900f601f802b00ae00945fe808117c62c3c01e90ae81032ff4012803f0056015c3b1800b270e1fdc46a90af1d0a314202bd1db007d00b6016917d161e55ccae2402d9b1a1fc2012c03f23b600fc012818f00ae00b45fe406b80164a7c5be402d95fe4614213801d093a0b74005816f180643343ed9063215e31442ae8080804b015c57f82dd007e2ff42b1816f011e0094016842700d612746018081215e233c468909f0fa642d40ce8114810301ac0058c510126053c3a18181010230ec3f083b30ace10643e991bd089900b6012808f00ae2bfc01f8091005a0b745fe90af0d36233c468909f113a48242b88bea812346fc01f403d82de494a016caff001630ec7078497015603b404940258f0a00fc047837900ae2bfc5fe86bf001603fc01e8025005a109c810849d131a5c54391814707662f641d4822a805b1e141bc803d1b8200b2012c00b17b200945e5402d80162634815802d096a05fa047c05715fe1e1401f8bfd0d7e0074015850f131a0de499681830aca40ac0c88168810b0e741d8406586ba3662016c50f21ae3e54b7a8533035e00b202bc03f2d2a00fcb4c94eb03822ff40058427003a16ec032898d207a14440c787e900ae182c6cc808f07aa120c04284051876197caf28fc918a20ecc2b29036811f063c1bc800b06ba2e1202bc18f001616ec047809300ae1d141c9848f0cbe09aa047c00b011e225c4229063259242bc61d408f831e002c24186d30cbe30ec042c7730421019601f94eb2d32109c00e800b17fa019430385030e7a0b12032c5bb108a418c8578bf52592311a02cc00b0a0e442c94f9351028e31247f68b8880ab1bf43c9404785d2041a01fcd6100772ff40b6839122a201da01ac6fd0e02218c0c7402f800200ba018c00115e900be00580c4805b20643ac9158801f121c34e80d90345000e00281d5008e176c95b8fd1289a06ec001871b22ae0b84840842f038e000474a802c8007273c66a89cf0002052c95b85db03aa202c95b80470bb65134001953503763f5c11d93671fa2142c1a481d5000a0f6c10387470eae0aac753834f02f605d4017812b001e11ac04d8328805f54341188d2880074adc02385db289a06ec7e8850b0692075400084b90442099c00187571d2a0c14016ce410f31007e0f08a66802b04bc57f401192e234aa007c2a11b6a04aa002c03b2cba001400780110f261c6c1b3400f8002001401d800f002a091c29140158022003c01d800100fa0ba41e692050f9a1674091816906360c341924011807659741978005801e516401d80010d0a19fc97f9707289a142c2008005002200542c7802d1d2d00568ed81ca80230044000867f00fa34ac1b28d99267200540eb88ff158a124c19a401580fa0d94394850b00020c72008cfed0a16521425280010cfe0d645b2835706a226346cc801100ea34ac304801f1c823a243a3801511c6465401a401580ea413400a8e90803f0d5c6cc898d1a56182403a85a911fe00bc826801f0c7a38cc0588e62805f0764471829b0926048c31e8ac4803f34ac03a82972d624134715863d1ea63e3c10c40118002) (ReplayFast.packedGroup 6 0xd4013800b003234ac0078aee8033004403b80190016009c5774019803200340058669018e263200cc00b003200d4013802f004a0234587402f806a155c00c842728be21bc83188450902006c22b86a32c9a5364294803f043d006601a80110032063c045898d004a1cec00d802f0aae1a8c22b847b1ef6475401fc2b5057e0b0c7948ef528ea3b7a017c02700ae000443b40258022022c4c680010016050462b8b0f0aae13fc0c6961510de21c406e887718750066008800b0032050462b8b0f01b20d4a00cc011003200bc0128035802201da012c7730d4600444be879f004a0eec1bd820e805f002c6248c51004e25f45f14019813e0064016c00d06f20d640b44025801615f463240198d46006c4c684f90e021cec1a58449119e196443592ad0de1004601a8019084e00440168afe802300d400c842708f20f5402c802f007e00440c7898d082e006c02880d101b200940e096970262029c3dc82ce804b115c0058b0f16be009439d929280a300d423c8059005e00fc0c7898d00161f543f68847109e3e6c3fb882f18a25a5c9118b0e803300d421284570032014457f4019806a0164017803f0022476c953818f131a15cc0e082cf0e020154012801880ab43cc587401188ae34ac00886b908fa3d6201fc00d045200bc0c78059131a00d4005803f084e07ac0598d2a807f00bc0c78059006a435c8ed816d0a6e0b3c47a819e805f01644c680350ad200bc6cc803f125a017432c869d08fa0b5c30486d7112e211496480f6807f000401a856108ae002c01f8061230a19fc4ac823107560e84213877100aa0f5457f891901de328c2584061807e00bc6cc8059131a00d422b8d2b002211f416b86090db6382c44d80d910d62c3c39d8cde807f00bc6cc8035230a464457f80d701560b5401f402f8002016401a842508ae00bc69591850cfe256417588c9053e1e4c156877b1d2a01540f381e90c2e1ccc4ab95750dd20a8411086ba80bb15a40008fc71a5500be2b4800100b200d422b800d0d7e1a7401787550ef224b487891a50cb219cc91086b70bea01740c1895501ed01761a78fb0805f00d423e869d0d7e15a402c898d005e017421383d52592181c424917b15ca060c284876680bb00d40d480352d1a3454587402f80b200d423e869d0ad2263420b800b00ba109c0d4968d005e2bba02ec73b07aa181c28188b9252648444358771026d01660068359267225da01fcaff08fe082c213810f22ba1f5201acc13007e00d46958457001616ec35c91bf1eb2120c2134035807e34ac22b8579007e304c2b380310d3a36bc00687550056002c01a8355003a01841cc850f15fe0b7424580d700ba01640b1405d86aa1d549428d2129fa151c3bf874715ba19d42284059840a387c6a882bb0b6a3be41de841b1e625afc1ab88830e5a1ecc17b8d02806b002c577802b131a304c01f845701b200d421387c302ae2bfa01ad2232386070c060850f00562634018818f0af21fbc3f88f9b10d600d402c81871b31016617495aa806b26340068755006a060c25289670112404201ac03512fd015e0178c6480ab006c3768cb7001614dc32690d703d61af201fc013182500ee041818e805b02ac15c40258ee21dcc0c7800112b100360128071001a00fc016801d005646148ed803b031d014606b847f015637bc99d8e18805b00fc0038013001a00b40288aff00ae002c5dc8c3b0362024c2b080ab01ae105c02c8d9905d601744c68597084e46140c780550809017620b805d108e213c41f87d7109a5bc41d98177084d0176230869702b5016603487cf0fa2211484f845f098e453202ac00b002630ec0038093082e2bfc05585610362016432c843900aa210202cc1e705d6004c00583d718a20d740404051a32201440c74057800236ba023c0bb007b0d742f1402d801a009400585751a5600b402b87e3130e01740b78745072600f457f80e3008e063c000808b0cfe26342838059119e1e943d086970a4a3e6423a85ff05490166012879d1a56000433f80e300364294b508d99071e0212023c00d0016015c01e8aff0fc60e4c3a2816f06f24aec4908169119e3664435909f214a01641ae898d1c6e141c8e294e3068207fc37e85ff05f2011c8d5886080b31e141f1403d8016003402b87e301ea072c01e878507c624846cc802506f205a41ae8169124236640f383932576233c84f886b131a38dc9c2910b29c6080c72f403d80ae03d40e5800b001a1f8c1c9874502de009c4c48985004a34ac0c78001011619fc4c6803d0a0e1f6c3e28b71101e418c45d8d9917820d043d2876129c60bac37982b30b6e39e202bc02d004a1e74695800d0016004c0038bad18620e4c02b818f2322461457f839d079e02ac6c796dd1bcd015e005802d004a34ac0038bad07260de495d892102d2233c6cc805590d6427c1ae898d00d647143e4910a80a3149cb4b803b931a4cb4167402d801600b45cb401980320d2a016c6a3004a34ac006874507261e9446788d110d6212c016818f000219fc01d808b131a01548e2403ba322461405b8afe805b0e4c35187450f4a233c85296a11b320de40b4802d00760d742b2850921ee263201dc00d004a1e7469583930d461d143d288d11096002c01d842725921f042be8aff0292006c137899a807700340128d2b005a0de40b483930d46)))) (q (q (ReplayFast.packedGroup 6 0x45a400c83e702020f5423c87bb2306566a025c02b009200144c68c0f031e1c040018a670056263469580f92cb100160b58dc30ad241ec002879b0e4e1c5c6958e9900060f9c5dd8a66809300ac607803d131a370c0b4815f0e0e05449cb80a107060124456800e809315a402c88c6807b000c015898d1b86299c01e800f04da3bac0c7856901421644024838302022654695403d805626345338dc305b200f40c78569014201241c180fb1a5500f653382d90056263401e80470aca14240258229002d012e87b81ce807b299c015898d05b21c041148a670a0e005c49a819a80670034019803c808f0dbc53740338066000c8ed8a6e80670034256804700ee00ac6ac81051a5600cc857816f119e429445a8064808f160401ec00900670d6400b403180b60062011c00314ce0b4c6ac893f2dd900360018a668013002c03b800900d6003453780231ab201b44948063031e1dc40b4803f2205008e03b800900160034537850100d6030c0c795f910f6209cb42400d82de01dc004806b009a0cec0058f6f23664dac033822f02a20bac0b481e706ba263449a80688013008caf9818f001600245378dc3001a01dc01891d9009601b44c68047001d008e03b800b001229bc27a80311ede022c439898d10d63dac0284009801201dc018808b018626340118d58801301346e1833b00ee063c0b1806d00624f1c3278009003621bc0a38067101e00f4023898d03a61bf443082f9006500f66e18077001e071463d898d007a167c6cc83272be101b66ac94e111aa002c1b6813880d7002c17340319a5600c40c796a9278d00c66958e71282a3564018801880d321bc439880f10d62f0490a94e280c70e243a28501125203949b9406181ea072a02fc13115fd01760998afe805f00bc57f402d805a2bfa013c02715fd016e0608afe80b3070457f405781c62bfa00dc01b15fd01562a9858c808f12f402340538002271a028c03f0f2501360008134809300047e3404380021ef2020c0010d1100fe000867e8073104421340378816109a01ac3bb084d00be03c8426805b01f4213402780ea109a012c50b084d00861ee8426803f144c2134019974a2f2a00bcb9b172d003e5de8aee801b253400588f280134f1c2809408800b0004593954c8007002c002800315dd00160028009131a31bc57f87f90019002600280770012000c118915080130024006c00500ed0026016818f23264702002c003001e0034005800500020024015877921e224b44c68aef07ce252c91088f50d6202b400f81688013002c5ec8009000a003c1f380071a564ce44c6873b16c10016001800b15de001400c80170056002c0c780071a56263418791db03320b3c213962f058e2f2a00bc019000e34ac0c7800b17b256cc0754009800605b2002c00300162bbc00c800715fe000c00581c317a60c5c190832b1795000e00783e7004e358400681790006548c00480010e5200141e381190d120832002c7292886354c0ac8b6506b200040bc952329d6001c002832f25ea3904a9086350492005a004c00d00063584010802710d2063c00385091a5605e4a9185650afe256c1ac898d21ae109c0ef860700123d6a00ec36b0039000e001800d06b2009a004c65f1825000e0068d6129d6000c2b380090eaa0d5400e8399006a143c7c9929906d6051402986b10952378407483bc80133584001898d000e34ac8df94eb15fe001c21380f10275000e0068d61059e53ac57f800702f2002c01280351a560b7401b8003005e109a001c00129d6001c28795212b8654dc001800900820124111900c806f001c6958aff031e0dec01b84270a1e5484ae190d71f2a5bd44e794130a6238aa01ac1790eaa0d5400e850f07b25484ae1836b2e4217342548e99250900960068d61004e0084a75800702f200d4180835705ee021c28783d9009a10ec01280390eaa017a01cd4eb15fe001c6958037084e3e54b7a80e725c2223403d88a6806f2634005860700e500960108027001a00d418080671ac20b3c00391a5006e109c0a78024806f001400094eb000e143c1ec804d00921024073824b0072403201ac00d1ac2009ca759441006e0d5c03f40259a56002c4c6818329f62f2a010cd61000e0094695842703260654a758aff001a008401f813f02ba010c022805100aa094c079825f05ee0d6c4c68bdf006901566b08021007e04fc0c9815d008653ac0038195004e0034ab38d11074501462a48539089900fe6b08025003a065429c94eb000e009c00681790a12548c0ac803f213206b40d583b10b5e4b9201fc5091a56109c57f8f6306b226340ef80358c0e37cc0558c12804335840128007004234aa012c5490a72180431e40219ac2009c006800b003a00845ec83590049008600e84271ac253ac57f82dd0a96009c006800b00020d646a9898d059e0084344802f8e862f2a010c55d084e181c0058f370dfa1c9caf1802100b630ea013cd6123b6358400c800729d62bfc69582dd02c6009c4c682cf02be053c01782f70492091ca908427093a181c721402f9ac2006400394eb15fe34ac16e8163004e0b3c0a78a2c804f00348ed835b060e057c17b8e38804b001c695818f131a216c8ed82ce8033003c32d401182f200741cc89831aaa072a007c011001e00646b081c8803300640088d608033003c4288afe801f) (ReplayFast.packedGroup 5 0x5600c83c11a5500464e295f2800f003400280030012005c03b80070fbe0d644c64007800601dc2aa85530aa2063c00c80470ef201048814005800a34ac001800d0012005c03b82db002a003c0bc801107ce121c34e800708ba1b6c3aa83990bfe007400d801f004a263402394bb2cbe05a41ab8d98803b0014695800300ee00441f384870d3a003416d845d0db21964903886f108a00540078009002e001c1cc81791b860f4c01091b908c6006406881bf1efa01347988ae0803715fc278803900520b446654011801a0054007800b003624fc001800d0012004400b401b82c2005400780051a56003416d800300ee006c00e802521b6011a00ec003001a002400b81790afe13c400e874d022e356200dc54105fa11c424f8056802b0014695800d05b6000c03b850102d60e2ca584007800601dc903887b104e0014695800d05b624dc1d34005801a000c03b801b07ce001c6ac893707fe2ca43518019002a234c8418f6f278e011c0c780350009001e00d83e700060034004801700ee19a44c68007031e1de402888552b6e1bf400c869700a9001e001807700360f9c00380d1001a002400b898d18f60dc4007955f0d2e16c400c8681004e38548114027800601dc1d980351f3a011a00dc003001a002400b80771b86006c1718755009e26348e5800f18f6063a00dc161000e003400180771ab224dc00d801924021a5c00a88d321063dbc9e38047031e00d49a7401b81a2003400180770a02154c2c3886f10f61344413800f2246015c6cc806105b2125408882eb1ced001e006800300ee140400383e702c211d423886970d5a10646ac89370032154c2c3886f20c60056780955b0075004e045818e800f000c0068009002e01dc009801b004e0714003804d002a016c00c8b291f663562003c003001a002400b81791b8600b40038d9907060e6416980d51ab1009e00180770026003402e805f005a36641698e7708f60134018401380c2035c2448e04800f00bc01388ca800b000402d80528007000c019933902c5000e00680031ab22634a9591db1a56000c6ac81050019000e8ed803d000601640028d2b0026001c00c83e71d2e165423c8100800b00f400180590056303c4c691fd031e1c040158c0f007a000c02c898d0ab64e3c00c962f0cbe04042c7906d002e471401b88b10a42534a001c02b181e003c0b5898d009200140c7855b0e02000c5338eeb0aee012c2b3858b006e006400b925f1a56001c1f393d706ae3efc6cc881d276d00de38084a30e7a47149158da7115e019c8fc83b312160f4c01b404b805626346078049001e00140c78701007a012c00980070036)) (q (ReplayFast.packedGroup 3 0x540b14011802a000c0088012802b001c001800d00120d5c00b400b8a0257e4439909f10d64cfc3808f9d09ae5be43af4007800601dc6cc80070016008c4c6400b800601dc00680051b320054695800b000e35642808043031e4494afc401580de264c24c860b10e645ec84f83fd0fc9002e6cc800500de000c03b816901fa011c005898d0a1a00440c7856d22ae1c6ca32826727ce01147eb878b182900460b4836d0019002e001800500de01dc00680fd008e001c6ac800b0fbe0db439d854f0aa6063c85f801507f5001e006800500de002c0018077000e05a407e8047002226343ef854f0aaa154c8e683fb031e) (q (ReplayFast.packedGroup 2 0x2400b835b000d00460038003001a002400b801106b62632008c00300ee00140008d2b132621cc8bd886b09321404860860723a2134c9b083f7028e12bc83f8046800300444c6800300ee00540b494bb008e004c0618d590e7615b401f8001001a001c0028dc3071a498c4648b4107ce1bf464e87988027) (ReplayFast.packedGroup 1 0x18077001a002400b8005000234ac4c9887310d600440c78007131a430463d800b0e76003c02391cd03e63562003c003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32495 : (runProg 6 (evenMask 217) (s32495,get4 s32495 0) p32495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h30 h64 h76 h78 h87 h92 h93 h96 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32495 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z941 23),Z4898,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1867,(R (R Z5737 u29 29) u93 93),Z1867,Z1867⟩,⟨Z2633,(R Z7056 u16 16),Z2633,Z2633⟩⟩,⟨⟨(R Z189 u76 76),Z3771,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u30 Z1113 30),(R (R Z5151 u78 78) u96 96),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2054,Z6018,Z2054,Z2054⟩,⟨Z2776,(R Z7372 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z363,(R Z4160 u78 78),Z363,Z363⟩,⟨Z1283,(R Z5269 u96 96),Z1283,Z1283⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6478,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2958,(R Z7612 u104 104),Z2958,Z2958⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4558 u96 96),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u30 Z1545 30),(R Z5608 u96 96),(R u30 Z1545 30),(R u30 Z1545 30)⟩,⟨Z2435,Z6824,Z2435,Z2435⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,(R (R (R Z5077 u29 29) u78 78) u93 93),Z1001,Z1001⟩,⟨(R u109 Z1931 109),(R Z5753 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2666,(R Z7175 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z237 65),Z3831,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1145 u94 94),(R Z5168 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2072,Z6114,Z2072,Z2072⟩,⟨(R u23 Z2805 23),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z387,(R (R Z4270 u29 29) u93 93),Z387,Z387⟩,⟨(R u30 Z1325 30),(R (R (R Z5363 u29 29) u93 93) u96 96),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 Z2304 45),(R Z6662 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2987,Z7668,Z2987,Z2987⟩⟩,⟨⟨Z724,(R Z4752 u78 78),Z724,Z724⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R Z5658 u29 29) u93 93),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2510 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3674,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1029 92),(R Z5097 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1979,(R Z5770 u96 96),Z1979,Z1979⟩,⟨(R u49 Z2688 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,⟨(R u23 Z1164 23),(R Z5185 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2205,Z6218,Z2205,Z2205⟩,⟨Z2841,(R (R Z7443 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4470 u29 29) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1383 u28 28),Z5411,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2322 109),Z6727,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3015 43),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z812,Z4794,Z812,Z812⟩,⟨Z1771,Z5697,Z1771,Z1771⟩,⟨(R u49 Z2529 49),Z6933,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,(R Z5131 u78 78),Z1095,Z1095⟩,⟨Z2020,(R Z5788 u96 96),Z2020,Z2020⟩,⟨Z2749,(R Z7312 u16 16),Z2749,Z2749⟩⟩,⟨⟨Z333,Z4020,Z333,Z333⟩,⟨Z1216,Z5241,Z1216,Z1216⟩,⟨(R u107 Z2229 107),Z6330,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2870,Z7507,Z2870,Z2870⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4534 u29 29) u93 93),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R u92 Z1461 92) u96 96),(R (R Z5462 u29 29) u93 93),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u45 Z2338 45),Z6781,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7852 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z905,(R (R Z4858 u29 29) u93 93),Z905,Z905⟩,⟨(R u107 Z1828 107),(R (R Z5721 u29 29) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),Z6978,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z983 u87 87),(R Z5061 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1884 u104 104),(R (R Z5741 u29 29) u93 93),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2646,Z7077,Z2646,Z2646⟩⟩,⟨⟨(R Z193 u76 76),Z3799,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1124,(R (R Z5155 u78 78) u96 96),Z1124,Z1124⟩,⟨Z2058,Z6042,Z2058,Z2058⟩,⟨Z2780,(R (R Z7377 u16 16) u104 104),Z2780,Z2780⟩⟩,⟨⟨Z372,(R Z4174 u78 78),Z372,Z372⟩,⟨(R Z1302 u93 93),(R Z5273 u96 96),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2269 107),Z6518,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2965,(R Z7618 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4571 u96 96),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1579,(R Z5612 u96 96),Z1579,Z1579⟩,⟨(R (R Z2460 u16 16) u64 64),Z6856,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u30 Z3176 30)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1014 u28 28),(R Z5081 u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1950,(R Z5757 u96 96),Z1950,Z1950⟩,⟨Z2670,Z7191,Z2670,Z2670⟩⟩,⟨⟨Z261,Z3848,Z261,Z261⟩,⟨(R u23 Z1150 23),(R Z5172 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6146 u104 104),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2818,(R (R Z7410 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z396,Z4318,Z396,Z396⟩,⟨(R u92 Z1336 92),(R (R Z5370 u29 29) u93 93),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 Z2309 45),Z6678,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2991,(R Z7675 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4758 u78 78) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5662 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6885 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3252⟩⟩,⟨⟨⟨Z87,Z3683,Z87,Z87⟩,⟨(R u92 Z1033 92),(R (R Z5117 u78 78) u96 96),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1989,(R Z5774 u96 96),Z1989,Z1989⟩,⟨(R u113 Z2713 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z296,Z3880,Z296,Z296⟩,⟨(R u23 Z1168 23),(R Z5189 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2213 43),(R Z6246 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2847,(R (R Z7473 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u12 Z460 12),(R (R (R Z4513 u29 29) u93 93) u96 96),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u92 Z1388 92),Z5438,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2326 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3031 107),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R Z4828 u96 96),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨Z1778,(R (R (R Z5708 u29 29) u93 93) u96 96),Z1778,Z1778⟩,⟨(R u113 Z2549 113),Z6942,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3737,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u30 Z1100 30),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2035,Z5828,Z2035,Z2035⟩,⟨Z2759,(R Z7321 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R Z347 u87 87),(R Z4130 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1239,Z5252,Z1239,Z1239⟩,⟨(R u107 Z2234 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2888 u128 128),(R (R Z7551 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R (R Z4541 u29 29) u93 93),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u30 Z1530 30),Z5496,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2358 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u92 Z3087 92)⟩,⟨⟨Z921,(R Z4863 u96 96),Z921,Z921⟩,⟨Z1841,(R (R Z5725 u29 29) u93 93),Z1841,Z1841⟩,⟨(R u49 Z2591 49),Z7018,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z988 u87 87),(R Z5065 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1888 u104 104),(R (R Z5745 u29 29) u93 93),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2651,(R Z7112 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z206 1),Z3816,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1131,(R Z5159 u78 78),Z1131,Z1131⟩,⟨Z2062,(R Z6078 u104 104),Z2062,Z2062⟩,⟨Z2784,(R (R Z7383 u16 16) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R Z377 u16 16),(R Z4183 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1307,Z5279,Z1307,Z1307⟩,⟨(R u107 Z2274 107),Z6610,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2975,(R (R Z7626 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u45 Z633 45),Z4616,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u23 Z1589 23),(R Z5616 u96 96),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R Z2484 u128 128),(R Z6863 u104 104),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3652,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,(R Z5085 u78 78),Z1018,Z1018⟩,⟨Z1962,(R Z5761 u96 96),Z1962,Z1962⟩,⟨Z2674,(R (R Z7214 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨Z268,Z3859,Z268,Z268⟩,⟨(R u23 Z1154 23),(R Z5176 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2176,(R (R Z6166 u64 64) u128 128),Z2176,Z2176⟩,⟨Z2830,Z7418,Z2830,Z2830⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z4426 u29 29) u93 93),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u92 Z1347 92),(R Z5374 u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2313 109),(R (R Z6698 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2995,Z7683,Z2995,Z2995⟩⟩,⟨⟨Z756,(R Z4764 u78 78),Z756,Z756⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5667 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6901 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3691,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1042,(R Z5121 u78 78),Z1042,Z1042⟩,⟨(R Z1993 u104 104),(R Z5778 u96 96),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u113 Z2720 113),(R Z7294 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨(R u23 Z1205 23),(R (R Z5197 u29 29) u93 93),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u43 Z2221 43),(R Z6278 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2859,Z7479,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4518 u29 29) u93 93),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u92 Z1394 92),(R (R (R Z5454 u29 29) u93 93) u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2330 45),(R Z6767 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3041 107),(R (R Z7831 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4849 u29 29) u93 93) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,(R (R (R Z5712 u29 29) u93 93) u96 96),Z1782,Z1782⟩,⟨(R u113 Z2553 113),(R Z6965 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3394⟩⟩,⟨⟨⟨Z164,Z3759,Z164,Z164⟩,⟨(R u30 Z1104 30),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R Z2044 u104 104),Z5958,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2768,(R Z7328 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R Z351 u87 87),(R (R (R Z4146 u29 29) u78 78) u93 93),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1248 u87 87) u96 96),(R (R Z5260 u29 29) u93 93),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u107 Z2241 107),Z6390,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z7563 u64 64) u128 128),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4545 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1534 30),Z5592,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6811,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3105⟩,⟨⟨Z926,(R Z4867 u96 96),Z926,Z926⟩,⟨Z1850,(R (R Z5729 u29 29) u93 93),Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z7027,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3603,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,(R Z5069 u78 78),Z993,Z993⟩,⟨(R u109 Z1918 109),(R (R Z5749 u29 29) u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2662,(R (R (R Z7162 u64 64) u104 104) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z227 65),Z3827,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R Z5164 u78 78),Z1140,Z1140⟩,⟨Z2066,Z6094,Z2066,Z2066⟩,⟨Z2795,(R Z7388 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z381,(R (R Z4211 u29 29) u93 93),Z381,Z381⟩,⟨Z1315,(R (R Z5341 u29 29) u93 93),Z1315,Z1315⟩,⟨(R u45 Z2298 45),Z6646,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2983,Z7662,Z2983,Z2983⟩⟩,⟨⟨(R u30 Z677 30),Z4680,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1617,(R (R Z5654 u29 29) u93 93),Z1617,Z1617⟩,⟨(R u113 Z2506 113),(R Z6869 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3658,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1024 92),(R (R (R Z5091 u29 29) u78 78) u93 93),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1967,(R Z5766 u96 96),Z1967,Z1967⟩,⟨Z2678,(R (R Z7237 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z277,Z3863,Z277,Z277⟩,⟨(R u23 Z1158 23),(R Z5180 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2201,Z6186,Z2201,Z2201⟩,⟨(R Z2837 u87 87),Z7429,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u1 Z420 1),Z4456,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1358 u94 94),(R Z5378 u96 96),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2317 109),(R Z6715 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2999,(R Z7797 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z773,(R Z4774 u96 96),Z773,Z773⟩,⟨Z1755,(R Z5671 u96 96),Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R Z6920 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (R Z5127 u29 29) u78 78) u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2006,(R Z5783 u96 96),Z2006,Z2006⟩,⟨Z2734,(R Z7302 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u23 Z320 23),(R Z3980 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1209 23),(R (R Z5211 u29 29) u93 93),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u43 Z2225 43),Z6302,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2864 u64 64),(R (R Z7485 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z505,(R (R Z4528 u29 29) u93 93),Z505,Z505⟩,⟨(R u92 Z1443 92),(R (R Z5458 u29 29) u93 93),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u45 Z2334 45),(R Z6777 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3047,(R (R (R Z7841 u64 64) u104 104) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4854 u29 29) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1815 107),(R (R (R Z5716 u29 29) u93 93) u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),Z6974,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3418⟩⟩,⟨⟨⟨Z180,Z3763,Z180,Z180⟩,⟨(R u30 Z1109 30),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2050,Z5998,Z2050,Z2050⟩,⟨Z2772,(R Z7339 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z356,(R Z4153 u78 78),Z356,Z356⟩,⟨Z1254,(R (R Z5265 u29 29) u93 93),Z1254,Z1254⟩,⟨(R u43 Z2245 43),Z6450,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2930 113),Z7574,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4550 u29 29) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1538 30),(R (R Z5604 u29 29) u93 93),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6817 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z932,Z4879,Z932,Z932⟩,⟨Z1859,(R (R Z5733 u29 29) u93 93),Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3543,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z954 23),Z4900,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1873,(R (R Z5738 u29 29) u93 93),Z1873,Z1873⟩,⟨Z2639,(R Z7060 u16 16),Z2639,Z2639⟩⟩,⟨⟨Z190,Z3773,Z190,Z190⟩,⟨Z1114,(R (R Z5152 u78 78) u96 96),Z1114,Z1114⟩,⟨Z2055,Z6022,Z2055,Z2055⟩,⟨Z2777,(R Z7373 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z365,(R Z4166 u78 78),Z365,Z365⟩,⟨Z1284,(R Z5270 u96 96),Z1284,Z1284⟩,⟨(R u43 Z2250 43),Z6486,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2959,Z7613,Z2959,Z2959⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4566 u96 96),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1572,(R Z5609 u96 96),Z1572,Z1572⟩,⟨(R Z2456 u64 64),Z6825,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,(R (R Z5078 u78 78) u96 96),Z1002,Z1002⟩,⟨Z1939,(R Z5754 u96 96),Z1939,Z1939⟩,⟨Z2667,(R Z7180 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1146 u94 94),(R Z5169 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6137,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u23 Z2807 23),Z7399,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z390,(R (R Z4272 u29 29) u93 93),Z390,Z390⟩,⟨(R u30 Z1326 30),(R (R Z5367 u29 29) u93 93),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 Z2306 45),(R Z6666 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2988,Z7669,Z2988,Z2988⟩⟩,⟨⟨(R Z746 u16 16),(R Z4755 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R Z5659 u29 29) u93 93),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2511 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1030 92),(R Z5099 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1986,(R Z5771 u96 96),Z1986,Z1986⟩,⟨(R u49 Z2693 49),(R Z7278 u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨(R u23 Z1165 23),(R Z5186 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2206,Z6222,Z2206,Z2206⟩,⟨Z2843,(R (R Z7467 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4471 u29 29) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1384 u28 28),(R (R Z5432 u29 29) u93 93),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2323 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3016 43),(R (R Z7811 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),Z4795,(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨Z1772,Z5699,Z1772,Z1772⟩,⟨(R u49 Z2530 49),Z6934,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,(R Z5133 u78 78),Z1096,Z1096⟩,⟨Z2021,Z5802,Z2021,Z2021⟩,⟨Z2754,(R (R Z7314 u16 16) u104 104),Z2754,Z2754⟩⟩,⟨⟨Z335,Z4036,Z335,Z335⟩,⟨Z1218,Z5242,Z1218,Z1218⟩,⟨(R u107 Z2230 107),Z6334,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2873,(R (R Z7511 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4535 u29 29) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u96 96),(R (R Z5463 u29 29) u93 93),(R (R u92 (R Z1462 u76 76) 92) u96 96),(R (R u92 (R Z1462 u76 76) 92) u96 96)⟩,⟨(R u45 Z2339 45),Z6786,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3076 u28 28)⟩,⟨⟨Z906,(R Z4859 u96 96),Z906,Z906⟩,⟨Z1833,(R (R Z5722 u29 29) u93 93),Z1833,Z1833⟩,⟨(R u49 Z2578 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z984 u87 87),(R (R (R Z5062 u29 29) u78 78) u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1885 u104 104),(R (R Z5742 u29 29) u93 93),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2647,Z7087,Z2647,Z2647⟩⟩,⟨⟨Z194,Z3800,Z194,Z194⟩,⟨Z1125,(R (R Z5156 u78 78) u96 96),Z1125,Z1125⟩,⟨Z2059,Z6046,Z2059,Z2059⟩,⟨Z2781,(R Z7378 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R Z374 u16 16),(R Z4176 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1304,(R Z5274 u96 96),Z1304,Z1304⟩,⟨(R u107 Z2270 107),Z6522,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2968,(R Z7619 u104 104),Z2968,Z2968⟩⟩,⟨⟨Z618,(R Z4572 u96 96),Z618,Z618⟩,⟨(R u23 Z1580 23),(R Z5613 u96 96),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2474,(R Z6857 u104 104),Z2474,Z2474⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1015 u28 28),(R Z5082 u78 78),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1955,(R Z5758 u96 96),Z1955,Z1955⟩,⟨Z2671,Z7200,Z2671,Z2671⟩⟩,⟨⟨Z262,Z3849,Z262,Z262⟩,⟨(R u23 Z1151 23),(R Z5173 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6154,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2819,Z7411,Z2819,Z2819⟩⟩,⟨⟨Z400,(R (R Z4326 u29 29) u93 93),Z400,Z400⟩,⟨(R u92 Z1337 92),(R (R Z5371 u29 29) u93 93),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 Z2310 45),Z6682,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2992,(R (R (R Z7677 u64 64) u104 104) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z752,(R Z4759 u78 78),Z752,Z752⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5664 u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2515 113),Z6889,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1034,(R Z5118 u78 78),Z1034,Z1034⟩,⟨(R Z1990 u104 104),(R Z5775 u96 96),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u113 Z2714 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3881,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1173 23),(R Z5190 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u43 Z2214 43),(R (R Z6270 u16 16) u104 104),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2852,(R Z7474 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z463 12),(R (R (R Z4514 u29 29) u93 93) u96 96),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u92 Z1389 92),Z5440,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2327 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3033 107),Z7823,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),Z4833,(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨Z1779,(R (R (R Z5709 u29 29) u93 93) u96 96),Z1779,Z1779⟩,⟨(R u113 Z2550 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3738,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1101,(R (R (R Z5140 u29 29) u78 78) u93 93),Z1101,Z1101⟩,⟨Z2038,Z5838,Z2038,Z2038⟩,⟨Z2762,(R Z7324 u16 16),Z2762,Z2762⟩⟩,⟨⟨Z348,(R Z4142 u78 78),Z348,Z348⟩,⟨Z1240,Z5253,Z1240,Z1240⟩,⟨(R u107 Z2235 107),Z6370,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2889 u104 104),(R Z7552 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z4542 u29 29) u93 93),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u30 Z1531 30),Z5507,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2360 109),Z6794,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u92 Z3093 92)⟩,⟨⟨Z922,(R Z4864 u96 96),Z922,Z922⟩,⟨Z1843,(R (R Z5726 u29 29) u93 93),Z1843,Z1843⟩,⟨(R u113 Z2602 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R Z5066 u78 78),Z989,Z989⟩,⟨(R Z1889 u104 104),(R (R Z5746 u29 29) u93 93),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2659,(R (R Z7117 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z221 65),Z3817,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1133,(R Z5161 u78 78),Z1133,Z1133⟩,⟨Z2063,Z6082,Z2063,Z2063⟩,⟨Z2785,(R (R Z7384 u16 16) u104 104),Z2785,Z2785⟩⟩,⟨⟨(R Z378 u16 16),(R Z4184 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u30 Z1312 30),Z5299,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u107 Z2276 107),Z6634,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2976,(R (R Z7629 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u109 Z657 109),Z4644,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1590 23),Z5630,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R (R Z2485 u104 104) u128 128),Z6864,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1019,(R Z5086 u78 78),Z1019,Z1019⟩,⟨Z1964,(R Z5763 u96 96),Z1964,Z1964⟩,⟨Z2675,Z7215,Z2675,Z2675⟩⟩,⟨⟨Z270,Z3860,Z270,Z270⟩,⟨(R u23 Z1155 23),(R Z5177 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2177,(R Z6170 u16 16),Z2177,Z2177⟩,⟨Z2834,Z7419,Z2834,Z2834⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z4428 u29 29) u93 93),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u92 Z1348 92),(R Z5375 u96 96),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2314 109),Z6702,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2996,(R (R Z7684 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z758,(R Z4765 u78 78),Z758,Z758⟩,⟨Z1731,(R Z5668 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2519 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1067 u29 29),(R Z5124 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1994,(R Z5779 u96 96),Z1994,Z1994⟩,⟨(R u113 Z2725 113),(R Z7295 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3885,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1206 23),(R Z5198 u96 96),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2222 43),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2861 u64 64),Z7480,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z478,(R (R Z4520 u29 29) u93 93),Z478,Z478⟩,⟨(R u92 Z1395 92),(R (R Z5455 u29 29) u93 93),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2331 45),(R Z6771 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3042 107),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4850 u29 29) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,(R (R (R Z5713 u29 29) u93 93) u96 96),Z1784,Z1784⟩,⟨(R u113 Z2554 113),Z6966,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3395⟩⟩,⟨⟨⟨Z173,Z3760,Z173,Z173⟩,⟨Z1105,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1105,Z1105⟩,⟨(R Z2046 u104 104),Z5962,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2769,(R Z7330 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4147 u29 29) u78 78) u93 93),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1249 u87 87) u96 96),(R (R Z5262 u29 29) u93 93),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨Z2242,Z6394,Z2242,Z2242⟩,⟨(R u49 Z2902 49),Z7570,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4546 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1535 30),(R (R (R Z5598 u29 29) u93 93) u96 96),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6812 u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z927,Z4868,Z927,Z927⟩,⟨Z1853,(R (R Z5730 u29 29) u93 93),Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,(R Z5070 u78 78),Z995,Z995⟩,⟨(R u109 Z1924 109),(R (R Z5750 u29 29) u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2663,(R (R Z7166 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z231 65),Z3828,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1142 u94 94),(R Z5165 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2067,(R (R Z6098 u64 64) u128 128),Z2067,Z2067⟩,⟨(R u23 Z2796 23),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z382,(R (R Z4212 u29 29) u93 93),Z382,Z382⟩,⟨Z1316,(R Z5342 u96 96),Z1316,Z1316⟩,⟨(R u45 Z2299 45),(R (R Z6650 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2984,Z7663,Z2984,Z2984⟩⟩,⟨⟨(R u30 Z679 30),Z4688,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R Z5655 u29 29) u93 93),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2507 113),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3660,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1026 92),(R Z5093 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1969,(R Z5767 u96 96),Z1969,Z1969⟩,⟨Z2679,Z7246,Z2679,Z2679⟩⟩,⟨⟨Z283,Z3864,Z283,Z283⟩,⟨(R u23 Z1160 23),(R Z5181 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2202,Z6190,Z2202,Z2202⟩,⟨(R Z2838 u87 87),Z7430,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u1 Z423 1),Z4458,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1360,(R Z5380 u96 96),Z1360,Z1360⟩,⟨(R u109 Z2319 109),Z6719,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3005 43),Z7798,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z774,(R (R Z4788 u29 29) u93 93),Z774,Z774⟩,⟨Z1768,Z5678,Z1768,Z1768⟩,⟨(R u49 Z2526 49),(R (R Z6926 u16 16) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3713,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1091 u87 87),(R (R Z5128 u78 78) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2008,(R Z5784 u96 96),Z2008,Z2008⟩,⟨Z2737,(R Z7303 u16 16),Z2737,Z2737⟩⟩,⟨⟨Z328,Z4004,Z328,Z328⟩,⟨(R u23 Z1210 23),Z5216,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2226 107),Z6306,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2865 u64 64),(R (R Z7487 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4530 u29 29) u93 93),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u92 Z1448 92),(R (R Z5459 u29 29) u93 93),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2335 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3052,(R (R Z7845 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4855 u29 29) u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1818 107),(R (R Z5718 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),Z6975,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3432⟩⟩,⟨⟨⟨Z183,Z3764,Z183,Z183⟩,⟨(R u30 Z1110 30),(R (R Z5148 u78 78) u96 96),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2051,Z6002,Z2051,Z2051⟩,⟨Z2773,(R Z7341 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z357,(R Z4154 u78 78),Z357,Z357⟩,⟨(R Z1275 u29 29),(R (R Z5266 u29 29) u93 93),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6466,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2942,(R (R Z7577 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4552 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1539 30),(R (R Z5605 u29 29) u93 93),(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6821,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z933,Z4884,Z933,Z933⟩,⟨Z1861,(R (R Z5734 u29 29) u93 93),Z1861,Z1861⟩,⟨(R u113 Z2617 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R Z5057 u78 78),Z970,Z970⟩,⟨Z1879,(R (R Z5739 u29 29) u93 93),Z1879,Z1879⟩,⟨Z2642,(R (R Z7062 u16 16) u104 104),Z2642,Z2642⟩⟩,⟨⟨(R Z191 u76 76),Z3774,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u30 Z1115 30),(R (R Z5153 u78 78) u96 96),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2056,(R (R Z6026 u64 64) u128 128),Z2056,Z2056⟩,⟨Z2778,(R Z7374 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z366,(R Z4168 u78 78),Z366,Z366⟩,⟨Z1296,(R Z5271 u96 96),Z1296,Z1296⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6506,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2960,Z7614,Z2960,Z2960⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R Z4569 u96 96),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u23 Z1577 23),(R Z5610 u96 96),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R Z2457 u16 16),(R (R Z6828 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,(R Z5079 u78 78),Z1005,Z1005⟩,⟨Z1943,(R Z5755 u96 96),Z1943,Z1943⟩,⟨Z2668,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z244,Z3843,Z244,Z244⟩,⟨(R Z1147 u94 94),(R Z5170 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6138,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2815,(R Z7405 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z391,Z4307,Z391,Z391⟩,⟨Z1327,(R (R Z5368 u29 29) u93 93),Z1327,Z1327⟩,⟨(R u45 Z2307 45),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2989,(R (R Z7672 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z747 u16 16),(R Z4756 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1627 30),(R (R Z5660 u29 29) u93 93),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2512 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,(R Z5101 u78 78),Z1031,Z1031⟩,⟨Z1987,(R Z5772 u96 96),Z1987,Z1987⟩,⟨(R u113 Z2708 113),(R Z7279 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3876,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1166 23),(R Z5187 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2211 43),Z6226,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2844,Z7469,Z2844,Z2844⟩⟩,⟨⟨Z455,(R (R Z4472 u29 29) u93 93),Z455,Z455⟩,⟨(R Z1385 u28 28),Z5435,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2324 109),(R Z6732 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3018 43),(R (R Z7816 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R (R Z4802 u29 29) u93 93),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨Z1773,Z5700,Z1773,Z1773⟩,⟨(R u49 Z2531 49),(R Z6940 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3339⟩⟩,⟨⟨⟨Z139,Z3733,Z139,Z139⟩,⟨(R u30 Z1097 30),(R Z5136 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2022,Z5818,Z2022,Z2022⟩,⟨Z2756,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨Z341,Z4044,Z341,Z341⟩,⟨Z1219,(R (R Z5247 u29 29) u93 93),Z1219,Z1219⟩,⟨(R u107 Z2232 107),Z6338,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2879,Z7539,Z2879,Z2879⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4536 u29 29) u93 93),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u96 96),Z5475,(R (R u92 (R Z1464 u76 76) 92) u96 96),(R (R u92 (R Z1464 u76 76) 92) u96 96)⟩,⟨(R u109 Z2356 109),Z6788,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z908,(R Z4860 u96 96),Z908,Z908⟩,⟨Z1837,(R (R Z5723 u29 29) u93 93),Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z7012,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z985 u87 87),(R (R Z5063 u78 78) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1886 u104 104),(R (R Z5743 u29 29) u93 93),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2648,(R (R Z7094 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z195 1),Z3810,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,(R Z5157 u78 78),Z1127,Z1127⟩,⟨Z2060,Z6054,Z2060,Z2060⟩,⟨Z2782,(R Z7379 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R Z375 u16 16),(R Z4178 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1305 u93 93),(R Z5275 u96 96),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2271 107),Z6526,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2971,(R (R (R Z7622 u64 64) u104 104) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R u45 Z622 45),(R Z4574 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u23 Z1581 23),(R Z5614 u96 96),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6858,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3189⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1016,(R Z5083 u78 78),Z1016,Z1016⟩,⟨Z1956,(R Z5759 u96 96),Z1956,Z1956⟩,⟨Z2672,(R (R Z7201 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z263,Z3854,Z263,Z263⟩,⟨(R u23 Z1152 23),(R Z5174 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2155,Z6158,Z2155,Z2155⟩,⟨Z2821,Z7416,Z2821,Z2821⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4328 u29 29) u93 93),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1341,(R (R Z5372 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u45 Z2311 45),Z6690,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2993,Z7678,Z2993,Z2993⟩⟩,⟨⟨Z753,(R Z4760 u78 78),Z753,Z753⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5665 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6895 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1035 92),(R Z5119 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R Z1991 u104 104),(R Z5776 u96 96),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u113 Z2718 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3882,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1201,(R Z5191 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2216 43),(R (R Z6272 u16 16) u104 104),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2853,(R Z7475 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4515 u29 29) u93 93) u96 96),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u92 Z1391 92),Z5442,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2328 109),(R Z6764 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3035 107),(R (R Z7826 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4838 u29 29) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1780,(R (R (R Z5710 u29 29) u93 93) u96 96),Z1780,Z1780⟩,⟨(R u113 Z2551 113),Z6959,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3378⟩⟩,⟨⟨⟨Z160,Z3756,Z160,Z160⟩,⟨Z1102,(R (R (R Z5141 u29 29) u78 78) u93 93),Z1102,Z1102⟩,⟨Z2041,Z5843,Z2041,Z2041⟩,⟨Z2763,(R Z7325 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R Z349 u87 87),(R Z4144 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1243,Z5256,Z1243,Z1243⟩,⟨(R u107 Z2238 107),Z6382,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R (R Z7556 u64 64) u104 104) u128 128),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R (R Z4543 u29 29) u93 93),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u30 Z1532 30),(R (R Z5587 u29 29) u93 93),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2361 109),Z6801,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u92 Z3098 92)⟩,⟨⟨Z923,(R Z4865 u96 96),Z923,Z923⟩,⟨Z1847,(R (R Z5727 u29 29) u93 93),Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R Z7023 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,(R Z5067 u78 78),Z990,Z990⟩,⟨Z1890,(R (R Z5747 u29 29) u93 93),Z1890,Z1890⟩,⟨Z2660,Z7149,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1134,(R Z5162 u78 78),Z1134,Z1134⟩,⟨Z2064,Z6086,Z2064,Z2064⟩,⟨Z2786,(R (R Z7386 u16 16) u104 104),Z2786,Z2786⟩⟩,⟨⟨(R Z379 u16 16),Z4194,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u30 Z1313 30),Z5302,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R Z2294 u76 76),Z6638,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2978,(R (R Z7631 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u109 Z659 109),Z4674,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1591,Z5638,Z1591,Z1591⟩,⟨(R (R Z2486 u104 104) u128 128),Z6865,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1020 92),(R Z5087 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1965,(R Z5764 u96 96),Z1965,Z1965⟩,⟨Z2676,(R (R Z7226 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨Z272,Z3861,Z272,Z272⟩,⟨(R u23 Z1156 23),(R Z5178 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2178,Z6174,Z2178,Z2178⟩,⟨(R Z2835 u87 87),(R (R Z7422 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z405 u104 104),(R Z4430 u96 96),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u92 Z1349 92),(R Z5376 u96 96),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2315 109),(R (R Z6706 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2997,(R (R Z7686 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨Z767,(R Z4766 u78 78),Z767,Z767⟩,⟨Z1742,(R Z5669 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2521 113),(R Z6917 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1078,(R Z5125 u78 78),Z1078,Z1078⟩,⟨(R Z1995 u104 104),(R Z5781 u96 96),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u113 Z2726 113),(R Z7299 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z309,Z3886,Z309,Z309⟩,⟨(R u23 Z1207 23),Z5202,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u43 Z2223 43),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2862 u64 64),(R (R Z7482 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z484,(R (R Z4522 u29 29) u93 93),Z484,Z484⟩,⟨Z1412,(R (R Z5456 u29 29) u93 93),Z1412,Z1412⟩,⟨(R u45 Z2332 45),(R (R Z6773 u16 16) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3044 107),(R Z7838 u104 104),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4851 u29 29) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),(R (R (R Z5714 u29 29) u93 93) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z6967,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3397⟩⟩,⟨⟨⟨Z174,Z3761,Z174,Z174⟩,⟨(R u30 Z1106 30),(R (R (R Z5145 u29 29) u78 78) u93 93),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R Z2047 u104 104),Z5970,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2770,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z353,(R (R (R Z4148 u29 29) u78 78) u93 93),Z353,Z353⟩,⟨(R (R Z1251 u87 87) u96 96),(R (R Z5263 u29 29) u93 93),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u43 Z2243 43),(R (R Z6398 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2921 113),(R Z7572 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4547 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1536 30),(R (R Z5602 u29 29) u93 93),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6813,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u45 Z3117 45)⟩,⟨⟨Z930,Z4876,Z930,Z930⟩,⟨Z1856,(R (R Z5731 u29 29) u93 93),Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z7031,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z996,(R Z5071 u78 78),Z996,Z996⟩,⟨(R u109 Z1925 109),(R (R Z5751 u29 29) u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2664,(R (R Z7169 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1143 u94 94),(R Z5166 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2068,Z6102,Z2068,Z2068⟩,⟨(R u23 Z2797 23),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z384,(R Z4214 u96 96),Z384,Z384⟩,⟨Z1317,(R (R Z5352 u29 29) u93 93),Z1317,Z1317⟩,⟨(R u45 Z2300 45),(R Z6654 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2985,(R (R Z7666 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u30 Z688 30),Z4704,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R Z5656 u29 29) u93 93),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2508 113),Z6874,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,(R Z5094 u78 78),Z1027,Z1027⟩,⟨Z1975,(R Z5768 u96 96),Z1975,Z1975⟩,⟨Z2680,(R (R Z7247 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,⟨(R u23 Z1161 23),(R Z5182 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2203,Z6206,Z2203,Z2203⟩,⟨(R Z2839 u87 87),(R (R Z7433 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4466,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1381 u28 28),(R Z5381 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2320 109),Z6724,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3009 43),(R (R Z7802 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z775,(R Z4789 u96 96),Z775,Z775⟩,⟨Z1769,Z5685,Z1769,Z1769⟩,⟨(R u49 Z2527 49),(R Z6927 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1093 u93 93),(R Z5129 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2017,(R Z5786 u96 96),Z2017,Z2017⟩,⟨Z2746,(R Z7304 u16 16),Z2746,Z2746⟩⟩,⟨⟨Z330,(R (R Z4008 u29 29) u93 93),Z330,Z330⟩,⟨(R u23 Z1211 23),(R (R Z5236 u29 29) u93 93),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2227 107),Z6318,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2866 u64 64),(R (R Z7500 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4532 u29 29) u93 93),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u92 Z1454 92),(R (R Z5460 u29 29) u93 93),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u45 Z2336 45),Z6779,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3073 u64 64),(R (R Z7847 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z883,(R (R Z4856 u29 29) u93 93),Z883,Z883⟩,⟨(R u107 Z1819 107),(R (R Z5719 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2574,(R Z6976 u104 104),Z2574,Z2574⟩,Z3433⟩⟩,⟨⟨⟨Z186,Z3765,Z186,Z186⟩,⟨Z1111,(R (R Z5149 u78 78) u96 96),Z1111,Z1111⟩,⟨Z2052,Z6010,Z2052,Z2052⟩,⟨Z2774,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z359,(R Z4156 u78 78),Z359,Z359⟩,⟨Z1278,(R (R Z5267 u29 29) u93 93),Z1278,Z1278⟩,⟨(R u43 Z2247 43),(R Z6470 u104 104),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2946,Z7608,Z2946,Z2946⟩⟩,⟨⟨(R Z559 u76 76),(R Z4554 u96 96),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u30 (R Z1540 u29 29) 30),(R (R Z5606 u29 29) u93 93),(R u30 (R Z1540 u29 29) 30),(R u30 (R Z1540 u29 29) 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6822,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z934,Z4885,Z934,Z934⟩,⟨Z1862,(R (R Z5735 u29 29) u93 93),Z1862,Z1862⟩,⟨Z2626,Z7041,Z2626,Z2626⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3557,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R Z5060 u78 78),Z971,Z971⟩,⟨Z1883,(R (R Z5740 u29 29) u93 93),Z1883,Z1883⟩,⟨Z2645,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R Z192 u76 76),Z3794,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1122,(R (R Z5154 u78 78) u96 96),Z1122,Z1122⟩,⟨Z2057,Z6034,Z2057,Z2057⟩,⟨Z2779,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z369,(R Z4170 u78 78),Z369,Z369⟩,⟨(R Z1301 u93 93),(R Z5272 u96 96),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6514,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2962,(R (R Z7617 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4570 u96 96),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1578,(R Z5611 u96 96),Z1578,Z1578⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6838 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u30 Z3165 30)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1008,(R Z5080 u78 78),Z1008,Z1008⟩,⟨Z1949,(R Z5756 u96 96),Z1949,Z1949⟩,⟨Z2669,Z7190,Z2669,Z2669⟩⟩,⟨⟨Z247,Z3847,Z247,Z247⟩,⟨(R u23 Z1149 23),(R Z5171 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6142,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2816,Z7406,Z2816,Z2816⟩⟩,⟨⟨Z393,Z4308,Z393,Z393⟩,⟨(R u92 Z1335 92),(R (R Z5369 u29 29) u93 93),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2308 45),Z6674,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2990,(R Z7673 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4757 u29 29) u78 78) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5661 u29 29) u93 93),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),Z6884,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1032 92),(R (R (R Z5116 u29 29) u78 78) u93 93),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1988,(R Z5773 u96 96),Z1988,Z1988⟩,⟨(R u113 Z2712 113),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3878,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1167 23),(R Z5188 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2212 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2846,Z7470,Z2846,Z2846⟩⟩,⟨⟨Z459,Z4492,Z459,Z459⟩,⟨(R u92 Z1387 92),Z5437,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2325 109),(R Z6742 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3028 107),(R Z7819 u104 104),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R Z4827 u29 29) u93 93),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1774,Z5701,Z1774,Z1774⟩,⟨(R u49 Z2532 49),Z6941,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3352⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,⟨Z1098,(R (R (R (R Z5138 u29 29) u78 78) u93 93) u96 96),Z1098,Z1098⟩,⟨Z2034,Z5819,Z2034,Z2034⟩,⟨Z2757,(R Z7320 u16 16),Z2757,Z2757⟩⟩,⟨⟨Z344,(R Z4122 u78 78),Z344,Z344⟩,⟨Z1221,(R Z5248 u96 96),Z1221,Z1221⟩,⟨(R u107 Z2233 107),(R (R Z6346 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7545 u64 64) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z512,(R (R Z4540 u29 29) u93 93),Z512,Z512⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u96 96),Z5478,(R (R u92 (R Z1465 u76 76) 92) u96 96),(R (R u92 (R Z1465 u76 76) 92) u96 96)⟩,⟨(R u109 Z2357 109),Z6789,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z920,(R Z4861 u96 96),Z920,Z920⟩,⟨Z1840,(R (R Z5724 u29 29) u93 93),Z1840,Z1840⟩,⟨(R u49 Z2588 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R Z5064 u78 78),Z986,Z986⟩,⟨Z1887,(R (R Z5744 u29 29) u93 93),Z1887,Z1887⟩,⟨Z2650,Z7099,Z2650,Z2650⟩⟩,⟨⟨(R u1 Z200 1),Z3813,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1128,(R Z5158 u78 78),Z1128,Z1128⟩,⟨Z2061,Z6074,Z2061,Z2061⟩,⟨Z2783,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z376,(R Z4182 u78 78),Z376,Z376⟩,⟨(R Z1306 u93 93),(R Z5276 u96 96),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2273 107),(R Z6606 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2973,Z7623,Z2973,Z2973⟩⟩,⟨⟨(R u45 Z627 45),(R Z4578 u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1582,(R Z5615 u96 96),Z1582,Z1582⟩,⟨(R Z2483 u104 104),(R (R Z6862 u64 64) u128 128),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1017 92),(R Z5084 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1959,(R Z5760 u96 96),Z1959,Z1959⟩,⟨Z2673,Z7203,Z2673,Z2673⟩⟩,⟨⟨Z267,Z3858,Z267,Z267⟩,⟨(R u23 Z1153 23),(R Z5175 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2175,Z6162,Z2175,Z2175⟩,⟨Z2827,(R Z7417 u104 104),Z2827,Z2827⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z4425 u29 29) u93 93),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1342,(R Z5373 u96 96),Z1342,Z1342⟩,⟨(R u45 Z2312 45),Z6694,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2994,(R (R Z7681 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z755,(R Z4761 u78 78),Z755,Z755⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5666 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1038,(R Z5120 u78 78),Z1038,Z1038⟩,⟨(R Z1992 u104 104),(R Z5777 u96 96),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u113 Z2719 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3883,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1203 23),(R Z5192 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2219 43),(R Z6274 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2856,(R (R (R Z7478 u64 64) u104 104) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z4516 u29 29) u93 93) u96 96),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u92 Z1392 92),(R (R Z5443 u29 29) u93 93),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2329,(R Z6766 u16 16),Z2329,Z2329⟩,⟨(R u107 Z3037 107),(R (R Z7829 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4847,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,(R (R (R Z5711 u29 29) u93 93) u96 96),Z1781,Z1781⟩,⟨(R u113 Z2552 113),Z6963,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3758,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u30 Z1103 30),(R (R (R Z5142 u29 29) u78 78) u93 93),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R Z2043 u104 104),Z5856,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2764,(R Z7327 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R Z350 u87 87),(R (R (R Z4145 u29 29) u78 78) u93 93),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1246,(R (R (R Z5258 u29 29) u93 93) u96 96),Z1246,Z1246⟩,⟨(R u107 Z2239 107),Z6386,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R Z7560 u64 64) u128 128),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R Z4544 u29 29) u93 93),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u30 Z1533 30),(R Z5588 u96 96),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u109 Z2363 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z924,(R Z4866 u96 96),Z924,Z924⟩,⟨Z1849,(R (R Z5728 u29 29) u93 93),Z1849,Z1849⟩,⟨(R u113 Z2604 113),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3598,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,(R Z5068 u78 78),Z992,Z992⟩,⟨(R u45 Z1892 45),(R (R Z5748 u29 29) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2661,(R Z7160 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1137,(R Z5163 u78 78),Z1137,Z1137⟩,⟨Z2065,Z6090,Z2065,Z2065⟩,⟨Z2787,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z380,(R (R Z4209 u29 29) u93 93),Z380,Z380⟩,⟨(R u30 Z1314 30),(R (R Z5316 u29 29) u93 93),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u45 Z2297 45),Z6642,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,Z7660,Z2979,Z2979⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4676,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u23 Z1592 23),(R (R (R Z5653 u29 29) u93 93) u96 96),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2505 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1022,(R Z5089 u78 78),Z1022,Z1022⟩,⟨Z1966,(R Z5765 u96 96),Z1966,Z1966⟩,⟨Z2677,Z7234,Z2677,Z2677⟩⟩,⟨⟨Z276,Z3862,Z276,Z276⟩,⟨(R u23 Z1157 23),(R Z5179 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2179,Z6178,Z2179,Z2179⟩,⟨(R Z2836 u87 87),(R Z7428 u104 104),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4450,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1353,(R Z5377 u96 96),Z1353,Z1353⟩,⟨(R u109 Z2316 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2998,(R (R Z7687 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z772,(R Z4767 u78 78),Z772,Z772⟩,⟨Z1754,(R Z5670 u96 96),Z1754,Z1754⟩,⟨(R u49 Z2523 49),(R Z6919 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5126 u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1996,(R Z5782 u96 96),Z1996,Z1996⟩,⟨Z2731,(R (R Z7301 u16 16) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u23 Z310 23),(R Z3978 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1208 23),Z5209,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2224 43),Z6294,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2863,Z7483,Z2863,Z2863⟩⟩,⟨⟨Z495,(R (R Z4524 u29 29) u93 93),Z495,Z495⟩,⟨(R u92 Z1441 92),(R (R Z5457 u29 29) u93 93),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2333 45),(R Z6774 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u107 Z3045 107),(R (R (R Z7839 u64 64) u104 104) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4853 u29 29) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1807,(R (R (R Z5715 u29 29) u93 93) u96 96),Z1807,Z1807⟩,⟨(R u113 Z2556 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3399⟩⟩,⟨⟨⟨Z179,Z3762,Z179,Z179⟩,⟨Z1107,(R (R (R Z5146 u29 29) u78 78) u93 93),Z1107,Z1107⟩,⟨Z2048,Z5986,Z2048,Z2048⟩,⟨Z2771,(R (R Z7337 u16 16) u104 104),Z2771,Z2771⟩⟩,⟨⟨Z354,(R (R Z4150 u78 78) u96 96),Z354,Z354⟩,⟨(R (R Z1252 u87 87) u96 96),(R (R Z5264 u29 29) u93 93),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨(R u43 Z2244 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2928 113),Z7573,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4548 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1537 30),(R (R Z5603 u29 29) u93 93),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6814,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u45 Z3119 45)⟩,⟨⟨Z931,Z4878,Z931,Z931⟩,⟨Z1858,(R (R Z5732 u29 29) u93 93),Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,(R Z5072 u78 78),Z999,Z999⟩,⟨(R u109 Z1930 109),(R (R Z5752 u29 29) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2665,(R (R Z7171 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1144,(R Z5167 u78 78),Z1144,Z1144⟩,⟨Z2069,Z6110,Z2069,Z2069⟩,⟨(R u23 Z2802 23),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z385,Z4218,Z385,Z385⟩,⟨(R u30 Z1324 30),(R Z5353 u96 96),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 Z2301 45),(R Z6658 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2986,(R Z7667 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R Z693 u16 16),Z4716,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R Z5657 u29 29) u93 93),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u113 Z2509 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,(R Z5096 u78 78),Z1028,Z1028⟩,⟨Z1976,(R Z5769 u96 96),Z1976,Z1976⟩,⟨(R u49 Z2682 49),(R Z7272 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,Z3868,Z286,Z286⟩,⟨(R u23 Z1162 23),(R Z5184 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2204,Z6214,Z2204,Z2204⟩,⟨Z2840,Z7442,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4469 u29 29) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1382 u28 28),Z5408,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2321 109),Z6726,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3011 43),(R Z7803 u104 104),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z776,Z4791,Z776,Z776⟩,⟨Z1770,Z5691,Z1770,Z1770⟩,⟨(R u49 Z2528 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5130 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2018,(R Z5787 u96 96),Z2018,Z2018⟩,⟨Z2748,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z331,Z4016,Z331,Z331⟩,⟨Z1213,(R Z5237 u96 96),Z1213,Z1213⟩,⟨(R u107 Z2228 107),Z6322,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2867,(R Z7506 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4533 u29 29) u93 93),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R u92 (R Z1460 u76 76) 92) u96 96),(R (R Z5461 u29 29) u93 93),(R (R u92 (R Z1460 u76 76) 92) u96 96),(R (R u92 (R Z1460 u76 76) 92) u96 96)⟩,⟨(R u45 Z2337 45),Z6780,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7850 u64 64) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z904,(R (R Z4857 u29 29) u93 93),Z904,Z904⟩,⟨(R u107 Z1827 107),(R (R Z5720 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,Z6977,Z2575,Z2575⟩,Z3434⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3767,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u30 Z1112 30),(R (R Z5150 u78 78) u96 96),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2053,Z6014,Z2053,Z2053⟩,⟨Z2775,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z360,(R Z4158 u78 78),Z360,Z360⟩,⟨(R Z1279 u29 29),(R Z5268 u96 96),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2248 43),Z6474,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2949,(R (R Z7611 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4556 u96 96),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u30 (R Z1544 u29 29) 30),(R (R Z5607 u29 29) u93 93),(R u30 (R Z1544 u29 29) 30),(R u30 (R Z1544 u29 29) 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6823 u104 104),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z936,Z4894,Z936,Z936⟩,⟨Z1863,(R (R Z5736 u29 29) u93 93),Z1863,Z1863⟩,⟨Z2628,(R Z7053 u16 16),Z2628,Z2628⟩,Z3512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32495 ok32495)
