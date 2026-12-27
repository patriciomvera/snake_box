import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s35535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 6567806579146423091212) (lf 57349)) (node (lf 92919941079177) (lf 105563317338136) (lf 1062939679261130788) (lf 92919941079177)) (node (lf 1613893) (lf 1008922871206674460) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 950340894631034892) (lf 16443547845) (lf 16443547845))) (node (node (lf 900803497552822404) (lf 3359063) (lf 6936723447322287325198) (lf 900803497552822404)) (node (lf 61026049810447) (lf 13422362670) (lf 7674692304856976687146) (lf 61026049810447)) (node (lf 100344827885064449117683724) (lf 864783491727212584) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 59930564993069) (lf 1062972118612672548) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 116558434312324) (lf 1597486) (lf 9002803822876323872788) (lf 116558434312324)) (node (lf 34638441930791) (lf 83565970948120) (lf 8707718984583891894322) (lf 34638441930791)) (node (lf 974937) (lf 1117009263874179116) (lf 974937) (lf 974937)) (node (lf 1085498367919587536) (lf 1062972121565462608) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8191210140627843104910) (lf 107212987940894) (lf 97867272749106) (lf 8191210140627843104910)) (node (lf 1548349) (lf 1116976278928293912) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 9150666026733141884986) (lf 2056395) (lf 2056395)) (node (lf 137455329968316) (lf 7674692286165279014920) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 1597587) (lf 3506487) (lf 8560081960708442816524) (lf 1597587)) (node (lf 32438747504683) (lf 13422362652) (lf 9002947946860493013028) (lf 32438747504683)) (node (lf 15503794375) (lf 837756396002181150) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 1004406080392364044) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 3178857) (lf 8560136005003482988558) (lf 13624270987)) (node (lf 62126769446953) (lf 12214845494) (lf 7010564485504485965872) (lf 62126769446953)) (node (lf 8191291231262545068174) (lf 8265042157312772997160) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574767) (lf 950362886877184042) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6715326495144419672198) (lf 15033172035) (lf 8707709960891962720276) (lf 6715326495144419672198)) (node (lf 4362543159) (lf 7822176175558769311768) (lf 1098982770468175928) (lf 4362543159)) (node (lf 2023647) (lf 102263037575214) (lf 2023647) (lf 2023647)) (node (lf 13724918087124272316500) (lf 7674485120582419595272) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1351843) (lf 105564055535662) (lf 1044938478381236284) (lf 1351843)) (node (lf 35738356211759) (lf 1116985074618007580) (lf 35738356211759) (lf 35738356211759)) (node (lf 778271) (lf 8855392024062220468288) (lf 778271) (lf 778271)) (node (lf 8121098305) (lf 7010402336126691033100) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 1071933684510556172) (lf 13221601413)) (node (lf 24741897609229) (lf 116558836432926) (lf 7010609516003201613862) (lf 24741897609229)) (node (lf 99135754527527676485877768) (lf 7084369466302363254814) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608430249) (lf 950349691261059092) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171471) (lf 3195253) (lf 882793497827508244) (lf 1171471)) (node (lf 837769598262853778) (lf 12885934144) (lf 8707709976285125509168) (lf 837769598262853778)) (node (lf 123709085573321) (lf 123151745138732) (lf 123709085573321) (lf 123709085573321)) (node (lf 131407344877774) (lf 950363986791481392) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 972861642219094152) (lf 878304192119652376) (lf 855774099891798052) (lf 972861642219094152)) (node (lf 66524816023593) (lf 1080947480969199640) (lf 8781532987974186729532) (lf 66524816023593)) (node (lf 8120901657) (lf 123153758814254) (lf 8120901657) (lf 8120901657)) (node (lf 16577880247) (lf 6272631650169745866760) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811084653856798556166) (lf 1008911880586788928) (lf 8560036937906308562980) (lf 88859811084653856798556166)) (node (lf 96114251527134608856891438) (lf 5100650524) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 106994141370981130044981282) (lf 1008916276150272072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 9002677717688710758412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3375437) (lf 8781587004781436207116) (lf 13356032135)) (node (lf 90673421238059478307651596) (lf 11275321384) (lf 801734195918815274) (lf 90673421238059478307651596)) (node (lf 8560262142083443769480) (lf 1080950779504328734) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 1004393987374891044) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 3178881) (lf 6936723450620822208532) (lf 10403094675)) (node (lf 4094107669) (lf 131955220676686) (lf 9003083061446384140336) (lf 4094107669)) (node (lf 1990867) (lf 105558217064492) (lf 1990867) (lf 1990867)) (node (lf 7584194609) (lf 122608163455032) (lf 7584194609) (lf 7584194609))) (node (node (lf 10478020865789331144716) (lf 123156241842204) (lf 792727003643379754) (lf 10478020865789331144716)) (node (lf 103916399648939) (lf 864774699795087384) (lf 103916399648939) (lf 103916399648939)) (node (lf 679963) (lf 954863185017077814) (lf 679963) (lf 679963)) (node (lf 2056315) (lf 8781415865796572561416) (lf 2056315) (lf 2056315))) (node (node (lf 26940786663433) (lf 1008919579315667022) (lf 8707655926492527198244) (lf 26940786663433)) (node (lf 4362575929) (lf 1008908577555300380) (lf 4362575929) (lf 4362575929)) (node (lf 8929278100447367282850) (lf 1008922873220038740) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 6567779557548658819084) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 7231889365801174908940) (lf 1138821)) (node (lf 128104447402121) (lf 116558433779736) (lf 7231970443788607258660) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 1117015860944044060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 950349690724188172) (lf 7449944167) (lf 7449944167))) (node (node (lf 900812294652502148) (lf 3391835) (lf 8560054940210190172174) (lf 900812294652502148)) (node (lf 61027123585039) (lf 15033172014) (lf 9002857878166480322602) (lf 61027123585039)) (node (lf 61028331806795) (lf 6863008542915004121128) (lf 61028331806795) (lf 61028331806795)) (node (lf 13429734148749317144620) (lf 1099000915631702052) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1677910023) (lf 13087752250) (lf 7674647256766074994708) (lf 1677910023)) (node (lf 93696104730989123407855638) (lf 83567984214040) (lf 9003056040948131495986) (lf 93696104730989123407855638)) (node (lf 581655) (lf 123153758814252) (lf 581655) (lf 581655)) (node (lf 1085497268139327664) (lf 5239505895649074839560) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 123705863954585) (lf 900827139132686376) (lf 1044932980823097394) (lf 123705863954585)) (node (lf 4094124061) (lf 819741997224149020) (lf 4094124061) (lf 4094124061)) (node (lf 6510321749) (lf 7600959383852160712768) (lf 6510321749) (lf 6510321749)) (node (lf 8523833455) (lf 7674701293364533772296) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 801717703244398604) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 15033171996) (lf 9003074047650059616292) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 1080950779504066590) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 1062965519932293132) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 3309929) (lf 8781505941087655018510) (lf 1155085)) (node (lf 11216124835161333661736) (lf 116560715481146) (lf 9002812845468741419056) (lf 11216124835161333661736)) (node (lf 1712209) (lf 92367433072680) (lf 1712209) (lf 1712209)) (node (lf 69826438094895) (lf 1004417077522071594) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10330573011789929414664) (lf 16107724912) (lf 9002866873271107174420) (lf 10330573011789929414664)) (node (lf 35737953558569) (lf 819738698689380376) (lf 1062977062656868408) (lf 35737953558569)) (node (lf 2023575) (lf 105561572507694) (lf 2023575) (lf 2023575)) (node (lf 16712114405) (lf 6936642379230459625480) (lf 16712114405) (lf 16712114405))) (node (node (lf 1351717) (lf 13087260718) (lf 1062953976402378814) (lf 1351717)) (node (lf 69823350956079) (lf 102258474057756) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843297) (lf 9150593972437638709312) (lf 1843297) (lf 1843297)) (node (lf 14167666968140198969408) (lf 720657313635139596) (lf 14167666968140198969408) (lf 14167666968140198969408)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7674692288364302270476) (lf 7231862348606289805445)) (node (lf 59926403964941) (lf 10604232734) (lf 8707709970787567370278) (lf 59926403964941)) (node (lf 128106595147913) (lf 7084387480700872769566) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 1004399483859370004) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961448981879698046982) (lf 3424633) (lf 6272631656766815633428) (lf 9961448981879698046982)) (node (lf 8929061901273685835922) (lf 123158724870216) (lf 8707718983484380266544) (lf 8929061901273685835922)) (node (lf 1080987069898670280) (lf 837769590141796396) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946257) (lf 1062965522348212272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080612379) (lf 107212987154460) (lf 1062939682751217700) (lf 2080612379)) (node (lf 1531963) (lf 8264961083723387158552) (lf 8707908141265799938108) (lf 1531963)) (node (lf 14564368537) (lf 8264979114614571089974) (lf 14564368537) (lf 14564368537)) (node (lf 8121131065) (lf 8560027915313891016712) (lf 8121131065) (lf 8121131065))) (node (node (lf 127005875298439) (lf 105564056043584) (lf 6936741473815424745508) (lf 127005875298439)) (node (lf 106115691405471) (lf 136347495284764) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876163) (lf 1080987063388209228) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 792721504743063564) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740061028098481635332) (lf 3490125) (lf 9003074034455920082956) (lf 9740061028098481635332)) (node (lf 26941189349391) (lf 12885426220) (lf 8560090984400371990570) (lf 26941189349391)) (node (lf 99740291179273090748661770) (lf 8855364983772758523934) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960491) (lf 1004399484933111844) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220629) (lf 1335363) (lf 765693304271880212) (lf 1220629)) (node (lf 7852204053) (lf 131955623329876) (lf 936846584397103154) (lf 7852204053)) (node (lf 102762974726248130400632900) (lf 105561572507692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129454063665) (lf 127558314950712) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85837127663780156267462668) (lf 136350381572124) (lf 882798996190953514) (lf 85837127663780156267462668)) (node (lf 138001394393259) (lf 954846689524023320) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608356753915930) (lf 864793391492759610) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 8560081958509419560968) (lf 2056427) (lf 2056427))) (node (node (lf 57727112241161) (lf 116561319805012) (lf 6936777502612443775012) (lf 57727112241161)) (node (lf 106115691421857) (lf 105558217064476) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258181) (lf 1117015861346893920) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 7231862344203410636812) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3227955) (lf 8781415867995595816972) (lf 1138823)) (node (lf 128104984289417) (lf 10201579544) (lf 8781496945983028166692) (lf 128104984289417)) (node (lf 1026937276696404162) (lf 136347898544156) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040927463) (lf 1004396184787566604) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033271307) (lf 3318163) (lf 6936777490517815869454) (lf 5033271307)) (node (lf 26941189365801) (lf 102266795671606) (lf 8707746001783609655338) (lf 26941189365801)) (node (lf 100949364644900102929465358) (lf 837761898123837480) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429734148748914294828) (lf 122606687027238) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 3691241495) (lf 13087801408) (lf 846758097833099284) (lf 3691241495)) (node (lf 100617327796375) (lf 1116976278524887064) (lf 882808885621522488) (lf 100617327796375)) (node (lf 1827033) (lf 837769590141796398) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 6493884492663606050824) (lf 16443662515) (lf 16443662515))) (node (node (lf 123156108132504) (lf 1080971124227833896) (lf 104464342564920) (lf 123156108132504)) (node (lf 4094009373) (lf 1116979577059786780) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 9150485886046581620800) (lf 6241820701) (lf 6241820701)) (node (lf 115457101795695841518534718) (lf 8707800026287440527368) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3162431) (lf 8707664920497642422284) (lf 4630618117)) (node (lf 128654337392778) (lf 92369580261406) (lf 6936741474914936373286) (lf 128654337392778)) (node (lf 57729259986953) (lf 837756396002197534) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 1004392886386851854) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887797112474035109892) (lf 3244397) (lf 738678309751390228) (lf 9887797112474035109892)) (node (lf 16107700401) (lf 12483280954) (lf 1044931877552980016) (lf 16107700401)) (node (lf 53331750412361) (lf 9150593959243499175976) (lf 53331750412361) (lf 53331750412361)) (node (lf 110621361578709332567638062) (lf 1098994318964588586) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 88520954929301) (lf 1335422) (lf 8781713109969049321492) (lf 88520954929301)) (node (lf 66524279136281) (lf 954846689523761176) (lf 1099009158747635768) (lf 66524279136281)) (node (lf 5973385289) (lf 136347495530542) (lf 5973385289) (lf 5973385289)) (node (lf 1117027414004498644) (lf 765699906710355976) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 125905424130181) (lf 1008913531129298998) (lf 1098986071956291652) (lf 125905424130181)) (node (lf 69823216705591) (lf 123151745122332) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013431976714764496) (lf 1116998269160849472) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195139) (lf 6567707499954620760076) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 9002857861673805905932) (lf 2617368583)) (node (lf 33538393350157) (lf 105564391079976) (lf 6936768498711723900970) (lf 33538393350157)) (node (lf 128106595131529) (lf 864777994974527518) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 1062965520469164052) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927828394254614662) (lf 3219847) (lf 6936714443421567451156) (lf 927828394254614662)) (node (lf 7852204083) (lf 13825065036) (lf 8707800048277673082928) (lf 7852204083)) (node (lf 1080987069898670280) (lf 1080963973643681836) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856913457) (lf 1099000916437008432) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3959676955) (lf 13086605340) (lf 792724804620124198) (lf 3959676955)) (node (lf 34638576115755) (lf 7822257240352062128152) (lf 9003074060844199149628) (lf 34638576115755)) (node (lf 16711885001) (lf 7822284278442500816950) (lf 16711885001) (lf 16711885001)) (node (lf 136905775554793) (lf 7674593206973476683784) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8486322021408760414342) (lf 1008916280780783688) (lf 8707628904894762926116) (lf 8486322021408760414342)) (node (lf 864796144299327646) (lf 900819985864507420) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892547) (lf 131949851967564) (lf 1892547) (lf 1892547)) (node (lf 3522841) (lf 882793497290637324) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740205152083657170950) (lf 3457359) (lf 747685508603494414) (lf 9740205152083657170950)) (node (lf 34637904994319) (lf 14227767340) (lf 855777391849963562) (lf 34637904994319)) (node (lf 44535388921925) (lf 9150593953745941037086) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 122606552809508) (lf 15906726059) (lf 15906726059))) (node (node (lf 5704491029) (lf 548892) (lf 9002776801278559600660) (lf 5704491029)) (node (lf 7852040213) (lf 136354475212896) (lf 1098976173398360114) (lf 7852040213)) (node (lf 134704470204565) (lf 123151745384492) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 1004407183125233724) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551960982613777399830) (lf 819744752982736926) (lf 801737501433020464) (lf 10551960982613777399830)) (node (lf 138001528610987) (lf 83571340050456) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056413) (lf 102263037722682) (lf 2056413) (lf 2056413)) (node (lf 16846332141) (lf 846751500763332616) (lf 16846332141) (lf 16846332141))) (node (node (lf 31338833158153) (lf 131954482593904) (lf 8707664933691781955620) (lf 31338833158153)) (node (lf 106115624304800) (lf 1116998268757737500) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852564549) (lf 950352988990685192) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 8781388846397831544844) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3522869) (lf 6936768482219049484300) (lf 1204363)) (node (lf 1044928033423917192) (lf 376860) (lf 9002866882067200196644) (lf 1044928033423917192)) (node (lf 1026937276495052932) (lf 8264898036627138740254) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 116007872430092) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 3490145) (lf 1098956382189060110) (lf 11476770955)) (node (lf 62126769446959) (lf 116560447045686) (lf 9003074050948594499626) (lf 62126769446959)) (node (lf 131405666967695) (lf 8265006128515753967656) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 950357389318963242) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 13826023502) (lf 1071938082557067284) (lf 10671546515)) (node (lf 1107989974220161190) (lf 8264852997332330070040) (lf 1071960072789655608) (lf 1107989974220161190)) (node (lf 1728711) (lf 864793387331960878) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 720654014831771656) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 102265520603180) (lf 129753110380600) (lf 303139)) (node (lf 35738356244535) (lf 92364077334556) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810645) (lf 105561572606016) (lf 1810645) (lf 1810645)) (node (lf 8523751521) (lf 6051171644292049518604) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 11074084997) (lf 3326271) (lf 882782497342423052) (lf 11074084997)) (node (lf 33538393350187) (lf 102265185058846) (lf 6936777503711955402790) (lf 33538393350187)) (node (lf 57729796874249) (lf 1080950779504082974) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 1004407180038225934) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9463480452) (lf 3260783) (lf 801728704534691860) (lf 9463480452)) (node (lf 3691405331) (lf 116561118134336) (lf 7010609521500759752752) (lf 3691405331)) (node (lf 62127843418185) (lf 1116985075021316136) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080995317913796814) (lf 116010288349232) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 119307817394313) (lf 89620398571544) (lf 792723705108496420) (lf 119307817394313)) (node (lf 3825541145) (lf 83571339788312) (lf 9002866895261339729980) (lf 3825541145)) (node (lf 8120967257) (lf 1080980466318344238) (lf 8120967257) (lf 8120967257)) (node (lf 8523800631) (lf 1044923083607834632) (lf 8523800631) (lf 8523800631))) (node (node (lf 125355399856260) (lf 1080966176089964602) (lf 6272640672762163413028) (lf 125355399856260)) (node (lf 34638307647519) (lf 100059182383132) (lf 34638307647519) (lf 34638307647519)) (node (lf 843877) (lf 109959619117128) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 7674512144379207122956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3424585) (lf 8781505939988143390732) (lf 11208302727)) (node (lf 59927477723173) (lf 116559507521576) (lf 8560081977201117233194) (lf 59927477723173)) (node (lf 8560262142083443769540) (lf 8265042151815214858270) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8855486620552901755048) (lf 116009886548010) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 927828394254614662) (lf 3408255) (lf 8781388850795878055956) (lf 927828394254614662)) (node (lf 3422855189) (lf 16643981388) (lf 8781695110963702595632) (lf 3422855189)) (node (lf 942163) (lf 1080966172666970156) (lf 942163) (lf 942163)) (node (lf 7584194665) (lf 1062965522482430002) (lf 7584194665) (lf 7584194665))) (node (node (lf 12550627475) (lf 107215269134364) (lf 1044926383753330726) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 7379562404179991855128) (lf 8781695128555888640080) (lf 94905178124558541550600218)) (node (lf 761939) (lf 900819989488533558) (lf 761939) (lf 761939)) (node (lf 136905708437720) (lf 765686707202113544) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 31338833174565) (lf 123158389325900) (lf 792723698129174564) (lf 31338833174565)) (node (lf 4362592317) (lf 1116992771199516700) (lf 4362592317) (lf 4362592317)) (node (lf 1925283) (lf 9150666037728258162766) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 1098966279404814348) (lf 3473693) (lf 3473693)))) (node (node (node (lf 92919001325701) (lf 3424597) (lf 1071944681774759950) (lf 92919001325701)) (node (lf 25841409253391) (lf 1032236) (lf 1062942977796014122) (lf 25841409253391)) (node (lf 59928820162573) (lf 1116979577463177246) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 1004407181514620964) (lf 16846250155) (lf 16846250155))) (node (node (lf 954846693886673028) (lf 13087604776) (lf 7010555462912068419604) (lf 954846693886673028)) (node (lf 11363716799950965997588) (lf 16644030584) (lf 8781496953679609561138) (lf 11363716799950965997588)) (node (lf 9002984002601856041108) (lf 1008919572671741996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856721) (lf 1071979319478042684) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 105014166282383) (lf 1008895937332641822) (lf 1044931881311469616) (lf 105014166282383)) (node (lf 9224227824150620029082) (lf 9150593950447406153752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826971) (lf 954865384040333370) (lf 1826971) (lf 1826971)) (node (lf 16443613373) (lf 1062924286098341896) (lf 16443613373) (lf 16443613373))) (node (node (lf 57728186064937) (lf 10200907800) (lf 855774093315080228) (lf 57728186064937)) (node (lf 581699) (lf 123151745384476) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 950362884595482632) (lf 15638241445) (lf 15638241445)) (node (lf 3195179) (lf 747674507715854348) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 155659) (lf 3457325) (lf 765688906225369100) (lf 155659)) (node (lf 128104447402149) (lf 109961363914776) (lf 1071946878650089508) (lf 128104447402149)) (node (lf 46734412161093) (lf 1080980466318344220) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 1004384090159480844) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812293645844612) (lf 3424599) (lf 6494019603950962294798) (lf 900812293645844612)) (node (lf 34637770711055) (lf 622638) (lf 8560136020396645777450) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 1008898681950552104) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 1071972720797663268) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1237015) (lf 12214362166) (lf 801722101290909716) (lf 1237015)) (node (lf 34638307680295) (lf 819738698689249304) (lf 9002866889763781591090) (lf 34638307680295)) (node (lf 729111) (lf 116556688949292) (lf 729111) (lf 729111)) (node (lf 1085498367919587504) (lf 1071979320820219984) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8191210140627843072142) (lf 878301994170105896) (lf 846774597218435122) (lf 8191210140627843072142)) (node (lf 4362575931) (lf 756691601501437980) (lf 4362575931) (lf 4362575931)) (node (lf 1663131) (lf 1080966173606936634) (lf 1663131) (lf 1663131)) (node (lf 137455329837244) (lf 8560136001704948105224) (lf 137455329837244) (lf 137455329837244)))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 8707655913298387664908) (lf 7158066364012550996100)) (node (lf 25841543503883) (lf 622620) (lf 8707908128071660404772) (lf 25841543503883)) (node (lf 15503843527) (lf 900806791724892190) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 950363984375562252) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 3211625) (lf 8707709957593427836942) (lf 11476885643)) (node (lf 91882494649641645491191848) (lf 105565599039546) (lf 8560090987698906873904) (lf 91882494649641645491191848)) (node (lf 8781650092566125297806) (lf 9150485872852442087464) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856700463) (lf 1004406082405629994) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1253401) (lf 15033983072) (lf 9002857866071852417044) (lf 1253401)) (node (lf 3825655849) (lf 8264898033328603856920) (lf 1062957271447273528) (lf 3825655849)) (node (lf 1826967) (lf 105558217064494) (lf 1826967) (lf 1826967)) (node (lf 16712114419) (lf 8781289765007005958152) (lf 16712114419) (lf 16712114419))) (node (node (lf 1368227) (lf 116561319460910) (lf 1062952876890751036) (lf 1368227)) (node (lf 35738356211743) (lf 92367432777756) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843423) (lf 9150539929242110165056) (lf 1843423) (lf 1843423)) (node (lf 8120967233) (lf 8559928838321111941132) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 1098955282677432332) (lf 11074183301)) (node (lf 59926403964965) (lf 123155906297886) (lf 7231970444888118886438) (lf 59926403964965)) (node (lf 99135754527527676485861384) (lf 819741998700740638) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803301) (lf 1004392886789505044) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 43432789794827) (lf 3252619) (lf 1044923084413141012) (lf 43432789794827)) (node (lf 1089973376620322978) (lf 13422395464) (lf 8781496952580097933360) (lf 1089973376620322978)) (node (lf 132505178595529) (lf 131948911902764) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974385) (lf 1004407182319927344) (lf 1974385) (lf 1974385))) (node (node (lf 972865490711134344) (lf 954870333587488792) (lf 882795697656070180) (lf 972865490711134344)) (node (lf 66524816023577) (lf 1116976278525034520) (lf 8560226102284798001212) (lf 66524816023577)) (node (lf 15101272277) (lf 1117024657037197358) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 6493992579054663139336) (lf 16577781943) (lf 16577781943))) (node (node (lf 88859811120682653817520134) (lf 1008913531800387648) (lf 6494019616045590200356) (lf 88859811120682653817520134)) (node (lf 96114251527134608856891422) (lf 116553870065692) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 1892581) (lf 1080973870188331080) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 738678309214519308) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3391821) (lf 8707908114877520871436) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 376876) (lf 6936777505910978658346) (lf 90673421238059478307602444)) (node (lf 8560262142083443753096) (lf 1116979577060163614) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 950352990869733412) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 3211649) (lf 7010510426915794632724) (lf 12013707411)) (node (lf 7852236857) (lf 136353267253326) (lf 846774590507515954) (lf 7852236857)) (node (lf 1728659) (lf 954868679756480556) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 116011630624824) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10478164980977407000588) (lf 123158389325852) (lf 801734202898137130) (lf 10478164980977407000588)) (node (lf 103916399648923) (lf 8265042148516679974936) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007691) (lf 9150593966940080570422) (lf 1007691) (lf 1007691)) (node (lf 8523833403) (lf 792708304966385672) (lf 8523833403) (lf 8523833403))) (node (node (lf 57727649128487) (lf 113262784921678) (lf 8781442902787499622436) (lf 57727649128487)) (node (lf 4362543153) (lf 1080966172666970140) (lf 4362543153) (lf 4362543153)) (node (lf 1876069) (lf 1080980467258097748) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 738667308461096972) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 7674611223571009454092) (lf 1204357)) (node (lf 97318121808009) (lf 123155503644696) (lf 7674692301558441803812) (lf 97318121808009)) (node (lf 97926681115943859833552900) (lf 123153758814236) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 738667311078342668) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3440987) (lf 9002776797980024717326) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 16107044910) (lf 8560145027595900534826) (lf 91276186993368266130636814)) (node (lf 61028331806735) (lf 8264961092519480180776) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 950352991003951142) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3691192343) (lf 12885426211) (lf 8707664924895688933396) (lf 3691192343)) (node (lf 93696104703966975552176150) (lf 954846689523630104) (lf 8781713126461723738162) (lf 93696104703966975552176150)) (node (lf 974871) (lf 1117024657037197356) (lf 974871) (lf 974871)) (node (lf 1990771) (lf 720652915320127496) (lf 1990771) (lf 1990771))) (node (node (lf 123708011454623) (lf 1008913530189774888) (lf 1062947379332612146) (lf 123708011454623)) (node (lf 33539064438813) (lf 954849988058529820) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321741) (lf 7822320312737077985344) (lf 6510321741) (lf 6510321741)) (node (lf 8523833407) (lf 8781505937789120135176) (lf 8523833407) (lf 8523833407)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 6936777489418304241676) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 16107044892) (lf 9003083054849314373668) (lf 90068884532267569981440010)) (node (lf 1646665) (lf 1116979577059901470) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 1062972117002059788) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42333143932939) (lf 3342697) (lf 9002866869972572291086) (lf 42333143932939)) (node (lf 132504104607913) (lf 123157785346106) (lf 846773490995888176) (lf 132504104607913)) (node (lf 44535523156041) (lf 8855392010868080934952) (lf 44535523156041) (lf 44535523156041)) (node (lf 110621361578709332567834702) (lf 1044951123436044330) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10330573028832560988180) (lf 16643981379) (lf 8707908119275567382548) (lf 10330573028832560988180)) (node (lf 35737953558553) (lf 837753097467297816) (lf 1071984262045827128) (lf 35737953558553)) (node (lf 9076798002143725928598) (lf 1008916274136809518) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712114389) (lf 7674512142180183867400) (lf 16712114389) (lf 16712114389))) (node (node (lf 3020234789) (lf 837769597188259894) (lf 1098982773421408318) (lf 3020234789)) (node (lf 69823350956063) (lf 109955994976284) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 1008911878103760960) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1729448235124916288) (lf 6051198665889813790732) (lf 1729448235124916288) (lf 1729448235124916288)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 8560136003903971360780) (lf 1006706695)) (node (lf 33538393350181) (lf 11274649640) (lf 8781496947082539794470) (lf 33538393350181)) (node (lf 128107132035269) (lf 8264979101420431556638) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 116008409301012) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961593105863866925062) (lf 3449251) (lf 6493992585651732906004) (lf 9961593105863866925062)) (node (lf 4094107699) (lf 131954818023496) (lf 9002866888664269963312) (lf 4094107699)) (node (lf 123159329751240) (lf 864791188308672556) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856946225) (lf 1062972119417978928) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1946378259) (lf 10939105308) (lf 1071946882005975076) (lf 1946378259)) (node (lf 34638710399027) (lf 9150404799263056248856) (lf 8781695117560772362300) (lf 34638710399027)) (node (lf 15101272265) (lf 9150422830154240180278) (lf 15101272265) (lf 15101272265)) (node (lf 66528306077753) (lf 6494001586253917896712) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 819747502366670982) (lf 107215269642304) (lf 7010528450110397169700) (lf 819747502366670982)) (node (lf 106115691372703) (lf 8456093724) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876131) (lf 1117015860944044108) (lf 1876131) (lf 1876131)) (node (lf 3408153) (lf 87970325921804) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205143286557491204) (lf 3359055) (lf 6936642382528994508814) (lf 9740205143286557491204)) (node (lf 61026184060971) (lf 13422362668) (lf 8707664936990316838954) (lf 61026184060971)) (node (lf 15772278987) (lf 927828393113272350) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 950357388916310052) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946361877) (lf 10201096216) (lf 6936741465019331723284) (lf 1946361877)) (node (lf 4093943829) (lf 136353669906516) (lf 1044932977064607794) (lf 4093943829)) (node (lf 102762089264516544363790356) (lf 1008916274136809516) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7583965233) (lf 129756532932664) (lf 7583965233) (lf 7583965233))) (node (node (lf 10478164998020038557708) (lf 136352529055772) (lf 1044928582776586282) (lf 10478164998020038557708)) (node (lf 105015911276715) (lf 1008889885857775640) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827037) (lf 900822188511789114) (lf 1827037) (lf 1827037)) (node (lf 2056379) (lf 8707655911099364409352) (lf 2056379) (lf 2056379))) (node (node (lf 31339370061861) (lf 1080987068958376032) (lf 7010564478907416199204) (lf 31339370061861)) (node (lf 106115691323553) (lf 954868679756480540) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258149) (lf 1117024657439916144) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 7674584201973245181964) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 9002776796880513089548) (lf 1204359)) (node (lf 792726454291169416) (lf 10603446300) (lf 9002857874867945439268) (lf 792726454291169416)) (node (lf 954873085387358340) (lf 756691601904173086) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577798375) (lf 950356287794053132) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 3375457) (lf 9002812826777043746830) (lf 2885804043)) (node (lf 35737416622125) (lf 105565330604086) (lf 8707800044979138199594) (lf 35737416622125)) (node (lf 100949364644900102929432590) (lf 7379562412976084877352) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177963) (lf 1004407181648838694) (lf 16175177963) (lf 16175177963))) (node (node (lf 10671562903) (lf 13422362691) (lf 855765297222058004) (lf 10671562903)) (node (lf 135801968418983) (lf 83571339657240) (lf 936852081955274808) (lf 135801968418983)) (node (lf 1777863) (lf 1008906378532012078) (lf 1777863) (lf 1777863)) (node (lf 16577880243) (lf 630578718380752904) (lf 16577880243) (lf 16577880243))) (node (node (lf 1008911880453079192) (lf 107213659029544) (lf 107762877497400) (lf 1008911880453079192)) (node (lf 12953559227) (lf 86869874556956) (lf 12953559227) (lf 12953559227)) (node (lf 6241755165) (lf 900825487046672448) (lf 6241755165) (lf 6241755165)) (node (lf 8523817073) (lf 8781587002582412951560) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 4630683653) (lf 3211583) (lf 9002812825677532119052) (lf 4630683653)) (node (lf 1053944578863022218) (lf 10603560990) (lf 792724797640802342) (lf 1053944578863022218)) (node (lf 57729796874309) (lf 864777994169073694) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487591464) (lf 1004396184921784334) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9887797121271134789636) (lf 3309933) (lf 747685509006147604) (lf 9887797121271134789636)) (node (lf 131954281685160) (lf 109964048269376) (lf 1062946276330897456) (lf 131954281685160)) (node (lf 62127843434569) (lf 1008898683964227624) (lf 62127843434569) (lf 62127843434569)) (node (lf 110621361574202983892762670) (lf 1099000916034355242) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 88520954929289) (lf 1032259) (lf 9003074038853966594068) (lf 88520954929289)) (node (lf 4362543145) (lf 1008889885857513496) (lf 8560145037491505184828) (lf 4362543145)) (node (lf 8120901717) (lf 8456339502) (lf 8120901717) (lf 8120901717)) (node (lf 2023543) (lf 792721504474628104) (lf 2023543) (lf 2023543))) (node (node (lf 92370051022980) (lf 100066497904694) (lf 1062977066146562152) (lf 92370051022980)) (node (lf 34638576082975) (lf 131948911886364) (lf 34638576082975) (lf 34638576082975)) (node (lf 1013431976714764448) (lf 927851479636213832) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3252619) (lf 666609714423037964) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 7674701295563557027852) (lf 4765048839)) (node (lf 59927477755949) (lf 109962437656616) (lf 7010555475006696325162) (lf 59927477755949)) (node (lf 128107668971721) (lf 9150449838557864919070) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835670185) (lf 1062972117538930708) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113259295359110) (lf 3416479) (lf 7010501419716539875348) (lf 113259295359110)) (node (lf 4094058533) (lf 14227767372) (lf 8781587024572645507120) (lf 4094058533)) (node (lf 131956429430984) (lf 1116992771199516716) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584211025) (lf 116010422566962) (lf 7584211025) (lf 7584211025))) (node (node (lf 10671579283) (lf 100066497314844) (lf 801732003874881574) (lf 10671579283)) (node (lf 94902964506261946789871642) (lf 8264979098121896673304) (lf 9003074061943710777406) (lf 94902964506261946789871642)) (node (lf 14564270233) (lf 8265006136212335362102) (lf 14564270233) (lf 14564270233)) (node (lf 136905641238745) (lf 8560036922513145774088) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1035927981061849222) (lf 1080973874818842696) (lf 8781415881189735350308) (lf 1035927981061849222)) (node (lf 105565935583390) (lf 100060658843676) (lf 105565935583390) (lf 105565935583390)) (node (lf 1892515) (lf 136347898544204) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 1044923083876270092) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205152083657170948) (lf 3244369) (lf 765699907113009166) (lf 9740205152083657170948)) (node (lf 61027123601455) (lf 15033172012) (lf 882798990016839722) (lf 61027123601455)) (node (lf 42336231399437) (lf 1008893186406088734) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846282987) (lf 950362886474530852) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108257235091) (lf 1597468) (lf 6567833605142233874452) (lf 117108257235091)) (node (lf 11363464596172407341076) (lf 15033417824) (lf 7010609522600271380530) (lf 11363464596172407341076)) (node (lf 9003002018649834406084) (lf 131948912148524) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 1044957721713770556) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613777399822) (lf 837759151492251678) (lf 96767761121328) (lf 10551960982613777399822)) (node (lf 102816351084699) (lf 9150539907251877609496) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810587) (lf 927843786276061242) (lf 1810587) (lf 1810587)) (node (lf 16846332093) (lf 855758700152291336) (lf 16846332093) (lf 16846332093))) (node (node (lf 57728185999397) (lf 136352529105016) (lf 8781451909986754379812) (lf 57728185999397)) (node (lf 106115624206496) (lf 105561572507676) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906709733) (lf 950356287525617672) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 9002749775282748817420) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 7010555458514021908492) (lf 1335435)) (node (lf 1044931881915957384) (lf 12214255644) (lf 9002893903664964468772) (lf 1044931881915957384)) (node (lf 5302198343) (lf 9150341752166807830558) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 122604942196748) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3514795) (lf 7010609502809062080526) (lf 13624254603)) (node (lf 35737416605737) (lf 123157516910646) (lf 9003083058147849257002) (lf 35737416605737)) (node (lf 113813078204559) (lf 8855301938875533361192) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574827) (lf 1004400584847409194) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12282159251) (lf 14228414548) (lf 1098959680723943444) (lf 12282159251)) (node (lf 1107989974220161174) (lf 8855148807692109463576) (lf 1098981670956531768) (lf 1107989974220161174)) (node (lf 2023635) (lf 1008908577555300398) (lf 2023635) (lf 2023635)) (node (lf 8121131123) (lf 6272532570977943535624) (lf 8121131123) (lf 8121131123))) (node (node (lf 319523) (lf 107214866432044) (lf 134151156957240) (lf 319523)) (node (lf 35738356244527) (lf 954855485616750620) (lf 35738356244527) (lf 35738356244527)) (node (lf 794719) (lf 8265069192104676802624) (lf 794719) (lf 794719)) (node (lf 8523751489) (lf 6493893502061884063756) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 936825693676175372) (lf 13221568645)) (node (lf 26941055131661) (lf 105563719991326) (lf 846767993437749286) (lf 26941055131661)) (node (lf 99135754527527676485877828) (lf 1116979577059917854) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404841) (lf 1004417075643023374) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155210) (lf 3285391) (lf 87970862792724) (lf 1155210)) (node (lf 7717969971) (lf 123158187999296) (lf 7231970450385677025328) (lf 7717969971)) (node (lf 62128917192781) (lf 102258474074156) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957436268774) (lf 122607358115888) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 720660063086346376) (lf 107212584615960) (lf 801730904363253796) (lf 720660063086346376)) (node (lf 8120639529) (lf 819738698689396760) (lf 7674728343549600366652) (lf 8120639529)) (node (lf 6510288921) (lf 116556688949294) (lf 6510288921) (lf 6510288921)) (node (lf 16712130803) (lf 1062937482117349384) (lf 16712130803) (lf 16712130803))) (node (node (lf 1368103) (lf 102265521160250) (lf 6494001601647080685604) (lf 1368103)) (node (lf 69823216672815) (lf 102258474074140) (lf 69823216672815) (lf 69823216672815)) (node (lf 876645) (lf 8265069196502723313736) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 8559955859918876213260) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 9002866868873060663308) (lf 11208351879)) (node (lf 59926403915789) (lf 123156577386536) (lf 8707655929791062081578) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 8855337962174994251806) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150634525732254580904) (lf 122608298491966) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1204243) (lf 3441023) (lf 9002749779680795328532) (lf 1204243)) (node (lf 7852154917) (lf 1032268) (lf 9003056039848619868208) (lf 7852154917)) (node (lf 679955) (lf 1116994970222805036) (lf 679955) (lf 679955)) (node (lf 62129722695761) (lf 1062972119552196658) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550627467) (lf 13086851100) (lf 1062940782262845478) (lf 12550627467)) (node (lf 94905178115550791936065562) (lf 7822284261949826400280) (lf 8781713142954398154832) (lf 94905178115550791936065562)) (node (lf 761931) (lf 1008906378532192310) (lf 761931) (lf 761931)) (node (lf 1121531563521933528) (lf 6936741458422261956616) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 22542605918217) (lf 131954482479180) (lf 6936768495413189017636) (lf 22542605918217)) (node (lf 35738356228145) (lf 100064014286876) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990851) (lf 1080977168723214414) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 6125057699778824273932) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110511187370117) (lf 3473749) (lf 6272631653468280750094) (lf 110511187370117)) (node (lf 61026049810471) (lf 12214255662) (lf 1098971775351849002) (lf 61026049810471)) (node (lf 59928551661581) (lf 92362064101416) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 1044951123033391140) (lf 15772246187) (lf 15772246187))) (node (node (lf 116558434312338) (lf 1335340) (lf 8560081965106489327636) (lf 116558434312338)) (node (lf 1499191) (lf 711652306021744664) (lf 9002857882564526833714) (lf 1499191)) (node (lf 9003002017000365523092) (lf 113258154016812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856689) (lf 1062972120357503038) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 105014032031887) (lf 1008913529518686238) (lf 1062946279820984368) (lf 105014032031887)) (node (lf 9224227824150619963546) (lf 1008889887871205400) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728715) (lf 8855446063959214129210) (lf 1728715) (lf 1728715)) (node (lf 16443482301) (lf 1098953083654176776) (lf 16443482301) (lf 16443482301))) (node (node (lf 57727649128457) (lf 10200924184) (lf 882795691481956388) (lf 57727649128457)) (node (lf 1614019) (lf 131948912148508) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 950373879711924232) (lf 16443613413) (lf 16443613413)) (node (lf 3244331) (lf 6936723446222775697420) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506477) (lf 6936741460621285212172) (lf 77978150488493595035746308)) (node (lf 97318121824393) (lf 10201169944) (lf 1098968476816965668) (lf 97318121824393)) (node (lf 46734412128261) (lf 116556688949276) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 122606285062156) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793297612932) (lf 3539287) (lf 765690005736996878) (lf 7379454317793297612932)) (node (lf 61027123585063) (lf 13825065006) (lf 8707709972986590625834) (lf 61027123585063)) (node (lf 100344827939109294114897932) (lf 1116985074618056744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930162339885) (lf 1071979317867429924) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1677910035) (lf 13087719478) (lf 6936777493816350752788) (lf 1677910035)) (node (lf 93694038668630720082395158) (lf 864774695634042904) (lf 8707908135768241799218) (lf 93694038668630720082395158)) (node (lf 680007) (lf 1080987063388209196) (lf 680007) (lf 680007)) (node (lf 1085498367919390896) (lf 1099005866588143720) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8191210140077751713934) (lf 837761900606865448) (lf 855781796473192498) (lf 8191210140077751713934)) (node (lf 35738222026781) (lf 86864371630108) (lf 35738222026781) (lf 35738222026781)) (node (lf 2056347) (lf 1116994970625966138) (lf 2056347) (lf 2056347)) (node (lf 137454792966332) (lf 8707709954294892953608) (lf 137454792966332) (lf 137454792966332)))) (node (node (node (lf 1089541) (lf 3227961) (lf 8781442889593360089100) (lf 1089541)) (node (lf 58827026571307) (lf 13825064988) (lf 9003056033251550101540) (lf 58827026571307)) (node (lf 13893165191) (lf 86866519228446) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 1004407179904008204) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3228009) (lf 8781496933888400261134) (lf 13624500363)) (node (lf 11216124826914795126824) (lf 109963645616186) (lf 8707664940288851722288) (lf 11216124826914795126824)) (node (lf 8781650092566125265038) (lf 900812292907139112) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438324303) (lf 1004407181917274154) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 31337759285257) (lf 16107462768) (lf 8707718968091217477652) (lf 31337759285257)) (node (lf 3825655833) (lf 8855193843688383250456) (lf 1098986069003108408) (lf 3825655833)) (node (lf 2023623) (lf 1008911876090232878) (lf 2023623) (lf 2023623)) (node (lf 136905641320661) (lf 6051198663690790535176) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1400995) (lf 123156241842222) (lf 1071960076145508412) (lf 1400995)) (node (lf 69823350956087) (lf 3087368220) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827023) (lf 954868682575216704) (lf 1827023) (lf 1827023)) (node (lf 7584096321) (lf 8707502790911056789516) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 7010609501709550452748) (lf 13221666949)) (node (lf 33538124898317) (lf 131951999451166) (lf 7674692302657953431590) (lf 33538124898317)) (node (lf 128106595147973) (lf 8264961087021922041886) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 950352989795991572) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 43432789794823) (lf 3375481) (lf 1062937482922655764) (lf 43432789794823)) (node (lf 1089971177395601554) (lf 113263120072776) (lf 9002857881465015205936) (lf 1089971177395601554)) (node (lf 132506252353743) (lf 136347495284780) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 1004417077924724784) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972865490711117960) (lf 1080971123154092056) (lf 936838893184614436) (lf 972865490711117960)) (node (lf 66524279021593) (lf 83571339804696) (lf 8707800054874742849596) (lf 66524279021593)) (node (lf 14564368585) (lf 131949851967534) (lf 14564368585) (lf 14564368585)) (node (lf 2039929) (lf 6567779555349635563528) (lf 2039929) (lf 2039929))) (node (node (lf 100616656707719) (lf 1080971125838446656) (lf 6567806592340562624548) (lf 100616656707719)) (node (lf 96114251522628260181950494) (lf 123151745138716) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1925349) (lf 1008919572671742028) (lf 1925349) (lf 1925349)) (node (lf 3162383) (lf 747685508469276684) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40133852209157) (lf 3440973) (lf 9003056020057410568204) (lf 40133852209157)) (node (lf 26941189349415) (lf 12214255660) (lf 7010564482205951082538) (lf 26941189349415)) (node (lf 1663051) (lf 86869874933790) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1004396186398179364) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013723795) (lf 3244417) (lf 6494019607249497178132) (lf 12013723795)) (node (lf 3825508373) (lf 13825458254) (lf 855781789896474674) (lf 3825508373)) (node (lf 1744981) (lf 1008911876090232876) (lf 1744981) (lf 1744981)) (node (lf 7584161873) (lf 122609505796152) (lf 7584161873) (lf 7584161873))) (node (node (lf 10478164998020038606868) (lf 131952334995484) (lf 93469226237994) (lf 10478164998020038606868)) (node (lf 138001394393267) (lf 9150485864056349065240) (lf 138001394393267) (lf 138001394393267)) (node (lf 614427) (lf 1008906380545622070) (lf 614427) (lf 614427)) (node (lf 8255332411) (lf 6936768480020026228744) (lf 8255332411) (lf 8255332411))) (node (node (lf 31338833174537) (lf 1008922877850550356) (lf 9002803831672416895012) (lf 31338833174537)) (node (lf 11806208975238779568176) (lf 1116994970222805020) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 9150666047623862812768) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 6936714439023520940044) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 8560054939110678544396) (lf 1335429)) (node (lf 128104984289445) (lf 131951596797976) (lf 8560136017098110894116) (lf 128104984289445)) (node (lf 125908377215173) (lf 1117024657037197340) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 1004392886252634124) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3490139) (lf 792711603501269006) (lf 1006739467)) (node (lf 91277957880799342247591950) (lf 16643981358) (lf 8707718980185845383210) (lf 91277957880799342247591950)) (node (lf 100949364644900102929465414) (lf 819747499614322728) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429734148749316948012) (lf 950356289538883622) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 2080563219) (lf 12886237248) (lf 8781451901190661357588) (lf 2080563219)) (node (lf 93696104730989123407757334) (lf 1008889885857382424) (lf 9003074055346641010738) (lf 93696104730989123407757334)) (node (lf 103367511432038938879508502) (lf 131949851967532) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679219) (lf 6051162634893771505672) (lf 7852679219) (lf 7852679219))) (node (node (lf 123708011454617) (lf 1080956277062172707) (lf 1098976176351641650) (lf 123708011454617)) (node (lf 4362575901) (lf 1008893184392282140) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 8265042170506912530496) (lf 6510321693) (lf 6510321693)) (node (lf 8523800687) (lf 7674728314962298044424) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4630585349) (lf 3473723) (lf 7010564465713276665868) (lf 4630585349)) (node (lf 102266058326154) (lf 16643981340) (lf 6494019617145101828134) (lf 102266058326154)) (node (lf 57729259987013) (lf 86869874671646) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820840) (lf 1071979316256817164) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 42333143932933) (lf 3178861) (lf 8707908115977032499214) (lf 42333143932933)) (node (lf 12886352040) (lf 131953878499386) (lf 855780690384846896) (lf 12886352040)) (node (lf 53331750412365) (lf 9150539916047970631720) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332567834670) (lf 1062965521945559082) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 84628054252196339615170568) (lf 16644595832) (lf 8781695095570539806740) (lf 84628054252196339615170568)) (node (lf 31339772715033) (lf 864774695634173976) (lf 1071986461069115448) (lf 31339772715033)) (node (lf 1777753) (lf 109959619084334) (lf 1777753) (lf 1777753)) (node (lf 136905641205973) (lf 738678308946083848) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3020201989) (lf 878307492667850806) (lf 1044942876427747396) (lf 3020201989)) (node (lf 34638576148527) (lf 5100634140) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890896033) (lf 9150666030031676768320) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162371) (lf 6272559594774731063308) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 8707709956493916209164) (lf 2617319431)) (node (lf 26941055082509) (lf 11274666024) (lf 6567833617236861780010) (lf 26941055082509)) (node (lf 114912455598217) (lf 8855274911780210950174) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803273) (lf 950362885400789012) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113810124955787) (lf 3539321) (lf 6567779561946705330196) (lf 113810124955787)) (node (lf 3825623077) (lf 136352864600136) (lf 8707746005082144538672) (lf 3825623077)) (node (lf 131955422773448) (lf 954863182198259756) (lf 131955422773448) (lf 131955422773448)) (node (lf 7584211049) (lf 1071979318672736304) (lf 7584211049) (lf 7584211049))) (node (node (lf 1946378251) (lf 13086588956) (lf 1098968479770247204) (lf 1946378251)) (node (lf 34638710399019) (lf 819738703521300504) (lf 9003056046445689634876) (lf 34638710399019)) (node (lf 16711950553) (lf 837769594705231926) (lf 16711950553) (lf 16711950553)) (node (lf 8121032761) (lf 747672308692598792) (lf 8121032761) (lf 8121032761))) (node (node (lf 1035927981128999074) (lf 109964249628744) (lf 7674611236765148987428) (lf 1035927981128999074)) (node (lf 105015911309471) (lf 837769590141796380) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925351) (lf 123153758814284) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 846764700271607820) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740205152082650513412) (lf 3408207) (lf 7010429358823966933006) (lf 9740205152082650513412)) (node (lf 26941189316623) (lf 622636) (lf 9002812842170206535722) (lf 26941189316623)) (node (lf 13893197963) (lf 954849990877544478) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 1004400584444756004) (lf 16846266603) (lf 16846266603))) (node (node (lf 46731190542357) (lf 13087473688) (lf 7010528441314304147476) (lf 46731190542357)) (node (lf 7852236837) (lf 14228111444) (lf 1062947375842525234) (lf 7852236837)) (node (lf 102762974726248130400632852) (lf 1080973869248479276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 129757338239032) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 10939777052) (lf 1062942981286101034) (lf 1302559)) (node (lf 105015911276699) (lf 1080947480969445400) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810643) (lf 1008908577555447866) (lf 1810643) (lf 1810643)) (node (lf 16846315707) (lf 6936777487219280986120) (lf 16846315707) (lf 16846315707))) (node (node (lf 26940786647049) (lf 1117015865977405536) (lf 7231925407792333471780) (lf 26940786647049)) (node (lf 106115557105825) (lf 1008911876090232860) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852630117) (lf 1004380791356112904) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 8560027917512914272268) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 6567833600744187363340) (lf 1335431)) (node (lf 1044931881915957412) (lf 11274616860) (lf 7674701308757696561188) (lf 1044931881915957412)) (node (lf 1026930679425286276) (lf 6715371534432717832222) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 1004399483322499084) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3408225) (lf 846754799298215950) (lf 9597722763)) (node (lf 62125695688749) (lf 109963377180726) (lf 8707908131370195288106) (lf 62125695688749)) (node (lf 100949364644899552838074382) (lf 864783492532666408) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177957) (lf 950356289807319082) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268893319) (lf 13423370312) (lf 936830091722686484) (lf 10268893319)) (node (lf 135802505322663) (lf 6715326495137909162008) (lf 1044938474622779448) (lf 135802505322663)) (node (lf 2023641) (lf 1116992771199516718) (lf 2023641) (lf 2023641)) (node (lf 16846315699) (lf 6936606350433440595976) (lf 16846315699) (lf 16846315699))) (node (node (lf 123158188531870) (lf 100066497314860) (lf 114359947362360) (lf 123158188531870)) (node (lf 12886450362) (lf 864783491727163420) (lf 12886450362) (lf 12886450362)) (node (lf 15101305045) (lf 1008911876090331200) (lf 15101305045) (lf 15101305045)) (node (lf 8523817057) (lf 9002947931467330224136) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 9463472261) (lf 3244351) (lf 846753699786588172) (lf 9463472261)) (node (lf 1053944578863022218) (lf 10603577374) (lf 6936768496512700645414) (lf 1053944578863022218)) (node (lf 44535120437257) (lf 86866519244830) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205353373736) (lf 1004399483456716814) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9463480452) (lf 3162479) (lf 765699907515662356) (lf 9463480452)) (node (lf 1466419) (lf 12885524544) (lf 1071953475719856176) (lf 1466419)) (node (lf 62128917192783) (lf 9150666016837537234984) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 950357389721616432) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88520954912905) (lf 1597566) (lf 747687708834709540) (lf 88520954912905)) (node (lf 4362543129) (lf 1080947480969183256) (lf 8707718990081450033212) (lf 4362543129)) (node (lf 5973385241) (lf 113258154016814) (lf 5973385241) (lf 5973385241)) (node (lf 8523817079) (lf 87970057486344) (lf 8523817079) (lf 8523817079))) (node (node (lf 125355601207458) (lf 107214598553654) (lf 1099005863165591656) (lf 125355601207458)) (node (lf 69823216705583) (lf 136347495268380) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976714698912) (lf 1008916274136842312) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293443) (lf 6936642381429482881036) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 8560145011103226118156) (lf 9597689991)) (node (lf 59926672416781) (lf 11274911784) (lf 7231916403891613597738) (lf 59926672416781)) (node (lf 128107132035209) (lf 864777998329970718) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063176) (lf 116009483894820) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113260302033034) (lf 3359103) (lf 7674584206371291693076) (lf 113260302033034)) (node (lf 4094058517) (lf 15033172044) (lf 9002947953457562779696) (lf 4094058517)) (node (lf 696403) (lf 100064014286892) (lf 696403) (lf 696403)) (node (lf 7584210993) (lf 122607492333618) (lf 7584210993) (lf 7584210993))) (node (node (lf 10671579275) (lf 107214597963804) (lf 91270202982438) (lf 10671579275)) (node (lf 94905178124558541550665770) (lf 9150422813661565763608) (lf 9003083069142965534782) (lf 94905178124558541550665770)) (node (lf 16711884953) (lf 9150449851752004452406) (lf 16711884953) (lf 16711884953)) (node (lf 1121531563521933528) (lf 6494019600652427411464) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1384489) (lf 113262784528460) (lf 9002776810074652622884) (lf 1384489)) (node (lf 105565935550622) (lf 954863182198259740) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990891) (lf 8855446074954330406990) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 1062937482385784844) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92919001325703) (lf 3375445) (lf 792721504877281294) (lf 92919001325703)) (node (lf 61026184060943) (lf 16107044908) (lf 936842186350592042) (lf 61026184060943)) (node (lf 59928820162629) (lf 9150666011339979096094) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 1004406082002976804) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235077) (lf 10603749406) (lf 792714902036152340) (lf 117108257235077)) (node (lf 11363716799950966112276) (lf 136355548954736) (lf 8560136024794692288562) (lf 11363716799950966112276)) (node (lf 8117540287063797563540) (lf 136347495530540) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074417) (lf 1062965523153518652) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613777367054) (lf 878307491057238046) (lf 846773497706807344) (lf 10551960982613777367054)) (node (lf 7010609527555859234970) (lf 954846692342661144) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827019) (lf 8265096210403906191418) (lf 1827019) (lf 1827019)) (node (lf 16846266557) (lf 936823494652919816) (lf 16846266557) (lf 16846266557))) (node (node (lf 57727112224777) (lf 10200776728) (lf 9002812838871671652388) (lf 57727112224777)) (node (lf 106115489988768) (lf 1080973869248479260) (lf 106115489988768) (lf 106115489988768)) (node (lf 16443580645) (lf 1004399483054063624) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 6272640659568023879692) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597579) (lf 3408183) (lf 7231916387398939181068) (lf 1597579)) (node (lf 1044931881915941000) (lf 12482723868) (lf 8707800041680603316260) (lf 1044931881915941000)) (node (lf 98531217785703672605851654) (lf 756691607272882206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 846753701330124812) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403045515) (lf 3162467) (lf 7231970431693979353102) (lf 10403045515)) (node (lf 62125695672361) (lf 131953610063926) (lf 801737494453698608) (lf 62125695672361)) (node (lf 131405532717199) (lf 9150449844055423057960) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574823) (lf 116009885696042) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12282224791) (lf 14228676692) (lf 7010609506107596963860) (lf 12282224791)) (node (lf 1107986125593821334) (lf 9150296712871999160344) (lf 1044939574134423608) (lf 1107986125593821334)) (node (lf 1728663) (lf 1080966172666970158) (lf 1728663) (lf 1728663)) (node (lf 8121131093) (lf 6936615357632695353352) (lf 8121131093) (lf 8121131093))) (node (node (lf 352291) (lf 123156241842220) (lf 855787294031331388) (lf 352291)) (node (lf 35738356244511) (lf 1008898681950502940) (lf 35738356244511) (lf 35738356244511)) (node (lf 778319) (lf 8855365002464456196160) (lf 778319) (lf 778319)) (node (lf 8523620417) (lf 639588116658765836) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 1044912086343680012) (lf 10000375941)) (node (lf 59926672416811) (lf 109961766567966) (lf 1044926379994841126) (lf 59926672416811)) (node (lf 99135164195684672269221896) (lf 86869874688030) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915977) (lf 1044957718626762766) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9463480452) (lf 3342703) (lf 846764700808478740) (lf 9463480452)) (node (lf 92487031319406406267060242) (lf 131954281152576) (lf 7674692308155511570480) (lf 92487031319406406267060242)) (node (lf 62128917192777) (lf 105557411610668) (lf 62128917192777) (lf 62128917192777)) (node (lf 131957436268750) (lf 950362887279837232) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 7969714099905612644488) (lf 89620398587928) (lf 90170691354660) (lf 7969714099905612644488)) (node (lf 8120639513) (lf 954846689523777560) (lf 8560172059089269456956) (lf 8120639513)) (node (lf 8120901705) (lf 1080987063388209198) (lf 8120901705) (lf 8120901705)) (node (lf 16712130791) (lf 1098966279136378888) (lf 16712130791) (lf 16712130791))) (node (node (lf 30239724216359) (lf 107214866989114) (lf 747687701855387684) (lf 30239724216359)) (node (lf 69823216672799) (lf 105557411610652) (lf 69823216672799) (lf 69823216672799)) (node (lf 876647) (lf 8855365006862502707272) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 8707529812508821061644) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3539273) (lf 8560226075896518934540) (lf 13355835527)) (node (lf 59927477723149) (lf 131952670539816) (lf 8781442906086034505770) (lf 59927477723149)) (node (lf 8560226109437932765320) (lf 900806795349000222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579047833768) (lf 116012436684880) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3422724115) (lf 3473791) (lf 6494001592850987663380) (lf 3422724115)) (node (lf 7852154901) (lf 116562057658446) (lf 8781713125362212110384) (lf 7852154901)) (node (lf 1745107) (lf 102263037575212) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 1098994319501459506) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 837756402512576650) (lf 116559171977244) (lf 1071947981517602854) (lf 837756402512576650)) (node (lf 105016045559987) (lf 8265006119719660945432) (lf 8781713156148537688168) (lf 105016045559987)) (node (lf 1007709) (lf 100064014467126) (lf 1007709) (lf 1007709)) (node (lf 136905708339416) (lf 7010528434717234380808) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 57727112241189) (lf 136352529055820) (lf 7010555471708161441828) (lf 57727112241189)) (node (lf 4362592313) (lf 900822184887795740) (lf 4362592313) (lf 4362592313)) (node (lf 1990819) (lf 1117005965742243918) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 6272631652368769122316) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110512261243017) (lf 3490133) (lf 6936714440123032567822) (lf 110512261243017)) (node (lf 34637770743823) (lf 12482723886) (lf 7010609518202224869418) (lf 34637770743823)) (node (lf 100344827939109294114947140) (lf 819747494782418984) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 1044957720103157796) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954846693886673028) (lf 1597484) (lf 8707655917696434176020) (lf 954846693886673028)) (node (lf 34638441930803) (lf 756688302966538264) (lf 7674701316454277955634) (lf 34638441930803)) (node (lf 778329) (lf 1008922871206674476) (lf 778329) (lf 778329)) (node (lf 132507057660081) (lf 1071979319612260414) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8191075032088930599054) (lf 1080971123556745246) (lf 1071953479075741744) (lf 8191075032088930599054)) (node (lf 9224218816401005428890) (lf 9150666008041444212760) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056403) (lf 9150593969139103825978) (lf 2056403) (lf 2056403)) (node (lf 15906611389) (lf 7010609499510527197192) (lf 15906611389) (lf 15906611389))) (node (node (lf 57728185999369) (lf 100065759117336) (lf 936838887815708708) (lf 57728185999369)) (node (lf 1630403) (lf 136347495530524) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1044957718224109576) (lf 15906676933) (lf 15906676933)) (node (lf 3260715) (lf 8781397853597086302220) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 1106053) (lf 3359023) (lf 7010528436916257636364) (lf 1106053)) (node (lf 128104984289447) (lf 113259898847256) (lf 7010609514903689986084) (lf 128104984289447)) (node (lf 97926681079912863791333380) (lf 1080987063388209180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 738667310273036300) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900812294652502150) (lf 3359067) (lf 6936741461720796839950) (lf 900812294652502150)) (node (lf 61026049777679) (lf 14227767342) (lf 8781496949281563050026) (lf 61026049777679)) (node (lf 1695823) (lf 92367432826920) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144652) (lf 1098994318561935396) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 2080579607) (lf 12483584058) (lf 7010564470111323176980) (lf 2080579607)) (node (lf 93696104730989123407855654) (lf 900803493189877784) (lf 8781695112063214223410) (lf 93696104730989123407855654)) (node (lf 679959) (lf 1117015860944044076) (lf 679959) (lf 679959)) (node (lf 1085498367650955440) (lf 1099009165928333422) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 106113677910169) (lf 878307491728326696) (lf 936846589766008882) (lf 106113677910169)) (node (lf 4094124077) (lf 86864505847836) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956932425629850) (lf 900825483691229248) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 134156258083004) (lf 8781496930589865377800) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 872488965) (lf 3359035) (lf 9002803818478277361676) (lf 872488965)) (node (lf 90068884532267570048622626) (lf 14227767324) (lf 8781713118765142343716) (lf 90068884532267570048622626)) (node (lf 15503777927) (lf 1008893184392396830) (lf 15503777927) (lf 15503777927)) (node (lf 66527500755017) (lf 1044951121422778380) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7453250302387237781643) (lf 3260777) (lf 7231979438893234110478) (lf 7453250302387237781643)) (node (lf 11216124835161333678120) (lf 12482871354) (lf 8781451916583824146480) (lf 11216124835161333678120)) (node (lf 8781650092016033906830) (lf 1008898681950797864) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438291535) (lf 950367284923760682) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10330428896601853558792) (lf 16107044931) (lf 8781505944386189901844) (lf 10330428896601853558792)) (node (lf 8120639543) (lf 83565971079192) (lf 1098992666072973368) (lf 8120639543)) (node (lf 1630359) (lf 1116998268757737518) (lf 1630359) (lf 1630359)) (node (lf 16443662549) (lf 666607515399782408) (lf 16443662549) (lf 16443662549))) (node (node (lf 1466531) (lf 10939777070) (lf 1098981673909780540) (lf 1466531)) (node (lf 35738356146207) (lf 100059182366748) (lf 35738356146207) (lf 35738356146207)) (node (lf 1826975) (lf 8855446067257749012544) (lf 1826975) (lf 1826975)) (node (lf 1729451534196801600) (lf 8781289767206029213708) (lf 1729451534196801600) (lf 1729451534196801600)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 7231970430594467725324) (lf 13221798021)) (node (lf 59927477723179) (lf 136350046027806) (lf 8560136018197622521894) (lf 59927477723179)) (node (lf 128107132035271) (lf 819742002056183838) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388457) (lf 950356288330924052) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 43433863667727) (lf 3408249) (lf 1098966279941685268) (lf 43433863667727)) (node (lf 1089973376418857106) (lf 116561655005256) (lf 8560145030894435418160) (lf 1089973376418857106)) (node (lf 132506252353737) (lf 8456093740) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211053) (lf 1044957720908464176) (lf 7584211053) (lf 7584211053))) (node (node (lf 1269787) (lf 107212585287704) (lf 1044925284241702948) (lf 1269787)) (node (lf 94300641436780481776779288) (lf 7084369463003828371480) (lf 8781587031169715273788) (lf 94300641436780481776779288)) (node (lf 16711885013) (lf 136347898544174) (lf 16711885013) (lf 16711885013)) (node (lf 8121131113) (lf 6936714436824497684488) (lf 8121131113) (lf 8121131113))) (node (node (lf 127005875314855) (lf 1116999922857476160) (lf 765702100364902436) (lf 127005875314855)) (node (lf 106115691405495) (lf 131948911902748) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990885) (lf 1080977167783411788) (lf 1990885) (lf 1990885)) (node (lf 3293455) (lf 765699906978791436) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926082057) (lf 3457357) (lf 8781713105571002810380) (lf 40134926082057)) (node (lf 34637904994347) (lf 12482723884) (lf 7231925411090868355114) (lf 34637904994347)) (node (lf 5302231115) (lf 8265069173412979130398) (lf 5302231115) (lf 5302231115)) (node (lf 8255299691) (lf 950356289404665892) (lf 8255299691) (lf 8255299691))) (node (node (lf 12013756563) (lf 3277185) (lf 6567806583544469602324) (lf 12013756563)) (node (lf 7852204069) (lf 123159530176596) (lf 882803388063350834) (lf 7852204069)) (node (lf 64327135043605) (lf 1080969471201902636) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161841) (lf 127557509644344) (lf 7584161841) (lf 7584161841))) (node (node (lf 10478164998020038606860) (lf 131954482479132) (lf 846770199171924010) (lf 10478164998020038606860)) (node (lf 103916399583387) (lf 900803496814116888) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007643) (lf 1116992771602710582) (lf 1007643) (lf 1007643)) (node (lf 2056435) (lf 7674638242969750470664) (lf 2056435) (lf 2056435))) (node (node (lf 57728185999399) (lf 1080980471888609364) (lf 801730897383931940) (lf 57728185999399)) (node (lf 106115691421873) (lf 102263037575196) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852597349) (lf 1080987064327864416) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 7010501415318493364236) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3195187) (lf 8707628891700623392780) (lf 1597573)) (node (lf 128104447385737) (lf 136349643374616) (lf 8707709969688055742500) (lf 128104447385737)) (node (lf 117111478853765) (lf 131949851967516) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 950352989259120652) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3539291) (lf 6936768483318561112078) (lf 2885787659)) (node (lf 1450033) (lf 1032238) (lf 9002866885365735079978) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 8264979106917989695528) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429720636300764741676) (lf 1004399485067329574) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2080563207) (lf 12885450816) (lf 9002812830075578630164) (lf 2080563207)) (node (lf 105015642841255) (lf 1080947480969052184) (lf 855787287454646328) (lf 105015642841255)) (node (lf 1777875) (lf 136347898544172) (lf 1777875) (lf 1777875)) (node (lf 16577896691) (lf 6272523563778688778248) (lf 16577896691) (lf 16577896691))) (node (node (lf 105563922088088) (lf 1080956277062393896) (lf 103364830920760) (lf 105563922088088)) (node (lf 35738221912093) (lf 1080950779503951900) (lf 35738221912093) (lf 35738221912093)) (node (lf 6241820749) (lf 8855337980866691924032) (lf 6241820749) (lf 6241820749)) (node (lf 8523735103) (lf 8560226073697495678984) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 8560090967907697573900) (lf 2483134469)) (node (lf 128655344099490) (lf 1032220) (lf 765703199876530214) (lf 128655344099490)) (node (lf 40136939708425) (lf 819741997224280094) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 1098994316951322636) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 42334217805837) (lf 3195245) (lf 9003056021156922195982) (lf 42334217805837)) (node (lf 16107577512) (lf 136351925076026) (lf 936845484885475376) (lf 16107577512)) (node (lf 62127843434573) (lf 8855446054063609479208) (lf 62127843434573) (lf 62127843434573)) (node (lf 110620845065368920025317422) (lf 1071979318270083114) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330573028832560971784) (lf 1032227) (lf 9003056024455457079316) (lf 10330573028832560971784)) (node (lf 66524279136297) (lf 927825091356885016) (lf 1099008059235991608) (lf 66524279136297)) (node (lf 6510288981) (lf 123151745384494) (lf 6510288981) (lf 6510288981)) (node (lf 16443547861) (lf 747685508200841224) (lf 16443547861) (lf 16443547861))) (node (node (lf 88255274378863047984037892) (lf 1008906383028650038) (lf 1062957274937262148) (lf 88255274378863047984037892)) (node (lf 34638576148511) (lf 116553870049308) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709622460577) (lf 1080969472141819968) (lf 123709622460577) (lf 123709622460577)) (node (lf 3187075) (lf 6493920523659648335884) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 8781496932788888633356) (lf 4764803079)) (node (lf 59926672416805) (lf 102265856147496) (lf 792726996664057898) (lf 59926672416805)) (node (lf 128107668906181) (lf 837756400565698590) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803241) (lf 950363984912433172) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 86871016292486) (lf 3187075) (lf 738671706507608084) (lf 86871016292486)) (node (lf 3825623061) (lf 13422805064) (lf 8560226095687728234544) (lf 3825623061)) (node (lf 131956429430990) (lf 1008906378532012076) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129856913489) (lf 1098994319367241776) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3959660571) (lf 10939121692) (lf 765703206855852070) (lf 3959660571)) (node (lf 33539064487979) (lf 7379535382582227583000) (lf 8781713131959281877052) (lf 33539064487979)) (node (lf 15101272217) (lf 864791189114060854) (lf 15101272217) (lf 15101272217)) (node (lf 113643491687329514818043960) (lf 6936723444023752441864) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1035920284480454790) (lf 927851487487967304) (lf 8560054952304818077732) (lf 1035920284480454790)) (node (lf 105565935583414) (lf 864791188308672540) (lf 105565935583414) (lf 105565935583414)) (node (lf 1990887) (lf 1117024657037197388) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 855771899526365196) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760605869319544422404) (lf 3440975) (lf 738678309348737038) (lf 79791760605869319544422404)) (node (lf 61026184060967) (lf 13825065004) (lf 846770192461004842) (lf 61026184060967)) (node (lf 1053955576127045770) (lf 8855446048566051340318) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726091) (lf 116009483042852) (lf 15906726091) (lf 15906726091))) (node (node (lf 5704458261) (lf 1335324) (lf 8707628896098669903892) (lf 5704458261)) (node (lf 7852236821) (lf 131956428636256) (lf 1071954575231483954) (lf 7852236821)) (node (lf 102762974708232082422267924) (lf 109959619084332) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107217) (lf 134154579509304) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10551960965571011592206) (lf 13087260700) (lf 1098971778305130538) (lf 10551960965571011592206)) (node (lf 105015911211163) (lf 1116976278525280280) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810635) (lf 1080966172667117626) (lf 1810635) (lf 1810635)) (node (lf 16846250171) (lf 7674647250169005228040) (lf 16846250171) (lf 16846250171))) (node (node (lf 57727649128485) (lf 123158389571680) (lf 7674647265562168016932) (lf 57727649128485)) (node (lf 106115624304816) (lf 1080969471201902620) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315693637) (lf 1004392885984198664) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 8707601870102859120652) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 792710503989641228) (lf 1597575)) (node (lf 8560081976655523119240) (lf 360476) (lf 8707718976887310499876) (lf 8560081976655523119240)) (node (lf 8412670170696942895236) (lf 6862945487022662680606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 76971384438796) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403029131) (lf 3440993) (lf 1044913185855307790) (lf 10403029131)) (node (lf 35737416622121) (lf 12214435894) (lf 9003056036550084984874) (lf 35737416622121)) (node (lf 131405666967755) (lf 7822284270745919422504) (lf 131405666967755) (lf 131405666967755)) (node (lf 131957302051044) (lf 1004399485335765034) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12282175639) (lf 1597516) (lf 1062930883168108564) (lf 12282175639)) (node (lf 855784546461073558) (lf 6862900447727854010392) (lf 1062952873400696888) (lf 855784546461073558)) (node (lf 1777815) (lf 100064014286894) (lf 1777815) (lf 1777815)) (node (lf 9224480056519836713138) (lf 7674476113383164837896) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 123158188531864) (lf 107214597963820) (lf 127554087092280) (lf 123158188531864)) (node (lf 1564735) (lf 900812289282998300) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 1116998268757835840) (lf 1843421) (lf 1843421)) (node (lf 8523817025) (lf 720654015100207116) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 10000343173) (lf 3277119) (lf 855760899175546892) (lf 10000343173)) (node (lf 26941055131685) (lf 100066161770526) (lf 8560081975002093977638) (lf 26941055131685)) (node (lf 57729259970569) (lf 1008893184392413214) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 122605076414478) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9463480452) (lf 3211631) (lf 792721505279934484) (lf 9463480452)) (node (lf 3959873587) (lf 113262583201856) (lf 1098975073886732336) (lf 3959873587)) (node (lf 53331750395977) (lf 1080956278002286632) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058063) (lf 1004400585250062384) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 119307817394325) (lf 107212584484888) (lf 765702107344224292) (lf 119307817394325)) (node (lf 8120705081) (lf 1116976278525018136) (lf 8781505966376422457404) (lf 8120705081)) (node (lf 6510288969) (lf 1008922871206674478) (lf 6510288969) (lf 6510288969)) (node (lf 8121147447) (lf 846764700003172360) (lf 8121147447) (lf 8121147447))) (node (node (lf 1026913085091496068) (lf 1008908582051905594) (lf 1099008062188847212) (lf 1026913085091496068)) (node (lf 69823216705567) (lf 8456077340) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976446263456) (lf 1080973869248512072) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326211) (lf 7010429357724455305228) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3408201) (lf 8707718963693170966540) (lf 10134560903)) (node (lf 33538124849165) (lf 113260972589096) (lf 7674638261661448142890) (lf 33538124849165)) (node (lf 128107668906121) (lf 7600959365160463040542) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579048063144) (lf 122606553661476) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113260302033030) (lf 3383707) (lf 8707601874500905631764) (lf 113260302033030)) (node (lf 7852236851) (lf 16107044940) (lf 8707908134668730171440) (lf 7852236851)) (node (lf 680003) (lf 1008908577555300396) (lf 680003) (lf 680003)) (node (lf 62129856716849) (lf 1004407182454145074) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12550660251) (lf 102265520603164) (lf 846768000148668454) (lf 12550660251)) (node (lf 94905178124558541550665754) (lf 837753102030815256) (lf 8707908152260916215888) (lf 94905178124558541550665754)) (node (lf 778333) (lf 8265042165009354391606) (lf 778333) (lf 778333)) (node (lf 136905708437736) (lf 6567806576947399835656) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 26940786663461) (lf 116561319460940) (lf 6567833613938326896676) (lf 26940786663461)) (node (lf 1581121) (lf 1008906378532012060) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1008919574685155406) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 1071944681640542220) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110511187370119) (lf 3391829) (lf 846764700405825550) (lf 110511187370119)) (node (lf 34637770743847) (lf 16643981356) (lf 1044928579018096682) (lf 34637770743847)) (node (lf 44535388872717) (lf 1080950780444147742) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 950363985986175012) (lf 16040943787) (lf 16040943787))) (node (node (lf 83572884127876) (lf 13087522846) (lf 6936768486617095995412) (lf 83572884127876)) (node (lf 11363716799950563344404) (lf 16107159664) (lf 8707709977384637136946) (lf 11363716799950563344404)) (node (lf 9003002018649834406036) (lf 8456339500) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507191877809) (lf 1062972120223285308) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88521357615247) (lf 954870333990141982) (lf 882802294725836848) (lf 88521357615247)) (node (lf 9224227824150620029098) (lf 8855446045267516456984) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056415) (lf 9150539925943575281722) (lf 2056415) (lf 2056415)) (node (lf 16443613405) (lf 1044909887320424456) (lf 16443613405) (lf 16443613405))) (node (node (lf 31339370061833) (lf 92369177608216) (lf 846766893926121508) (lf 31339370061833)) (node (lf 565315) (lf 109959619084316) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 122604673761288) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 6494001588452941152268) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 7674638245168773726220) (lf 1335443)) (node (lf 1400875) (lf 12885426204) (lf 8781587017975575740452) (lf 1400875)) (node (lf 13893181639) (lf 819741997224263710) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 950362884863918092) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3309923) (lf 7674692289463813898254) (lf 11476787339)) (node (lf 62126769446957) (lf 136351656640566) (lf 6936777509209513541680) (lf 62126769446957)) (node (lf 8781650092566125297862) (lf 864783495888109608) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 122606955462698) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282159239) (lf 15033720928) (lf 8560136008302017871892) (lf 12282159239)) (node (lf 1107989974220062870) (lf 711652312464211992) (lf 1062953972912341048) (lf 1107989974220062870)) (node (lf 1827015) (lf 1116994970222805038) (lf 1827015) (lf 1827015)) (node (lf 7852564565) (lf 7010402333927667777544) (lf 7852564565) (lf 7852564565))) (node (node (lf 417827) (lf 10939777068) (lf 936852087324147772) (lf 417827)) (node (lf 69823350956091) (lf 1080956277062172700) (lf 69823350956091) (lf 69823350956091)) (node (lf 1040479) (lf 8265096213702441074752) (lf 1040479) (lf 1040479)) (node (lf 8121098337) (lf 6936615359831718608908) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 1062926485121597452) (lf 11074117765)) (node (lf 33538124898341) (lf 10603823134) (lf 1062940778772758566) (lf 33538124898341)) (node (lf 99135754527523827993837576) (lf 6863008537417445982238) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835915945) (lf 1071979316391034894) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1155204) (lf 3482023) (lf 855771900063236116) (lf 1155204)) (node (lf 133603213631667) (lf 136352327729216) (lf 8560136023695180660784) (lf 133603213631667)) (node (lf 12396716465226540220488) (lf 116553870065708) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 131957436235982) (lf 1004406082808283184) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 972865490711134356) (lf 878301993096364056) (lf 846766900637040676) (lf 972865490711134356)) (node (lf 35737953443865) (lf 1008889885857529880) (lf 8707746011679214305340) (lf 35737953443865)) (node (lf 5973286937) (lf 1117015860944044078) (lf 5973286937) (lf 5973286937)) (node (lf 16712130743) (lf 6125057697579801018376) (lf 16712130743) (lf 16712130743))) (node (node (lf 88859811120685952419553314) (lf 954870336271843392) (lf 6936723459416915230756) (lf 88859811120685952419553314)) (node (lf 69823216607263) (lf 109955994992668) (lf 69823216607263) (lf 69823216607263)) (node (lf 942183) (lf 8855446071655795523656) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 8781316788803793485836) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 8707800028486463782924) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 136350717116456) (lf 9002803834970951778346) (lf 90673421238059478307651620)) (node (lf 8560262138234951729288) (lf 1008893184392658974) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052578913616040) (lf 129757338665068) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10134659219) (lf 3506559) (lf 747678905762365460) (lf 10134659219)) (node (lf 4094107685) (lf 123159127523406) (lf 9003074054247129382960) (lf 4094107685)) (node (lf 1728707) (lf 900825483422728236) (lf 1728707) (lf 1728707)) (node (lf 7584194641) (lf 116011093688376) (lf 7584194641) (lf 7584194641))) (node (node (lf 33537050976269) (lf 116561319460892) (lf 1098969579281874982) (lf 33537050976269)) (node (lf 105016045559979) (lf 9150449835259330035736) (lf 9003074085033454960744) (lf 105016045559979)) (node (lf 761883) (lf 8265069186607118663734) (lf 761883) (lf 761883)) (node (lf 136905574121688) (lf 7674611221371986198536) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 31339370061863) (lf 13087260748) (lf 8560081973902582349860) (lf 31339370061863)) (node (lf 4362592305) (lf 102259682131996) (lf 4362592305) (lf 4362592305)) (node (lf 1597603) (lf 8855446078252865290324) (lf 1597603) (lf 1597603)) (node (lf 3359007) (lf 6493992581253686394892) (lf 3359007) (lf 3359007)))) (node (node (node (lf 756688309476966532) (lf 3539285) (lf 8707601871202370748430) (lf 756688309476966532)) (node (lf 61027123585067) (lf 12885426222) (lf 7231970447087142141994) (lf 61027123585067)) (node (lf 100344237589254090412032012) (lf 837761893560336424) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 1062965521542905892) (lf 1941613) (lf 1941613))) (node (node (lf 116558232961156) (lf 1335342) (lf 8781442893991406600212) (lf 116558232961156)) (node (lf 31339772796967) (lf 83565836730392) (lf 8560145031993947045938) (lf 31339772796967)) (node (lf 729159) (lf 1080980466318344236) (lf 729159) (lf 729159)) (node (lf 132506789224625) (lf 1099000917376532542) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8191210140627843104918) (lf 89620801896478) (lf 1098975076840013872) (lf 8191210140627843104918)) (node (lf 9224227823600260169882) (lf 1080947481909264408) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 1008908579568877626) (lf 1728667) (lf 1728667)) (node (lf 137455329968348) (lf 7231970428395444469768) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 97318121824421) (lf 102264782405656) (lf 1044925280483213348) (lf 97318121824421)) (node (lf 1663171) (lf 8456339484) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1004380791624548364) (lf 15906676901) (lf 15906676901)) (node (lf 3309867) (lf 6494019602851450667020) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p35535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x501643b88d30fc1500e2a693f2a80313b443c88cb0fae05929ffc187022604fa9fec117027d4fee3ac93f98e461ca42f053f791361f9a9fac8d30fa94fce2cb85b2a6e705249b993f182ca4fbe3ef88d70fa54fb62a38758a74f02649d353eb8c42187c29553e98cee1aea163c5d50bb2039c16353e78bb2173402c81ce8f9f226c3e753e58be6195a9f1c5f30d2d4f760d293dca7c31e3c36686aca7bf19c49eec09904654f6e05185869f13069c7c440bf8bf61e0a05dc0bb001202fa9ecc83711761ff29e9c5510a554efe2aa8140a75f187433b93bf03a54eb6338822ea7571bec2f98617040e195a3f6c1a70fd94e8e30b820708154e6607182c1834e0b029c8c5d526c7069c1634f958b2a13da7c8c09f0461213e448884e8d131b143444f8f87ee139c20442c9834e17342ea81d300260b227c4c0110032074c2e782c88d13198c3444f75808a13c407f475f808a4e423abc7570a2a1d7a7b7c30f27493d9e40688a5918622927afc15b02b2008a7a8c5f927993cae33586968f5b1eb40024f2180b608c42e681d28f631ec40024dfb8c121b4431648b18cf2161a456c8c311611f469e982a68f7306849b147878f721f423c0c7810ae21e1a20cc3fb083120260d0803f0365089e332819d011e11ec113440b80b6073a0dac1a10369089e4568228837f004c07f41b9881606fc1a481a11eea089c7b787f71f2a0ba40dc47f783424eaa0dccf2b0086038c0dc85c7058d1fc60d093a28fdb038c34747b38baa1aea3d7c8cf0fd9102e7ba819f1ede06747af81a11ea23cac02180e30372171c30182c71f2a0d841718f80837f06fc205465f8342180c0da43db8f661fc20dfc1bf1ede3dd4113c1a1059e0b447958f950086180c0dc41bf837e3d9c0d08dfb1e56010c07193650372171c2fc85ff0c0606bc1638f8f1f223e5436e83db0f5e089c32f82312732027c7c482711e411ebe11e8253275e3d7a113c1d5054620243d787f7044e3d7c1b093ad1f01089e332822687b737ec79581a1008606e42e386031f2a038c16381bf1ece4eb47c0835d1f120f6c7ba53d78cda19bc2c3465f9ebe3d9c32f8267061e3e229e9c7ed119e20229d6c2e31ee94ea62f080230392178401187431f27047c18f4dfb9bf63d7c7a8c1a127593c5e0d086030e2206e400582c49bf73dd417082e91f023e540df8f670342180c0dc800b007e1a3c78b835d04763e241338f7507b60e4c65e41bf83423dd46fd8f2b059e4ea417082e908163dbc7af8f811f2a07540ff820d0e2206743018f511f1e06e4305800b007e1a3c1628f1706920d7417d8f891f2606fc9e987ef0ff323443fc53c183fe06847c681b70b8617149e04f8d800e00240e785cd0461102e9db8f8d034206d420581b2a7ab19c411853d3811e08ac33287791f213e4e13b8f931ebd4f460d0800903713e4e14282831f254f3e30193cb83424f2a9e6c1a103714f2e01f81b898f732f41558c7aa74b06849d253c987f6011c3028414a78f0fec0238605082d4f161fd80470c0a10629e1c1a10bf206d29bfc6710d2d203e468880e9bf7010c7ba81a11bf606e430286031f2a0b447b780e301fe03dc2a4859926fd4f060e793bf802208c29dec517063d4eee2cc84f68f871f0c9dcc8c310991a3e38882c68817010c795803f1e2e009400483f7034217142f185ff0c063e447ca847b09ce102c42687b3116208c47af866504921a3a9dbc1a1008e18140db53b5807e02e29d9c67b014a08ca9d8c0e30e220d8416353a9a7523cac9d6d3ad1ee94ebe1b08f80a75b0b8416782e91f023dbc7ca83612757180c38882c7001606e29d4c0430372171c3018f751f2a0b8c1688f811ede0d8407182c69f273c847c9809f274f19dc11848ad8d161fdc46788aca74b0d749d1c2c10586002c2e381b8a7430674028827903814c9646b87de81af17f43bf40d581aa004406b4f8b8e221cc2562cac51f1612e42558ae0958b3e2c56584af15893d767ae84370e9a4c929cfc7470e924caa7c5cad115ae12cc5614f7b809a182c0e04f619b220cd45b24f5d8e9a1d1c7bd4f238a22143c04e80a10b0d3c7e78f8f5d1e4609f47b04f5d851209fc78d4f1f9eba3c7c1408f8a964f2c9c0778cbe90b722fc42d465f9ea23d9c1328f5e8cbb197c2e1865ca73b078c0eb8f48a737168c2a685b2a6fb16949be444f813202d2222c44f088a14aa711ce231c4a14aa9ccc1a706d60b1c2ea822ea72f19e411846b9a71e1ae29cac37d27271dbc3b685e088c74dd40c2815500451176231851308b94e461fd84f10c0210629c7c6750ce6161a9c6c55302814e2e44a863591a621da319c6350b7218ca9c4c59109d6058c9c3c87911961f5a9c2c7d511a622529c1c46708fd4e0623684a6a6ff06840dc80ff0c0613ca9bec41f09491afe7a58f6303ce3da211ac67704691af635f85cd0d794dee3ef88d70f914de62aa8142a6ef053c1c48356828b19ec2c3413b828a145c09d437786ce028c119437586ee16141ba53758232054c0c253738b4205242ab537182ae05fa9b7c32107324db615b8308a6d7149428a807d08bd4da61fb84bd0976101a2abc3a326cd13f626a84fd0aae13b25a5cb4b066a0c946aa4b4b96be0c845a55367822205c204dc0970136161a9b2c5d90b8a4d8e02181b8835f038c1624199833206ba9b0c03d016d) (ReplayFast.packedGroup 6 0x1f5646987d52905207e2cb881e9dcb019c5354d018d261782673c59728bd0ca619494a89023230c40848d98fae1f34093482991b220a2671c3b70ec6053ca138ce0907b1cfc3ae47df8ec60ec4a2c44f789aa13aa279cf7302da13dc2d187df107a338a206c4f3081a1a5a671ca4b14d21f7c7b984f70b2e05b440f854319c6339c59c8d0f1a06041c075859119d31c74a044ce389ee3dcc0b685970fbe338c40f4ce786820cfc59b4ce389ee150c3ef8f7314d20eac1c687970b422cdc68080eb0b2250ba3efca7914d213dca5e8f732986153c2cb85a30b6212a4a2f84c50fbd21ae5368333071a21ac2c98ce307c91f7e1d5814914d629bc536838d0836164c233886b02ca1f4c46b87de90d703a407893bb14e11f7e2d087df10d6221c0b8848d0a0e1e242b44ce382ca332e9fa883e907b063ca01481f8b46063c2d944418836110227bcf7302921dac52594a7103e20f46658b33067e041c67187df11ae1f243e98ce70a5a14d467e84dd0e5633c42c984f699c705242d08ce299cf516c0958cfd19cb03a466fc5472775332e41e8f73103e292c3ce8ccb0a762ce2665c79d071a0ccc2c681491672041c0759434907b3dcc40f94a7107a15540a485a1071a52c466f872b199633f4281859102ca1f5446987e119c734241d5817099bf1554a58838d19be514c6674cdfa6e6164c6784ccb8e321cac67e8b2d8b22500241ed4a7107a14bc5258f73103e140c2808537165932f62aa8758965b1554199879d165a32f439f811719de340c26e872b0b3213cc3ad8cf7089611143268ee50976343265ec79d19a92cb61c683330b1a0e8c9b994b501d24eec65f483da94e15547b9881f149620f439f858d02920e343ce87590e321caca158d02907b15542c681490b420ccc1c6879d19aa155c9b987df01d203c446b93bb107a52a465f481f9ee6529c5258ce919ca1e646738b2d103e0efc65e4b2d86720c8c5968cdf1995207e672879919ce05242d0881f1996337c59681070a7605c49bd948e99bf1cfc2aa87590eba338c3268cde903f05242d093670e7204443f188cb103e52e465e47b5800a22443da54c58be61782a60c1070255518626e859928c113de2cc878309ee0e04074816499c316841de936699bf337c25b8ce0a93316841dc93669ee752647b98a3290fb226c43e4f73949629a41998597297a168c2a69403031229a47b983cd290a03042d185b1149627e453c859f01d65304a61c79b14e95306254945f098a29ac5378a6d00ce106c2338127091e1f24a5fc8d710d53dce2cb94bd0b46500c0c48a69297e292c4fc8a6514f20e943cd8a7528be021c53580671ee552fe2d194bd280606245348a4b072e27e45328a6314f2042c39c838d296952f65348a7729771e5c53c53d5813651a2097c1a527a9049e0978503024d52e61dd948aa96f165ca32c5a303125192a5ac1bd29520c3440d883ca967159c2ae8164a96303a407893bb19f952be3c792b4a95b0a5c53153bb89ba4eeaa55c4d50a6603c438e859109d952a614b83a107c9529e53494a5a94a341c3cb8d08a94b1e8c3ce8d0ea947145c2948758a81b1cf431b875499c716342cd872b19c61354297940d271616aaa50c52b0eaa1934214540d8e321caca068ce2a93f06f49195499a93229e2a4ec1972829526e0759408a933526453454918f0252443ac53bb8e564eea661c2a1052e330aa4cc79d14e5525e29a945aa92b1e6c6825493a49211e47fd46bfa46e07f435f54918d2a1a4ca22548f81d604aaa46c6950bc1522e0de830ca91303b40b25487a86204aaa42c5a7023a055c0c25483829e0e240758164a9031c9c2f0431981e2164438e9400862f0c5c2948318a8ff041ca04547d822e51ee2a4813ea8f315c42b98378a82b169ca0a541d8b4651922b5c5730ad65072a3bc635118d51d60a89473861251c61ab946f903a51b64698828a8d7135420184e8a8d300d405c481b91ae206aa33c2b725c951962a785b2a8c7106c440c8d711021432a30c54909ed517e2d184c70a9616c2a2ec2d322792116423884491bb2374438c8bf10e1516e076812aa7e7168c9f9536d8e6e0c9c9b65459856e4ddaa2bc4e10b0d515604d8022a8a71cfc3ac54518c86513c2f054438726510aa0bc7df0fc2235c46987d310ea22240b1941709d5513e34987690efd4dc62d383c926e13e5626e8f948fd3211c3f4544da31e469c173913ea89716143c154499196207aa23c8970f9b232c3e654458e7a1cec2f054438ed61e0aa10d4210fbd510601e80f7003202f2a1fc281258550f626e84f6a8771374279489991362262a1cc66b0dda4f8aa1bc14f070a0592a1ac12b28670594a18d3f50f9550be0a4810727e205c2044d37b0255021e0438007011150b62cb8782a85703c4a00542981da500626a9400a84f0adc3f39377113620baa12c555027d508e1928308a843235c449541f8b4e0f2ca0ec11d02fd4ff62aa93fc90ef0cd443b54098a6a1354a0448439136210a43bc4d50a6a041c077812b0f921f2c46b88d30fbe21dc0b8855f09d9506e39f94198aa219343ae541788e615a246ac8d711a950561e6811d26e1504e2d19402a82316841ce815102e1110e221940f90ee234c42b540d81e213b29ffc55527fd502e078816490f3232c43c48d991a62362a04c4ed0256501e43b88d30f95)) (q (ReplayFast.packedGroup 6 0xadc09583092aeb206c3e455738df61d5aab8c03b083155be1ff8586aadb0aac1f7416f818e05ba216c42d0e9d55ae4468004aad316242d555678e32510aab2c4032675558e3c98d08aac31e645db555f8672292a325c6410c961782aaed3252a15556e2fd866b0bc15566329875caa170544a8555578d3e1232aaac10b14c9554eaa98b310a7633f2aa9c5350a5e2ccaaa8d43d28761dfc07a954f8bfa1052aa6c14919c1552e0a48170a9af163c9c194db09d1168626a85a1022233843f094d70fc555263008410aa8f045404155458d2a1052a99c5990e5654caaa1c1170285550620f849eaa7f158c241553d82920592a9dc467107554e62aa952f2a6f14a409f55358082180420b55338aaa5142a98c41b091954be2aa952d8c9e1d72a95c74b233106e62198625086e06e2a94d4210b55549e33f877eaa4b0afc38b55238c921782a90c5290285547e0898142aa37546c276551d89ee546e31a9519912a16aaa8bc3af02a2534aa8ac73b0585544e20f84ceaa23016410a550f8a96131c2db550d8ed61e12a23d4472739110e201858f088613daa85c3b7277554260208414a9db130ca7655078c9e1d5aa14d42909d9330e2a585b298f731ec66155058906540e43387d8a75f4ebc0935501810253fe00980f6a9fb21c43f254fb8f0a1e0c2c385fb0cde1a5aa7cd38908bd53dea038126a9eb11ac35a849ea9e7055c0c254f1806e0202a77c01901ed503ea0784e88fd71eb43f5449da71e127423754ed883e1282a75d40d29d3210c3c154e78836123a0dcc1b9043953962fd875a91a7025405e411f823e234aa71c54d0b615386083814902dd537e3ba8586a9bb100c27b847d29b7219c43d54278b1e100ca1384f6a9b3150c9f954d78c6a214c21784f6a973180420a548f8b2e16d2a17d40f08793c8630e81d29167164c076949708063c82344c8b30d11221e3da8886a85717dc20a5429a80e04a27c9c1c51f254f862ca85430b614ebe3a484eca75b011c30293cc891b119c246539d8b1a53429c4c5250eb93e3602284149ef71664a1d4f21a80e13da661c67f0e05239e20f845891af00dc01d84f491a7046c011440d89ba1032468c5912855233e2d0942e91971644a1444638b4e118a464c4d52711230e39c94b890ef168443b48c18c124f82113c249044d22fe177948e917b0a6c66148bb83464eb245ac1a51e411a262f28688915f06949d648ab834a4eba44fc1e12739226e0f48f7a908f06947c6422f834608ba0b9c5a102e50af60cf82bc8383066c0e04229833a08a2115c19d0455101e1fb840688130fdc20444ef89aa13ba247c59d091d13b626a84ec89d31354274416f8b4205ba0bac5a102e91e462cf8790892b167424a44938b3a124a246c59d091912462ce84909033211c40c48839136220a3edc89b0fb51076461841c904b230c41247b191a21ec244ec8d11181212e468884a912323444574867917e219a401c8bf1005214e465885290c7232c46448159196205242ac8d310a9217e46988629027234c409483b91ae217a413c8d7104d201e46b88068f6f20ec3db488f907622f2446c83b1155214641d88508f8f22443e347bf91221efa445c8bb11cd20de45d88368b83233c2e047ad919e1eb2444c8cf116920c646788308f8b233c3e245c1913a1702443c89f0b8115a64478568910b222c2b44883911a15a242fc8870ad1215644485688a1b2214286485391061432234c85f08d11076429841c8f6f215420e40058f6e0012a6ac60b0387066c0e154d3822205c62d08170a9a314ec2d5c59b0b55533ea6385d5045a533600c9362a997044c0bf45578b42155aa64c55510793e460d28f908817068c20553a7834a4e9a7c5c6031f151a3e0d3868ea72f06949cb53818b4a4e0211ac1a5046910461fd8410882f0fec20b471789c21c5a1bbc1a506ed06de0d081b6836706840d941d1834607420e9c1a303a508b60d2822c8b6b168c2da45b38b4616ca2d8c5a30b61073e0d181ce839b068c0e641cb8346072a27dc4dd09f513d626e84f489f3137427c446f87fe11ba209c3fb082510561fd84148943169425045b78b4616da214c3fd0851531e0d2822e846706941194231834a08c2251c5a50945127e2d2849e894b169425244a78b4a129a162c1a705890b0e0d382c2835f069c0d754bd822e4de20c1c5a7030505f62d3817c82ff169c0bf41818b4e0602a42c3cd29094f7e0d293dea747068c9d153b3834a4eca9bac5a726e951463ac8757281a1ceca2841858b4e0612a5ac397277552c6210852a81fb004c07e54ad8aa219343aa54a98c26196aa53cf151ff607a4825548f85d20bc48fb5477a8da1f82a2dc3cd023a0c6a456c32d02165022426c68b115a2132434c89b10d150d608b8140a84f503c21d5403a8ee1d3aa00d433024d4eee2d0810702e14dee2c880ed286d4d9e074813e90871da43b385e089e752f442185550a8e29a42a68a4b09e615449b3937a90b3232c42c44eb89aa03b4a1b938709d54dee6758cd719fa2ccc7b9c067067e3dca9b3d367067e1e7459c5367a6f61e749b34d018bc24fe439d875490d71a546804843908629e4534839f14d2053c52594bd295a21aa421c4f314cd1f9e3f3884307c94dee3ce8cdc9997332c1f247dd908e1f729b3cb3919de340c0338f738b2203b40939431286d) (ReplayFast.packedGroup 6 0x1d2497555f18e9a1d1c978502fa0521d3481755edabda3f8411b9014abdf14cc18c55ed848208ec8eb55eba0024934af4c24d2389579e2ff81b48abf00f407f416b8b2602bc0b4416182c2157c0b555e58b321a54397877e892312442ad85aaabc710dc9c155e1808613ea185c043008e13d20cfc19b033e0c2a42fc85f1129577e2a0812aabb350ecaec943cabbb055c0c855dba87a50ec07195d9808a03da2b8c5710ae60deaaebd3eb03a557562368022a2bb09b48ae55d3807a010427a55d190861e12458c233276622c2ae7c03f2811573604a80d2a88f511ca4b55cb8ca21c1aae4c5170a4e117aae3c24f239557163ca8b12ab87175439855c1a8ee0d5a08cc153023205faadfc3c90301058e297858d0fc24c949fa86351126058c27b84770b5556f6137879096fb1e645be4817a95603c41c482b7102d56ee126825b21f956e631795b780da56d63df88a8ab671e546ba55b181d61634a43d487290556be24c84ceab5b119c24855ab8f2a1e7c5bf55a996f61e4c5bb55a795de1e4c57954718ed60de2044c0ed0a6a0524044536d856e0ebca38936cab4b167c2ce8ae4a8c71674a3155a390b21d1c21d54038a66500c276549b8b22042ca4d536d82224db2ad0c5d50d2d4db61d7936c8113044404494d2ab3f13b440bc81705e95676ac2959ba04e090492f5599875a088493255978a2e16caacacd1b0f2a3482ac6d58d2b2e565492882571ffd565e11b824d04964012acac23f04824062ac6d58d23b63f7c12291c2ab1b56347ee82512391564e11b824f04964a12ac7c23f04864b02ac6c23b04723f92ac2c237049a404aabed2c5204e091492f40fd800e03f2a3fc0431a97180c9e64c2f987630bc1df83b5187d30be61783b71a2130ee46383b1077a30c2466c8cd1a96359c1da8d14919b231c68f83af1875231e1dc83ad0776313a462c3af230910c63c98d7e885b1624a3f412d89aa10b443a887f0c6a22043c388c7025a10c43a744fd820e02249dd44ef8ece1e12217c045083110b626a84fd09de10bc09687c90f0e2204466842c885f10bc21b8881118a1d3a229c58f09d9111e22984470a55557e30a86130a5555562c484eca9bb52d4421485f90be120aa5ac5f52b2951be15b8a9aa82f1e7c63b54098bfe4f3239bc7350e6e2a82a02c10b0255414e20184f69f270024118487d898a16d240bc87d102d33d60858ce1856e0ec439c87df28de0c22151c2a3184b1fe4405469d883e130c230404f809e29c22d0c3932b2d0406075957c809f27e453481010316285c0278a750d3a1684519469b8d321c0a2d0cce70b2e14d453c85a1184a3e4c34d4c258e32510c5338c23820e542c3f187490f9a525a34ecce70a6a062c53c8c251846165c0838cf50e32510c34e8749292e1f24992950b2a9a332234ec5350d3930960c58a330a9a165c53c8cf50e3223ec47e94509847307c6158c2302160cc44598c248d371a6c6704f938a6a03b42c881071dca50a267ac0ed0b2214d42768875264a55345324101820227e2675c1650fb620ba34dc2ab1495110ea1095688203554c50b8a6914f2501434d8a732aa6110a07dc101001603ea221c44329693086830878f20a51a762cf80ed0b2213546158cdb19ea05243b194172a15110e07685910e7e50646758103020e1a7422183cb06360ce452582ab0c9e55b47c9875707261a3c3fb800b01020872221cc2308861c64276863528111a7639f941901da164461083cb06360c7c15a869d0e3213b443f88190f0e0bd409383812ada3b94525469d87961cfca0c80ed0b221d5c327958d0d3a292c1c08a6b14ce019c0a7940098431cfca0c80ed0b22308c221871909da21fc3c387dd024e520c0338c2114960e4c1e3956c88871d5c312864f1496019c2218c2499d71cfc076859119d606441e5811d06360ce452582ab0c9e55b43ab83930e321fdca1480630439502644a85ab096e3092678c7570c9e557a675c73f01da1644a4b94090f961c649fa87570eb2145c0c883cb063e5634ac7869d8f021bec1f7469b81da164434d8ccf021633ac34e8d0699d7042c19280ed0b22502438c87570c9a33ac4598cf08d371a6ca5ac79514ed1a6eaaa80ed0b22299434d8a650eae193c525832d2969110e25b8442a96b525c3e4881b14ca230c5315405809e29d29fbc5510c9a1162674c61703a533860a480ed0b2213b4465887507024c94a5a83ee809f013c53847e980120202027ca692b26062c50b804f14f21e4c4fc8a330b43052429a80ed0b2229dc2b4871909da21d499293bb077e298a2b4c54d28a511ce10382ae883b20ec3e9404f809e27e2048c53129b9013e0c58a791466165c53281070292167c29a80ed0b22135439c83bd19c2233c3f087e327ee1fa41c093f50c6a1f3442988df02c613b427b812907f21c642d0804f0f061d842b48791012211cc20e469d866233a234dc7192b0911a60b8940509d9107634f869d0d36107423448b5813e22d2acbc3c707dd564eac98a72ab2b17cc3c055938f3229e2ac8c4bd19dd563e1c08165029e299aac6c3cb072652149d183eeab17194c26955898cee08c2ac3c6fd0b6156161929408ab0715bc2d85581aae61e0259bcb37167155fe077957d864a04aa59bc795166d331e3ca8cdc998b33143ca8cc6aaf702641185579976a1e545db5577864a))) (q (q (ReplayFast.packedGroup 6 0x2ac41d78aa0ad2b1e64556568b99b21e6466e48c78b4e5a2cb4a96d5118e0ecc6a64e379c6e350c69f87931a79350e3ca87991a855b5e30b81ff0bf206dc718c007039d37fe71882571bfd38b671682571d095b562d39695118e5a2c62356cb845a531c00496ca9bfb37f47108e0d04b238aab69c099025d226e0cd889aada317341184e75846e39d2b67cef71d7e093c73a56cd807e58f2b65c5c5036d5b260208418ad8f026411656c58bf25b0e01f81b69cb70f5c72d4efb9cf2147e28f85210a46144477d8e22ad833aec12a8eecad7f185c0e656bdad763854710824b1c195aeeb5d8e6904a239d2b5dc24d04ae3afab5cc79d19614eee0a893baad6b17e41078ee9807206da6fed6b504b6095c77b4df79bfa39c46fb81f51dd15ade2e68696ad6b39d412e8e809df7096c77d419984760662b59c2110dfe0acab58c6fb056537d62d185a7032137beb588def1cd207c46fa4def83ee07ac6f756b19d7639c40f68df6ad5f1e545ff56ad945a28bc3ca8a28844f17bc11342298cca08a2624c5a72d3a5ab41df83b518915ab62d38c55076635a271ecc0f180e1e546064d279a4a34a43ca8d269c6f351c6a2879f1a8137b60ea8e371c6207cc0f88e3d1d8637b2b55c05b03955a76b4e85a72d5634841d58c30ad57169c1ce839f18795a562d3968b187a5a5468b4dfd9bfa07f40f88e7c9bfb37f40f98deead5300dc0414e918c2e5a92730d3551cc23a4475d81d903e25aa2730d35503aa39a473881df03ee39847618dee9d2307540eb81eb03da3a447618df6ad5307549aa8e8f1d8637d277ec059039d3b3602c81ca9d870164757c617039d3a4e3ca8b9c982b305460e83b9191930561df83bb182938fe6418c870f2a3212719ce3f1c660a247574e3f84fe09f471f4e359d9a3a4c1398e349d273a4c7614ecd9c7e3bf41388ecc9cb75aa472d4d8b8a6e362ab54c5a32d4f169c0ca56a5839e005c2f056a38046072418e4d19973a1e745d14c338b4e346461983b71a515a865288a5b0f3a2982b47c04d2d1d38d614482851c6a59ec7474e9384ea09bc71c967b1d255a7e30e81cead3b169c1d483a70736313ab4dc04d03855a662d286bcad2f0144143968ead2b0ebc690569387620edc60a569198fe321c1db8c12ad1f18340e0568d8b4a1bb435e568b8b4e30bab44c79515195a1e2d296858cee187436055698a5e55a2b41c79d18315a06317967f911a1fd2b3ec61d081559ee2d285a7013e016c06c53559d8e3ba475d81ef1ce14b862aa875ca5370b8417292129d8f4a6c76381f31cd14a6e0f581f91cf90c1e18392cb24be09fc9704307860e4d54135928e860f099c139929a860b0c1c2858304acf315442aa8084816300c420387c3016159de030805b094116f63388f908333023c2de402f805e0662345c44d279116f6334826b054a309411445b98b7216f4345567580da59ce42887c0ace359c488182eb23cd59c616a82d3219d33d61928cf4a22b153c0c6813ea1ab1c441624dc7a1aa44548fe82d925d136f601a88d29b6f36f46db84b11b8d442617282cf23ad435686a910905ca47ba86ac2cd059e4352b37d66f05ca0b3c8f8566fa4020b649764db3897636cab36c4af096636d26d9c4b5097a36ca6dec4ad096e36f2b35c5470b321caca1d54e58be65392b34c0e1013a008ab33d01923b6096c9605665807617dc2288414acc719c42ff8696acc3166420c565f801a006c05a565d816a594ab03c5fd0c021e027a5cf4b03de078c0fd8f3e9e97581c0fa81dd1e95581eb038f42acb7479412b9026acb35964941920d046e4afab2cd6590472092c8e75659a3be08fc92c5657acae4834825824d257d595eb2b902104963fb2b2bc25704a2477ab2ac79f17ad594eb29965524c6095c8005655847e09048155653a38a47a41228fe0aca35944905824120915946122823f1fd5593e940900b04ae4732b13d64f2c4e40141218fe4ac4f0924b13564fa09a483c1209284ac9b5934122825723a15936807823f1fdd592e004801901f159260ee81e323b5591e37693e4ac8b05dc04e80ceac870074b20c00f017958feb1f9641251a091482b5641848e0974803563fa66a49f41249044ac7b17fc0db46878db2179434349e193d6274425989e0aa3714bca8d563b8e9a40d2b1cc74d24dd4a2e945835106964a0a945d333069e4a2ab1bc18702fd110e2978442ac6b0e2446856338de21a5ab18c2cd24dd58be0c693f2ac5b28740578aa6ac2b1c74b0a562b9f8e08fc7e15629815e2a5ab13c25b2391589633b93dcac4709549465621a3f24c7cb0fd5cf206d587611b823d0476479c97695cf2051026e04d936081af166439780d72875586e96583512551586694e92ad06a2493ab0bd3f502c154669fa9518ac2b52ac078961390fe206417c5611a3aa48a411e91e4ac1f3fcc914825523c958369d9867706ee161ab05c29524a5582615583f280eb01e403a8022ac0f07a48dd5605a3220b348a05603841606cab00c677298d57feaff9601048609048185601a3e209247f055ffa4d6471412d9000abfb042cad8c53b2b6157e6afc95fd254a08dc8f855fd847a090c8eb55fb803203faafcd26b249a093c8e255f7813657d6ae980b4abe757ccafa91f505d24332afac2e705ca443aaf9d2f122060bc48f355f185ce40ca984d5f12612) (ReplayFast.packedGroup 6 0x50f427d8545279136762588d9caf87002c2e39362af8332643ca8c9eaf7f010c07f57bd880627621aac04506a95eee12d917aaf73223c3fa54b989ea52e4a1e57b7808606caa93c7192a4d5ed60f0968eaf6703bc60257b1834e06941ba57af80865d42bd6c38f2e7110f620d84ab0879522e08883b929155eae2fe85fb28755ea6a1894c0ab5b12b406395ac86ef19c41bb57a78cfe5bfc1248255249d5e960d591f6ae73164c0578166a33b0dac8ce48bd917a5ce452e57a380b6033a274c40309d254c2207c40f11ae574c1858048aa6312aca98447f88ce540c23f4b2d88ca120a282c5330e3a0524078838d165913a628285330b1e13a2a58c74329615e8646b8140af3f17f4208579d898a4f82bcac54b2f295e6e33d846eaf334cec23d90489f2b150c7ca441f8a96107c260845a99f7131467d579788021202bb5c5432ba65daabcac4c10b6119562f98654af275e4c14c829f19815e4e69e82931a095e46641829314955e3e1d583a71a815cfe1d383a31a2512be25780c72e7d1416438887a891b119ca5f883b0a0a1232bc6d31b05d64812b38d67123ee4b8c16c9110af17074c211861d094d07469f581d0af1317242e88654ae3317441fe85d707fe5c62bc3c0952f055e1608b831eaf0701540675781863e0c5c3a09362889b113422593c504395dfe2098411279200ec2fb821caefb119c20d888590a62212bbdd60708215de62fd937eaeef010ca0456e584421a0cb725775812a033abb9c5f304395dc60719362aedf172c2ec8696aedb093481f576b8a863e54a5c841680bf073c02f831aab43171cad0455ba766161a242c67104651206240855b09095da6bb483b7075e3592bb4cd7f077a3522bb3d2ab05aa4a72bb2c5150a2e0c72a15c44b28555d8e30287b8aec3145428b831aadab5b541db83bd15215d7ebaf9198ad87180cb61575fa18a049479d411b862e0c7c08d9362aebb4acc99486d126595d6e1108260ad931804b645759859a442ababc5110b0d5d562fd85fd09f55d4e40a82f8aea3180c0db574f8fc24eeaba6d74d076e0efc68d574d9afe0ecc6a05511aa220872ba5c3b32775278e1fe83ff093e278a9dec51527795446a888080aa27117ca89845c885f17f4217574980b2020aba3c4a3094e107c26955c38b8a570aba2c4b715955d0e1c3974184420d62206c54508195cfe35195acae7b001c00480ceae7753f4247573985420a7c525553f8aba54fab9bd1e12b1e496a1a5c34b251a4c041a7933486975cdc942834b24d55cde1a8834d25ed5cd611985c527995cce1fe84df0a55584e9f285f32d6d5846b089613049e08dc94c5613a5be090c92f535fa5b64d7c11e929688a7584c2295731a04e139c7d75291ae62095411d9290ae634b341249254ae5f4abc846848b25695cb62e285cd0cb554de28a9536ae57579c0da86030efd5ca67de8fab049e3ebab93d3630639588e11d9622a81f4aec96284e721ed2b7e230845b0bee10624afc055006a020a4aec4bb095e2b7a4aac4d50b1e215209ec95d12be008a039c95512a6008a038d40f08750006038800100e5045608a80770279565e0c081830ae6565a829c58f20a55a960d196a49d23068c7485427ac5a299a9b6c15126d904060858100989314c4a134c33989230ca6dbcdb31b6d59b625a966caa371624a8d529b85d24a6aac7c2372b1d54f62c6953c8f6f0fe43db43558c020d52b23c6112c8d58de0899636ae4b02649da56038072580ab91c09f04594ec60d393b0aa3b14bc2c4951ca6e3044c9b844178a86105ab17c54f2c5d538e2cb94e2a22b045c88a55d5894a128c21295d4ae430634a6c5371830e4dc224ec58701421272b8fd317206a11ec98853518f2a27c2914d22926a20b8c1769200a6a34c5c9a882e7241d48a6997922905be4d42b8ec5430b2a50ea9acc0af122d4d5e9ab92cf0d964d62b8dd5f322360b3486d57198d76129ab8bc20b036d5bf637e85b49e9716143c249a98d461a7c4d4489f9e965bf444f91c103da3d4ab28c3fb07fa154c22f564faca2593ab8ac2ab0c9e086aaaed55d10e95c4e15583f4ae2306a4b1382592c990dbe1b78586ae1f1d348e7570d859a5c2eb849279049e493ab84c23704864acab83c53111a111a62c88468ae0b16840e949d58ed6161a4e7d2bb213a09a493f49cd89524fdc4e684ad096e273a4e6c9d50962273242fc58b095a119c42f9568ae075c0c3d1879d13e55c0e4e3879513955c062559564adff405c81f823d20055bf67a58f6923be076c91b53f787f60ff49fb56fb841a5b12b76d6ed2deb1e64b7a56f98aaa137c1fe873f022e14aab7bc11328495bd649a85e0ade70e240a78164a70b4e749c29482ade303bc075895e8887110c0b8446981e2052423456e7871a5b9ab77c3fb2cd55bb649185e0add757742c356e98aa25562b73c0f10b224dcab72c29524b5577e3cf879313dd0d0e1a195de91cf130c47344178b2a13d21aac4f1082d0d4e1aa856706a5548e31f9522919714d446556e38c2219cc2f04cf98b4a168c2d38c2719f2031c66056e1813e56226fac1351be95b7eb5e96cf2da639d6b6f8e751d46092c7324e75847239d2b6fcebf1cd208fc74b56dd800e5b6e00880b8ad9f5b3cb6d824b04b23b2ab6dce6904a63a02020c0412db317f420c4d9f9b4a367c3ca8da2adab)) (q (ReplayFast.packedGroup 6 0x5c8c1638184b07b2a1cc1e8aa8b08b03fc0a0583db07a29c2c1fc6b5099560f65768763076605441c39743105e1f6c513973915a560e639f8117197a4b84a97831f063618dc0e7974f80261a3aacbcaeb307a2b9c55495971482534c55c962f14122bb41db974f15d660f45738aa927ea534c55c962f14122b4c51385932905565ea128aa92b2e60f45735597a9a62ae4513814f0796062cacb8aed0ad603043c9941d198616d45748a09158e12a443e80eb15a62b74233841b091e21b49fa97cd14e15096a698ab930725094575983d2c5e2b9ac1ec79515d950965548a27307260f4520811329a62ae40c38a99284a2bb43ef882f0fb603a4554814f14e25f34569583d95322aa41d7811102a2289c0b887e128da1f7c5765839953228245548a2719ea2bb2ba0c14f07165d02a69d39b15ce1e74576539b95da165ca698a410f361e5c5748aeb307e4e6aa69d839296e289c504838d282660f456994d314e1610e03081ce8c271e0c3ab87590c26210ac20c79915cd521e0758335290d60fe1eb859702da063c2a785b10952131456e8a7115a6119c6738ac70836289c0a497ad0fa652fc24780c7150d60f65388a2715a6048c05780bb307703ec0758fb4a9a7289c2c980af29a64fd444a87d70f9a02ec09180eb01f660ec57394d10a7612ec25b81011f662ba45638a99067a506c575583b824603ec51380eb015e534c3e99325017660ec0c5839314822aa4a858aecb0772ae419a8fb2b0732bb43cb8aeaa9a70e0407581608fcf0c843f394d291af235ca5c57cb8be61d5abaac3852f951516baa84fb287a1514a8458378c2e102a177c2ef217a469c174918e85df0bbc85d82e3218d0bbe17082ef2335609e5048a5900ce2b1ac12c475086a101a8bec44b082116de2a785b6897f1b2424584be9187230cc1298270f3e1e4c6d5515d8df64f9283cd83722fa457483c5837b06e09d41439150b06f41d41379070812f02d404b817cb06b00440048082b06745d40eb9156a5f760d497d983305da0b4c8875835b06a60dc90982dd23d160de16a82ef23e960d686690d105ae436ac19d2fb220a0b6c89152fb85e20bac16c92faac9b0044004807eac4f589cb26825d048e3f723ffd2bb2412075c92140cb81961f1c3ff58318756233aa02c32b280960be02a95ccb05b42ec9cc9180a83b0634a0e54f7a9ee3e2223fc5931f2a5c74074840108fe0582aa3c13f2a8e04eaa89d82b2a26134aa37d46f155560ae2a8854d09a560a623584a69bcb10e456548c3918637943cd87a51bd137966f2879d1bd5609ec128daf0f2a369ac12c7970f421e8c6f348c3918636a208ac007002603fc08a582398e231bc3c98c72b04303840ae55dfabbe27aaa81c4ad2a3505a6241950302d1546629c858d2a3254f2658ccb7196a32c43cc8cb8996f32dc6598793195d32de3ca879f196d5e4610e821500b2074a660d791052e0a6c66056738bd210dc0009673080d59a62aa8143027e015401b9668b03f17e40db4f0589c6137407f4ee79dce1d2478254df8efa537ac0ec711058552062cc95e529021dfac0dc02700d960662f2860b08721b6c31757dd8bd2226c203884b0fdd599ea5580f110fe1f740b0555dacce5f72207c545081d308e29a859118465574be45817998a3302c0ac67904654bc6c0a91f525f60b7c9785815b02a484c166931ab02b0b2c1699204b0270e1c1109262b02300ec300872b08315f5639e873b0bc24fe4bea466d8ce219b41bd4425893e128c21280ceb01f00440e7580d80a209b40e0580b80b208040425809a3b247fc0f191bcb00f433c16e9204accf601cb33824b049a4132b33d8072046095cb33580784b2096c1279018afbb601cbee8fdf04ba599abeec2532fb9601e8f08fef04a2483a8a1d14d2162139c8a1580587ae0cdc5a5430d8e720c3246ec679298d159607588ce892b038407b417582ea05cc284850b0aca159c24a88dd0f21600e1af822cb0031fcc3df806ca723002c0048361272208cabffc0270bca11ecbfec437080d5fee1b58234aff3444488d82ed219d5fde07883911f695fd62cc872b288558d60a79634afe719ec11857f181da13f2bf7c20507e5017e18b85cf0e82017abf6c0ed119d36866d287991b415a7619083e4aaab1934a6444938f4a378a248c7e5092221c427f8492aa4b14bcaaa50538e8254927c4c53120a504562a9811498675a7461942c9861e0dac7c482c904655286a0694a0825b14fc09655f789ba57daaa8c5992aa122ce29a88b2a85314d4a1457eb8a8e1caca2953898a264e22bf4ccdb2a16343abf2d7e52fcf1e743d28af6afcb2b043cc8abcafc718749f457e18c861d6abefc64d0ead5f7612a8fe49df31cf43ae4e2d9c5a3be2bedc5f90f715f6631e875caf9f0d7418f4dad89c6138416248c39b621e646d6432d865a230a5becb7d17013676be78d9d1b1d5f3e25e97ceafaf005c00e83fd019e1282beac6430ead572603e95c8968f0cf41938b468c73191431c55c98aa657240a046398c721782ab7c4df2add5f4e328845886630cc46a655cb9096228aa2bc2ab2b954e4e2f0939328ad12463f2932510e2224c24857d18f0a1e0c34a8730885b03bc2164d9d897a3672be7c4b51b11108e211852aaf9b0e440b555218a2a5482be5c38b14d15f2607684ecaf8f003400f80f6af8b) (q (ReplayFast.packedGroup 6 0x4ec8b690b522de45948b4812508f6139c5b45163b10a5d8c8b18ad3313e178c302952b31232b4c0138043312206cc0ea81ff144e09248d9989522b6182c02695b70c61289e8b6916b22d2453cbff84370c16289aa95c0632a55627e56980630f724f34023952baa560924c4ed0b522de626e1749164aa5704eca9591b72ebe46bc86284e716e5458ea3f8f8b22c609248cc90c5059e462a8b1d0b522ca0b3c8b15763b10a5d8c395988f31362b4cc4e824922d61d348b2589da3661d348cc589b8ef22b4cc4c98938e9a625abb1d8932ec6623ac4ad1b3086e46babb1c5470b325f14bb1943ab127624cc48d891312962668b582452341625e8b28245231d62563dc85f90bfe54aac48c24922de1ee42fc9890b1271664be2588d8e964592a95d1b72a5646cac45d88b22da09148d1588b84ba09248b35887b10e466c3a691b4b10f1d243a39196b10b620405d9177310e62242ff98850f72011cc46823b216a45a43bc916f09ce622c3f15891a2ca1d2c8b5588f95b202bc516588d817645dcc439881311a1de47ec588d817645dcc4498810bfe1ee47d482e91f95622e3be95e0b11362247e382371f856226126823b226d621ec4382510476459ac43cfcd04723f1ac42d409310145de05d988122c23f2412291750efa3f241209139048a45d43bc85ff0f7242dca04917f2bc2011c8bb988389ce1f8ac40d87d0176560ac3fc3650e2a4d8ac3ed87d04aa09248b0587da2da08ec8bd55839f923f5411e8fc68983152c26095832a815ae6b5c8cb8a9f31544a7c55598aa21cfcaac587ba7461d5ac3cc05b01a561aec358f88abc3011caf05877832e065408994f2b0eb1644076839d070a233ac39c38f05260f92c38c0ed09ed61be2cc8cdf0e5659ac3bf80452a9d217e057885eb0db0ed4ba0586b90ea52fca9858698b225f2246cc0eb11b20582c33c653309d61960c593f2a8575c747ca80450b2a150ca1585b0b0c7167c2c884d5029e4dec3b1841cb0c316642c3585f8a9e165c2d8872b2cd6337c07a942ba8561d5ac2ed3252a95616e38c80f12a4905661ba815906f5616601c813a82b3056486a58578a5e2342c2ac2551f09614e2a88658b0a30ed435487630f21613e2a88460982f305c1d983b51839305e60b83bf192161360d381a3062d612e142878f190d5ff62f497fcb0934a0c9238279214161060e0967f0c5960f625b95689b5b36b42c35827867e03b403394f6aff34ecc33893db04655e96166930caf1b13849b156a9842204eab34c117063e050c09f95cb80b25aa245ec8bd14d2294414e8abcab7f028406940b1886e02c2acbd597227156b612491c2ab2f45841208fc89a230d4413b83031a21125e9c7849708dd563eac78c6b0d4631daac7c6a90d4231a2a45c5970b61220639f952e8ac314fca02455982160404075838d0f921f2c44093f50ac215640b2540b8fba14329e9c6590cae1cfc9e9534da69a564cac79250a69b476c907823d2391184e2a385990c25485619c97a4958f1d345634f4983e207948df4aed8c2219acb764aeba48a076490548bfaff222fcbc64ae985da479a573c2d725e12b7656e82d105ce47a256ed1f705b64b8a569c20d27852b1e3a4934c9573038c0d783c726c52a662c8940a950f1554aac4a71871a16349b94a5982f20352520c0290bce10dc2738409144f572c3184a0986c24d8a48ec18b2b7d246e39f831a8fc70a3457645b787225ce2146c28b15d616dca698ab90f261e545748ae707261dac673962f0b2e1e14be886950b9e1f8c15585a107ea2a640c5828d14811f8e5388ac705162bac52c8087304e579c32d862b03563d22146c28b15d6534c55c879515ce58bc5048a7115a60ef4513859307221592145d42515ce534c55c85b715da247448d828b14124dc4520879915d2289c5698a87242a2a6439c954d0fc61f94a248871051a2964327952f05565f5434987030d321ad4ad68adca42b534c55c85b715da0a2c504937114825094573879915d20e4c54383bf15a60f1c39f811729921684a0d956d063e1bfc5638a712dae296425b81ab2429201e9fe94bd006e03fa146c32329150a2e146828b15320c9408594d3157216dc5768739284a2b9c29d876b144e04043e493251036553452083c902ae0de415a8a8707760c22146d4d315720e4c2db428b8e7e534c55c85b7078e565c520811d063e06ec51394850182055ca128ae715da0e4c3b585a106f60a3c9d1821f150e1d742a88ac715a612dc9ce8893100e0a2c3c7828ca8ef0f1ca3b5597a84a05b4a698ab90b6e0f1c0919477872606441f85425944e50941c88a70a84b16dca698ab90726289ca09818d141203ac07d942515320c9488854258b6e534c55c8393144e504c0c68a0901d603ec0c58a4115da0f1c88e83bf150d2aa61d9974b28ee5d022dbd4d315725094acb983d15d22aa457685b730814456b3481828b6f155408b873f0b4615a40c69115283a16dc97094bd0fda15b422385f52abe0c741048658955360f4acb94251552534c55c8a0930920e5c1e58a41144e0e242b2859315a561265748a09150e1cfc57683b50d421e64573854d144e03ec3ae80eb224e18449f490ed044229c2c23c18b282560f6a1295970e7e534c55c8aa9150e60f4520811d0796289c18d9839141203ec0758aed14e20ed411090ed298e) (ReplayFast.packedGroup 6 0x92411e91b1004a1ef489c88091f911ef601285ed0bc6289c12487bd101206ccb0181b5000e3c2c2e181cf1f8a1eb60f487ac8f7b09244048f190f7a3f3a78cc27704fe09f47e28fd72cfa3e5a3dec3e7055900962f1824923621ef4012802d20ee3cbc796860b03aa17bc124820b1a963cd478c8f3d27421d2cb3f4f2f83aa17bc124823d22723ccc6a5820120e645fc8a891730e96182cb3f93a08f7b178c124823d23621ef43058f2f22723f248a8803f0402352c8b9917f05d20b449e590b722e2171c07181af062203fc07b854902853cbe3de860b0bc609248d89075144e07fc8aa8fc5007e352c8af82e905a24f2c85991530b8e038c0d780ff01ee1524aa14a27a362213e2f1824920ed1ef60ea85ef0bc6092411e91b11e5e1ef489c8fc920e600fc78c8d4b22e645fc3a58a410c62624485b47bd9e5e289c2f182490f7a07fc7e28f3120e11ef68d88f2f144e3cb40ea85ef0bc609243de8f51080e213c454874d0c613d467e1906f012a17bc34193610c5e42c445481250f7e0002797c1d51f1e178c12491b127423d4479781ff20ef02ec7e14f2f81763f12796d0751e5e07fc7965075840a082c89a4f8f8bde1fbcb5887f4944f075451387ad0bc6092411e91b11e323e3c839d1391f9241d401c88d2944f07542f18249047a46c413c8a271e3245dc7c7c20b1f8636f48374f199e5a3c2c78c8f31807e234a513c04d2b6e01342f7862f0d0659d4bfe45ed8bc608f412391b10cfe46b49f19175007e17b40ea820b041a07fc79b91a122ae1eb413c88d320ed1eb63058437005a17bcbee889b0d065a022f6c67f236217b48d645e3a2ca46c489b867f0bc61eb48b781b300860ba485a45ed90124f8a2f1c1d50bda45a42f785e3085646c489b867f1ea21eb4569960303fe45bc8b58f31229e1d2c3058a270c6229047e388a3216a00fcc064f518cfe6202019c0331f1d17b68d893ad226d178e8d89137235e19fc8d8913720e617b4c4681d5041a45ac2f281ff229e182c7988437080245943d6916f1ea21d2c02185e30c623f1cc48c8a3301b212cc06588da36244dcbdb91b1226e197cc4e5161809a182c0f481c29ea3626c85a45eda36244dc33f987d2b0600fc0d991b1226e19fcc3e9583007e45846a5916f0bda41cc79881d51ea21ee42fc860522d645a421b86dd301a213c454988d0c65603601684370812139407f801926c13d468d8913720e63cc485a8f51235f4f248b44f51805207548d891370cfe61f4ac1803f1ea221443e09165024a46bc21b916b2e2f17e49e54f51805246c489b867f30fa560c01f8d4b22de17b47c784371ea245aa839d1b1226e19fc01c96b522d61794b8b987d22c2560c36e8d4b22de622c0ea8201229e4594305874b0c5a22843d7980d20e5622e01c81b2ae2f46c4b019136a363090c12d80bb1f8d46be037804b20e7234c83947bda27a090c8b247ad8cbe51fc3018d4b27960754012804700721ef4c3e91b115a607fcb8b916d218a46bcc4a91b32ebe456c0ce808f07ee182c026806f0f761ebc3d6969b01ba0bec78b918aae2f092485a916922d645948a784372ffe049402688510f8201ba3dec1d51f52560c7ea8fd11e162b4c0ff85ef1fa63f147e584370c160134092806f0f7a1f04b58c84b111a101c341862ea7c7622c7e68fc7048e3f528d6d1372292091c89f514b8df64f8a163c60b3081057e0af82c704822da412d916d0ef246b48b7415f82be62148a5960323633cec1248f30a297057cc4285ff16e606d4106914b310a17fc5b9815f1e6209143bc8f36a2973cd479c874d23252dce01c9716858f057cc428b691e5a44dc72a8e57049245245b991470df617cc10886972d621df49eb839307ce0b1cb16914106a244ea5b9c6250492452c8a4415fb10a057c5b491b1049209045b99148b057009c23b97fca36f2b24559879d159d2dce5b9914722971de48db914c96e7018c37d85f30d2e44f43bc866b229a452c3a48b73311e528cc1591450da6620e56b80af145560aea0986fb3056134c0a1844b2cd603ea5b9d13d00c62dcc858576386c60b1a8d8c15f226e096c8b68b690ef246c2b09c477158546de3a39192a36345bc0af9137235b0b9c8b251938eae623a5b4cb69226e095c8b34b69848a090489f415f96d2622cbbb815f048a2da403190bd312e2dce09d989e96d3057c5b99763278a62142f18b690ef22b4c3ab4b6984921d149e2802700c646bc5b48ad30cbe5d7c8d9989503aa07fc2f4915b0c1601348b1c6312b6a01ba5b4c249218a4f148d79883236d057ebb193c5310a057c2f1d47f0f72178c2ff989082bf057cbb193c522d22dcc3a29885216a2da43bc988322dd2da69e2916922da2da42f78ad30cbe07540ff8a2682bf622cbbb989722ce018c85a813b02bd2dcebb18063310a458c8c98b7322ce46b48b7947f216a04ecc4b815f82be04944fa51ada3264594c4291632326584c8b5874b311d2dce9e291692c2645ac2ff80630f721de485a813b22ca45bc27381250e962dca8c9d88522c6584c2ff9763278a018c1229893314246c48d687b9218204ec8c981250e96283ac49d8852c261de4c479893234162868b197632eee6282b3fd67f0c616286c5090c72176628e3a4988eac271bec1069612b143018cc41813b2336627e092952b940a02bc4fa4b6980c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d723afc52926d601f43af938c90431c24aad8706902750c4094432d90261f2a044c08914d252941969553104234245998cfd0f3634145d884f301da541c38c986901f621fc19a838d2c6a42ec40c949b19ae064c17a8ccf056a1cfca2d4821811229a43ce8b39065a340c5db80ed01f60cd4350c19721750cb6a52966b07f60cb43ce87a5133e5c04686432da94a59ac1fd899d1a125c04a4a408987ae2654044804f09ba1664196876b07265fd43c28f51166e1a4c42798170d4220841dc8d07064a3e3a427c5a70792055c2c3837b014a08c2410c3d70112013c19697f5132a2cdc1928cc50a761a841dc8f3c8d4341dc615432d87ae02240278995065a125459b91770d42208224ac59909ba59ac3958cdf0eae4fb41fd85f7008a5f1c290873d0e7612542f088431e590cb64ca82fb1f2d02264ca82fb01120e4c7cb808907260e044ca832d167224ec49c8b3719e62bfc5959701029e1f7c8a88b30865b02241c98995065a2edc410ccdd0f9f0c94afe432d81120e4c4ca86a1064a0e4c1c0832d07ce46441dd83b119750cb617d879919a20fcc1cb832c8d431e548bb8cf519b50cb619680e919be3cca196c32d13362664b8080fb21750cb639c810b056e33d43b18309174a25344a5881d28925c04a3688db01f60d4c3c8826b21e902264ca82fb07e2265c19686a119e61f3c3cc832519b20e5cbfa83c919fe30a40448bb28f9f0fc41cb884f064a1f3cbfa83c91a0630b40448bb68f9f0c9417d87cf2d151a86196899707e226546848d050d42298a3e7c2b730591a865998f0b064a042c39c83970d421f3c18482b719ae5fd41e48cfd184e46bc5d847cf96660e5c41094490f9e236c3c8876319ae5fd41e495532982309a196c99707ea265415595810e5629cc38c89f914960cb465f8b270b1222b2196c10b149629e43f1832d01de4e8440e4997a26e29ca4cad3bb132e26546698a7319aa1e6454e9701199a0f5c0278b290a76331c60f91892ac20e4c5d380fb199233c4b1a556187ea0fc4b8995810792292c8a7981d067251768c0945d231d4eee5398cc714660f5c1e5811d2776013cb8b811907e6060cbc093a300b654040e782ab1ea2246c3478756aa03173c3a19429a6c60c6a9ddd7eb226f44dc53b4d0f806e5402663ca7302da299466393bb1a065fac6628d0f28ee3372687c3b31672343c29d816d067a3cf679e9176a777331c3ca8a7719db5fac3f14cc787ae13942c4804f2e2e331c7a8968b19e633b41c096812fba549438c94530aa24eecab09385176d4eee2c48799076e558a679cb390f322cd2676c3f1072e5c5cb458151020e4eec22187e10c6a50a438c94530aa255843cc8ced096e33caab0d5911a1950a62c4852f2f9255845d94cc787ae1394027971728522cdcabc83f5198a5e1438c8cc70b1214bcba587e10c6a5f248bb57858f021becc438a76aaf30f5c272804f0b120e04abc80fb2d0205240b290bb11961f4c3a493252fd150a61eb84e5009e5c5ca14838101f65e14b4097dd2a4a33c638c8cf0afbb21d443f93250fba54f45db950b175133c667890baaf0b139407d852f16722cac57f876302a20edc54c80f12c6a1f4c85d82d126ef209c9bb5429a8360f5c272804f07ea5c4cac08a4b0e3227e42c481071dca03bca14571787260f1c1f857018b32151c3959450902f1c741938816adf703c4a8d56b1866a42eab40c4e51e6554a61929180a93316340a49529293159fe1ae8394ab470cacb3f486fab4621bab3fc10b2c674deca189496ab6f00b4bfe5563afda2ecaa75d23d03de48caa3acf491e9d4e8631a9524a36b48d4847827924a146c6a87945f0b2a013a8d7c1490a6a5fc28d6d5450efd462607480ef19be33328bfc53b020145e6b35872b0b32581ca755177aaf22ec28b4c01d00420574ab74cd399a6333a8afc3890631454e3ef814f0712454641787db15312cde59b8b32a29f579c32f8780a26f1e5453c5077985a1e546135075831628ca839c58d01d6053c1c49400a0e31644bf64cd9966a334666c8cd0a0df1ce408883a307061d8c15b94749f8b1e843cd8d0e9a17342c3cb8d0c998f331c66d4cd399a61e5466a4f979a122ccc6678bb119ea335a7c7cb331762150479e4f519ea2343c68387991a153d467a8879f2ac53d4668287951a193cf60758a331e73052427e4f35831e5362182ca990fa64fd440d8827107e0c141a9826507c9140628094729e6703bc0758bae9e63162c2d545598836156266cccd919ea2eca797c5930ac9207e2a6881e9e5b4f5c3bf4f0b81d203bc66f8cfc944f12c4ab4484f81d203bc66f8d028fe710acbcf970080db012c21b806d0f8f56d431945e384f201449d080c90f8e1fca212c66b2c6505ee0bd809d084a0352012d1b10bc6092401290768197024c140848b019608aa2f6c60b03ce014413c9840804b00942f18249275a02ec7e84025a362213c5138063004a17b42f18249047a3c2c8bc8fd3007e352c79687b90b8e20240ff8f2f232e462416891b49e5f038c0d7977101ee0d74a9097849e5b00fc6a591b5232e0ba48614f0b8bc6092433f971715a6560a513c0250bc6092411e8a271e5a3ccc78596fb1e713cb6b5a80bb1fa53c662a4943a804b46c42f18249004a41da3ded53725c1009601284370bc6092433f98812c0602ec78540258bc6) (ReplayFast.packedGroup 6 0x1ff44088837057a0f1406d80dd02da43d40688009032a4f8407f40038116000c06882bd02da203c41983c4911f19a413f88c10ff322dc3fc822b011e02ec80b483984fe29ac1ee878f06261cfc17d8515275611441e288359a8e1e843d18d452f1e1bf4a4544518cd209fc3c78835106620e440887f9111e08ac46080030126023c97582bd212e40f42df805b2b9a121c2284a6b87be0f741ec878f06261cfc1cd839d14fa29d41a88a6a94fb0c4c3a0873f062a187c29481a32c324aac1bb86711f22061463c89810f42178434a8c7694eb0d2445d926f275649dc6a387470ef249ea535d3ab25c6351c4fdc7792611253e13f92948067179c21b803291ff0d84b9a482b87de0fd4359c1792f05114633486b285eb0f241e582f51056062c0c3845111fe2a743cc8d1691ff23fc5e58bb3168923fe47f8799168123fe5d78799178d20ae41582f5129e23fc5d68d3c929f253c41582f513f634fc6a18d4693f759ac39593ed0eae1254b329520929f0bd41e483cb11fe2a7468e8d451a72454c5e348ff91fe2a3a49ec38928b203c4a5948ff8f3220ac5444859b1323f4a415ca8f05ea2a2ca09879315190bd61e482f514f910fe5df8bc108062f0a17ac2f52c5e10fa40bd0171fc608dc8014509815e286221fc2f503165364a8783cb30ca165c43e852d14f62a3c50c89fb0fc62a0454195a5150a042c3b18739029e13542c8977c85eb0f241e582f5030e10fc228ca6b1a3510fe17a818707920f2c53e843f168629d45d58b2e887f0fa40c383cb087e2cec49e8b01176e2cf221fc3cb14f614ec1f4810b087e2f2c4a78739176e2f0c614957e887f33d454742f5879223fc59c8b27022623fc1e483cb1856350469f8bc51a26205c69b85490b320c9c3ef82b70712338441585030a12205442c82f50e321d1ca1e943b273210040a1930900c6114421f8d2a85eb0c9c9b382f49857044c1e483cb2d12345c5e58d47064e205c15b91811a764e64a3d4b2791fe0f241e5839714d62c9c5a1cb4316892c9e5938d1717662f2a535cd1314d63502593cb270f2a30ac0758bc89857042c29d87392aed2d0e3ca8b4298530e5c3e4881b11f52edeb778bb6932b130c4ca48ff879229f447f8a18967b2d148a98b3c984f125407d48ff951e0f2c48088ff14f65c048a987e2983f193c3814bb78a8e45e25d9c10b1a420c94ad84baf8f3233d468e4bad8f2a1e7c6a24bab821616a419295b116712e9607d832501d642ea59cd5951a3d2cd601080fe965f345c593c7951a2929d65e58795179129be43c84ec94db34b469a84b11a8129ae59f8cf5178928ce7a381e1237d285eb379116891f084c674821c86871f4c3eb94bf0f9a123c284834293f30764958485d8e7e217247ec73f2a5923ee08582b7284521de3a082bf063521762a6952c851b58148c24089811221dc53c879714d258bc14688fb236229aa146c877297602242cb885d024621dc593828d0f2629e2146c28d14de02242628a7490bb0a3443b80890b2e23f459c885d0f2e2c9a47ec8770e8a02242a7941d0b6229a47e2879719f6342a47dc87714f21e4c53a485d90ee022459c8b2f0f26131459a428d94f221dc3c98a7510ee1e5c4fc81230112165c59384a914d221742ce853d14da285c2c988fb051a536483a814901d623f247dc59308ce106c07688fb30d6312404880670d321aa43128c7a93f327e443b808914f21e5cb178a6890bb21dc044885d0b2a29e43cb8a69283a27e4044885d29b221dc53c879714d241d45368401082e03a49f084a90b3a14f450b8593029223f619e94c109fa1f243c7878b091921763f1840314d9110607685910a7a2174220874d0e8e049ca0397c890bb215c42e86350f0e4eba47dc5910a7e50bcc38487790ee29dc044854d146652dcc3289f911f623f4531c72b285523f653480890c0223f452584f3067e2eb45d58baf1dca5a04a7b48fd81121534327875d0e7e299247dc0890a9a61945348a330c020cac0858a6d11fa23ec50b8a6b11665c041454a3394f228cca618a689467611c044487794ee21dc519499b8292234243bc8771336530c53c487794f202242a68ba50756298c4fc88fd11f6165ca2897010e3221dc9cd4a6387ae022450b985f09e6193ca648a62974b02245348ba52c5e27e25d2cba50112048c0279412974b23f447d9700966f0cd407794c08c031534a2f84c70c9a50642ca87570a4a18024cdc99b14d12cc62c880ed075660c41f091ae96571d343a490ae96530c2c6a54b2781124f8402785b494e71644a444a67a35e0f84838460188b2613c300957080e314c420184ab083601c2531ca330fc65b9c532499f8656526a4cec1491195266e04483d7282658bc24a804e932f0e240a78ceb0fbd02260448a7314f21e6453a4089932e02244cd8cbd0e761cfc3ab8a170aaa1934a838643149613cc47e88fb14ca29acb80949106461f8c1c98a6d0822299c1618403056e4b9a4cdca7914e61e6453a89970e560a345398a170e3203c4a8d84a9132e29cc044899514da12dc5354999829254f49f78170932b1554a0c864d0a4a1d5c22c981108c1253622a84d290531ce43b187df10521e424a5c5210a364e3c2c3870108d61d7c2654145828a0dfa49dc31d04123b0a49cc117063a0f1c3f648db8e2206ba456d15903e644d2427c73d0c6e)) (q (ReplayFast.packedGroup 6 0xd4406e4177975a05da322d48b118516fe28a83150e7e0c4c001809d0d32071438085bf051209fc32581a30c8a08ba2dfc76b0b7d192e844874d210919162eb86990a4a12943c7873f0a52145433c85bf045a004400484632b1e1fe41d986a31b0516fea4588c3057b0e4c139d4790f09071634c8525013a000c3c783130e821cfc18a861f0a5214540d18207057a0714144827f039e3bf40038011002e09cc322863908b6210cb308785289e197c2788f1f0cfa421483d858303e206141bf8c1689e3148428d867b045a0d9c2c342738cb65cb42fa8231210a1d2484541c58a2a0714a4582070a4a129439f85bf295209cc30f85250a2a073c77e800715bd09ce39f820729521d0430f85150346166432582730616607a139c3130c3e149428a827309e2350469a8d33095a371a325c599289e50ec1fd85e08b7f081c28a86450bf217dc2fa94b51ef634a4189861f0a5214541f681cf1dfa29b40a180fd1b8d0af6103873f0c3e1494290851b0a5214549e9865d0bee09ce77e845a838b14543d18177a916350204ec78f0e7e2be2001c78f0e821cfc30f81a3013a05dc00181c513e637ac36986d50d9a4b3c9f286550c96351c338827f24ad07160018177013a1e3c3a0873f062a187c28a81a329161a6446183ef0b421de43ba877d070216fc04481c51ba2379c6c18c0f0b1a14e40a783192e72378c9fa80d7287650f444a85e1008a16ac337954f095a55046ed41c58da61b5496a8749255d000e0bb809d00061e3c18987410e7e0c5430f81a3038a36c44f98deb1ba60fbc36a86cd18220e4c6c2827327ca1954101864b1a8e19c413f9619249a0b348e14273a5460d4492c93df011202bc81041c582ee0274001878f06261d0439f83150c3e148428d851503460af44e58daf11861b5436693f30b2e09cc2fd87710ef21784a7d867106ea35a40e293e525164a8a0e2c1c50ffa34a2139c78f1b5e1b3436a89cb03460c1c9f286550c9634a43388272860f4ac43a492da84e71a64139827f060e1d2492742bd82ee0c5404e83ef0b7e0fcc1c0878f0e821cfc30f85250a42146c28a81a30b421de43be82bd27ca19540e2864b089622bc9eb943b028e1fec13987fd851209fcb2290828ff734ecaf78bca8ff331ac6b983b31a690af605d80890efa1de42df82bd0bfe1ee4be294090bc24f14004800b00724f5c22f815d30ca134a2dfc5c90bae1a5a0bbc09d0f1e1a6439f83150c3e14540d1817707de16fc4f987f90df2003c3bc80892c86502415e47f993c60fec33f89df0ef21df4044943b0b6225bc4f4885f13dd16fe3a0886a88a302bc56d43c1a0861d3483242bd857a1d1c3a492b123fe093481e42bd857a0f043a69205049a410a1e0d225049a419215ed2db04571d3495b417780061e3c3a0861f0346272c43540dd87824f64115409d81ba1cfc9d580030f1e0c4c3a083150c3e068c22885bf0ff602746c28d47051205dc1ba83ed057a0aac6f586cd22d50af62058efd197242240fe8f1a82ef1cfc6a386990c3e14942de8671046200449c081cf1bba0aac3518dea813b068c30f873f0e824eac06e878f013a19c4118801d0d621fe204ec0dd0e921d340d1861f062a1cfc3a0831300064eac22885bf0ff61e3c94b809d21120a2415e8d20813b17ec1898741062a187c0d1809d0bc21de41ba89bc813b0c54290851b0ef21ddc1f893d702ee0274bd147fb8f1e36c44e58d291ad21d343a482890ff20dd43bc92968ff316f43388b2b0bf617822dfc3150e7e0c4c00193ab01ba11443c7834911761fe42df8db08ff30c5439f831300064eac06e8451051e19fc3c787f91822053c0448dd3071602bc13088050fb65ce23fcc34911761cfc9d58313062a1d34934928b07da45aa2dfc74d0e9249a494b8779251511463c7821f04fe34a46a3874d057a34841a6835113f64bd215ec39306e9037615e80dd04fe1cfc9d580030f1e0c4c17d85bf25d60d4422883c08b7f1cfc3c78003057a037413f8d470cd24eac18982fb118222e441b83c1069a0d444fd92e2857b1cfc9d580030f1e1d0430f85250a2a068c2de86710462004400e81cf0bc208142fe85fb08be1fe42df82ab1b620af46c947f9a12e1ac61448a8e8b7f1b346f58dc3057b1d1c7ae40dd8e7e4eac001878f0e82187c0d192770d9a037415e8deb13e21d1c2f085fb24f50af639f93ab0d32187c29286fd24ea0af42059085094a16fa06ec73f275649dc001878f0c3e149406e86fd29ea49d415e840b210a16fe144848b1a690af693a92770a4a145410282ab1eb2118421c8d9281bb1b3406dc78f15ed000e30f873f0e82000c06d8515057a03741eb83c58d260ac215ed3ab07ba1e3c93b85bd1176425ca4282bc81bb187c39f87410006036c1ee83d90f1e14540d186cd01ba1d1c1e285fb0ef21784937801d04610f161ee878f24f616f445d948521320af61448835187903766f589f32919036e1ef83dd07b21e3c34c81a32556493c3388f91211a0a2406d82bd256203746a342bd8be61be42f0972f13c5000e3c7873f04fe000c06d40dd8e8e1de495b40db9a8e1e846a2400387ba0f7c41c827f14d61e3c34c8525111e4ac437c80032e5e129469a400390720f7c1ee8a6b22e6223c95886f90d860c4c94e866904fe0f5c3c782fb00b61fe435686b10b7e121c001822b0ff6) (q (ReplayFast.packedGroup 6 0x4f648c883511ee0cfc48b85a302a20d242ab813d0ec220de2cb9168827b119c0a8859d0fc2255409e83850b261f8c1fd841701d24dcc479433f867e248a41ac33f00e62464476883513de1d8c2d396f9136216744b1814f13b2119c2c987df064220bc6708507110520d60c49412906759ac4bb433f867e20cc3ce8980906720cc1a4839d02a21e743d2867d0ff2003c2ed80210b92110cab48111112a26d431a89f12df21cfca978cbd26c606dc4c987190666549476a82d91ce120ce039879d128d1fee25a867d939a24a219fc5a700e61e743d287f913e225bc4a389cd2df255a44da8893112a0e6441393f5127901ce3fd88330b4e01cc0818503021604ac19f89b102ee11cc2a889e513a21644bde84ea867f1fec419812b0bb6177c2e485d70ba25bb43ce87f926f64fd444a9569139a27c2039c073027a01cc3fd88330d4614ec2c6948682530fecb3589e680e7176c2ef85c90bae174448c87fb10665bb429a807302ee15440958385029e232c9bd80ed0b2258cc38c87d727ea13ac19f87cd112a1d5c094867d0c9e27ac51389d28cfb262c4c484352ad104ae4b1879d12dd01ce29a84e50bb6177c2e485d70ba21fec41996ed001e008400e80170cfa20d44b1807306562734ab488970f9a5bc40954835870a053c46596330e320cac19f9507130519f64b3867d153920ce09185b30a9a05dc479890502160cacb1987e28ffb131c9fb47fb8ff61ff43fc987512dd20461fd966b12521f8c4e68442901f12b479847fd93021fee09183d70f3a1fec40f897a8ff7048c1eb881f0f3a258c59886a28ff30fecb3589e88d470fecb3589e4827b0fec0078021003a005cb35813c8cfb0cacb194645856e0e6497245b387f6003c01080f7082d13c60a4943329810c5639f831487b31dac1ec44738a8e1cfcb9943d98b4e055cab7437f87261dac1fd800f0bb600842e4878301ee105c3984319abe65c6c16782d924090c562d1854d2e650af6b77800f1669058e0a481632a9905de39f85a7023a5cca06ec40b063d022e045824d0482494a045d01b046e401a001c37f00060ac4001808901160f641bf81770f1e1cfc37f80bb08a203747d18f9d0e9a0f746d8409d8f1e2a3a001c08901160f641bf81770f1e1cfc30f80030dfe0aac05d84511dfa1ac47d18f9d1e121d340fe8cb88007022c001878f013a037457b86c70d9a42b206ec78f0d610276239837e81171e3c39f8af906fe187c20581ff02ee016c9d1809d07b2000c18983150a2a0af43c782fb01120ac41eb80dd019e027c228808a81bb062c2b585b281171e3c0458095205e09cc3a6900d04fe19a406e42bd8f1e131415580bb01a6022404f845104e60f743a68d2904fe4032139cfe32006090c81f409d86fe000c3c783130e7e0c5430f809d04e64e8c20584f1057a0aac18c8af289e31e3c27897230c8a1e7c57b46458f1e379c6a086c70d9a253a278c2ab0c8a0c663d18ac084e70c5439f8313000605dc1bf83d9013a09cc3c785290632230c37f84f10c8b19146d544f18f461e3c6b48d29076613c462a81850697055411643198c3e0c54189800302ee0dfc1ec809d04e61e3c18c86ff0556073c008822d09e22a3a18cc3150626000c0bb837f07b2027413984a90f1e14a41a5838107da060c18c974d18e50c663cf858d0a72360c63b814f2a320c649c280e91bc651f45bf434b862a0c4c001817707b20274139878f0a4a14a41a5879f1b0619740c28c770766351232ec5731e950d2e34c8de71afe1b1c1a593b31a82129c3518dd6857b0af44614273a90a1e3c32e8c7304e60e4cbc78daa8cbb1e3c3d18539290a12a41398381072631540a49519063203a40758da516c261dca3e42738ed609ca325c02523310af63b582bc89e30a2413f864a87b31e3c517437f80060dfc36186d50d8e1b3496b92b306264a9430f85250a42146c29482d125be17d49e98203059a47821bfc78f02ee2bdc39f83150e660dfc1f783f30b420e0404483d9098e13140c5818d017628bc2288af91492284456d8acf15ca56940a48541020e0cf4b9c841b1c2e502a1ecc38109520f640c38a2f15e62ac433c8a1087b30f645c98be707662f2a1ecca492e9a052439f858d07b211440b343d989524fd444a85ab0a722be21bfc78f00062bdc34c870306fe2b043a0873f0a2a0f741ef917307b21dac04484f1032916fe10197b689e34acc2cb80bb0efe405c2fa87311652096c8ec43d987b2313c1cd8c3c87b30e74558437f80061a643c78af70e061cfc2788db107b20f741ef92ab06fe16fa278c0030d321e3c57b87030cfa0f641ee83df25560dfc1ef83dd0f1e0c4c18a84f12c32493c13f8d2089e30f741ef878f02ee2bdc27886b1211913c602d865d013e1314069437f86264a7418a94850ed6055c1bf8f91306e027c27882030ef6476416d92b68cfb1e3c56046798b1a4e1232ec7a30c8b35fc1cd8d408b7f36c46c2839b1a8d0716a6e878482ff5ea40b0417780061e3c34c81770e0a2bdc36986d50d8e4b420bbc0030f1e1a6439f83150c3e14a428a81772746016c205870103fe191404481c50b7e035406995cd02aa05fc04f83ed2c9d16fe28a873f27461c0432283150a4a14a424f856f0b02160c23697a302fe0fb43c241c58da62bda0bbc09d00061e3c34c8515038a1c042df817681bb) (ReplayFast.packedGroup 6 0x1c2414c3b11051271e190906e937f14d4c3849bd8bde6092114c23d045123fe9c888fe936b14d4c3449b18072602a4d4c59710f925de1ff897693475c640394993814a5e6a4c5c0a52fe5262620585cd1f21260e03994a0930361349d4448d8b3a12324bec5492aa11136226977e8123163c0484977afae01ca4aac5952ed5254602180f6929f03a44cc49498e7a185c9704947822226623b6c76d20a52516aae808892870494037493d80b25a7a114c269012608a249cc36301ce1a3a49ad763271d24768ff87472409246612782551f85245e95091eb049a40b2476d20111bf09547f146bf91be23b435f81f903ee3d4a476c8df1e9a48cc0fd923c91bf237c47681e103c63dda476c8df1ec607a495848df83be079c0f28f689173237c45c980903be079c8ef48df91be53ac0f581f3246d237e8de91bb03f2470245cc1d703ba27e244cc30323cd1ff60d580888ff7432c7d590d704aa0222256c4ad15c119f6004823283035c8c0c0455d9f663f041688fb0869732dc65a418186960602280c2d90cf9116e16c82f105ca4a74c0e92b688830474bc043d9a16e4e648b8437fa352462c8b68d1122b50af62aa81872a3d05ce1c482b7075e054408883250aca3ce42ae850081b3031c1d3817280e7036415e892300e60f6406c85970e8a0dfc48843d987b201cc3b580d91232003c00e845b0b2e110467381470ff602dc044838f26b2245c48a84d10cfe1e143bf83671a960cdc13945b58b2e16d4a45854f031d116e22d80d886ff58bc1bf47f98f3625ba18ac31513890f6649489350f260362145c59907b104f6b1785b281b304f447b89350516165c06c8911125a0a2ca0e85b3284a23cc145892d00e6246448b941d11da03b429a81070b22052426a859d08ce1fe43f0954d2a9624142b487192f9221d43c5883a8ff318d4ab384ec80e701cc48440d9925a0a2c06c813d0b465be4248c3d7103d11062d183ff09be165c4ea40d981b224120bbc14902e5036649680d912a20fecb3596e71345036648c80c707ae05dc00b85d1003a04f406c89190bae1b041ea844112dd05de48c80c707460f5c00b85d1003a04f406c892d12320fec00785d7004259ac07f86c107aa110483680f10ff104f609e817712450de60d58fe682ef0de4496854d02ee12440c488990b662414a6988ed11e624a448b832b02161ff4459891491330de4039879b137a165c1ec4491a82624b21bcc92d05161534c3289108517248c09ec13d125905d62a8845e827b01cc48c89171212162c256813d125222640ba815726e20f2447694d1112a18d41fd85db004259ac3b5839305160de4b7882c51f12506c48a4175922e2464256893511ee240406386a9077e12440ba4899926a1e744884897872e552a41bc0ed280905be083814902dd20460ab891c88831aa41dd90a8827b175c2ed85df0ba21724b7a4073827a01cc496413d827a204422048338b1a5222408c5a90bae176c2ef85d10b925bb49a84441827a20440398919106658bc41b894512ce0fec00780210b66165c07c89e713e2308c4be818b0b6a330c254978913a603b486090c3086e110241bc793126920ceaef813d827a0cfe49182bd8f2a24d209ec8112c5e23b415e813d1022245c19f800f0042536407c88f30fc60fec07690c10806245209ec5a3069224640b685b3106e1d84476813d12b6277c61189d6827b04f43f14417803a02da15ec3fb001e0ff400b854b057a131c20b4811922201cc23947fb8f2e25ba2abc40309d511ce239892c89a3119c25585932e7202bca8244738f2e24d2221c9110886116e3d1879713dd110eb8189ec882f01fc22d4383882e51fcb8e4319938e0c563c989ca857b0fec1fe854b098e5f4a039c0731269034618c95f305a20b6cc03407380e6244448080d1057a23da068c3151246034447683b502a21e640838810857b03442e885d70d82246435483b5057a169c476800f004204741e5847311e61f8c07c80ed224d0af618a892301a223b448c89050e72614446f889911e624643fd939c81a313440688187057a5bda094d66b01fd034618a85d70bb6177c2e885c90aae225c2ab80d110660c541c185d70bb6177c2e885c902225bb44f584430251155e0688833062a0e0c3618557022220444914557929226048a98556916f5bb44b34897adda25f2447c08911075c44b13408b811647748e5823b1fcd217e290875890734bc441a8ae915b920d697882e315b920ce1d783b11301134603980d1139625641fd966b22a626fa068c0731222155418a83491232175c00e85d1002e20cc48296f90e7e05dca9780d104661b0441c84d1106a278425884b5159520e603e86532ca120d67818e3b1d5226a41408a8a90670d242ed8021106a20cc4824835906a24142aa800f0ba2005c08b873f2836514c04181cf1272050241ac3150692175c2ed85df0ba2172441a96ed153920d62ed80210ba2005c08b873f039e5c9a419c1170e7e50a233ec2e52301155e1fd8832888719f4221438382a2053c4a4431580e62444b17831500e62444a09833f831623da18ac919122e165c1fd966b02da168c1a491690ec223b4a12813d88ce05442ce89550fc2542c49a407387f601cc41a88f702a20cfc09e8557127e59ac18a8943020650441c187e127ea2a6449b4557827a0cfc2d196f91209)))) (q (q (ReplayFast.packedGroup 6 0x32f2238c1870a5e16aca9284f708e21c6463181870aaa514c62142f7988a31c408b873f12361554a64831f197a0ad40a0871905ee08240d58c189a6f58bc0c38b8c9a6b1c742999635155634b63ca8ab0915b431c3bc90c482ff0cf4075854102fd0246233809085df415c1278fe685db0bb4456915485db0bb48cb81d9228d0bb60ee81e722790bae52e8a610f32296a0aac05501aa034c0aa96372c990b5e16a82d705da1fb417542d785de0b5616a82d7230634b416f82e322765ebc8c642d7859a0b4416582cf234e44fcbd790bc85ab463c8c0945d05aa0b5c85d97af233534b68c0918305c242e2695c79915391ece2e787b285d70bac8c7913f05ca42f2175cd2b227a0bac85d4d2b85be0b8485842eda89a34ac17682e3227934ae8cd82df229934a63ed81609a4b320c60c83bf196532468a29195059a461a177cc9105de1a3c00597509923010cbb885c7036d3236193946699134c3c9038c8905ce0b9499c87ed223932269879207059a4bca63fc0fb01a131f608c811d03061104a80840a982f305cb484c15982a31f463f83b1190d305660a83b5075a323260acc8907763242520cc15148231f2690c18702264454a654d1d858660743898cbc80eb01d409d4d1b94d6478492d82412045345640b95e714d9191619086449a2708c44c594c702b6161a688c1492bdd3436c3e95829a1709cc124825b238d342693d874724ed34166828d0925520b348f24d0985ce0b448eb4d07a02a0b448134d05a56e476416d929c9a07146c9c7944499ff548c3ab4cfdae3a3e347ca4cfb871a33ce0788cf1953233ae9c38f888933015424c8cdc880f17bc018840699d30c0417f92a099bb027c0694cdb8b865ada66cc7230e2d334e6928c371a6e344cb738bc499a30224666c0251faa45b41209148999317e410686588caf17e41068656984b4a4c82f824124390a9611e8269045230941524cc7904e0d6a662c7d30a06617265fc719119532ee819905b06a2404a65bd12921e20d448874cb5800e53fa656c1c7063d2d6e07880eb16b5328e00494ee98f7151c2fa872d0ea931ae604833b17392fae0778bea98570cf4077871d223517de61594528beb17dc2fa943a98ab0b948f5448d829e164c24687d3290531260a7915e987b002c0414c2d80a2182c1369840985717d43ae4c2986b209ac1f24c138eba4b842a68192977f09e4140924a976756340444bafa69a02225a1cf6503d24afa59cc4e32f192cd62aa94529643146c28e831a9483321c1de8c12928717dc8be47bb85fe2a7226fc1a509c2137c33894c48e971d347734235802208d22f3c2151172292a01dc4dd0a32143cb6c979f00761182187c30f1e41070e1008efc80532ce473180292d6a2ce473184e109ba146c28781c31d62180c3ae8730838700a472c8b351c8a0ba474e402980523a72037c47b139900a659c8e63038639140148e0f007e352c1748eb080532ce473184dd278a00a474a8df10bce3aac59c8e6300de070c722812503ee3a9c4e6847b1d5a0ba43bc8eb08bcf2ce473181c31c8a179c1018b392786398a2f3c06f0bce0b3c74c45e789c2138c28d851d26c65f3c162406f9672398c26e84e32f7e3a840378e9c8387137427197be80df0b8472240299672398c037865f175e37c459c8e6300de51fc722802903aa07fc1068e8b1d3a3aac026860b0bce3a9c21b89430f761ebc0e182fb05fe3c5c74c45e796724eb4731406f975e2ce473184dd1d62290459081d503fe08347458e9d1d56179c3a593c51d56182c6f8804d1d4e00b421b8631114222a43d787bf03860c940374b219672398c0218eb11be2146428d850f276e06dc7538e9d0bf23aac3ad845f0e9607f45a14a419d3a2ebc6f88e4500522ce473184dd0a3a143c0928141164207540ff820d1d163aac026860b0bce1d2c5208ea7278e10ac8b14b21975e37c40928b391cc613749db8ea709ce2c840f281fd1d165b5c7554baf9672398c10597b71c8a3a7459c8e630416137428d850f16e65ad49db85c30c063aac7538eb10eb6139c3a58cad03ce3bf47454bad84de5ed22b6c56d0a1e561a59ccb391d392eae21b8d90968710dc6514b3d840a3b0a59cc2df05ca0b9c7508e451d622cec59c8e0e967700f47824b398ef2022412d8eac966b13742718037026a03e2598ce4d024a37e2597ce47024a37ca595c50f2ead12fe23a84be964f1834b4b8ae9af721aba573c43508ee29543288ac295bb08e48264a85847a1ee47d64a7d94fa2a147ff824720312a1612e824924a129f6811925b048a4b0253ad7a72dfe08ec93c4a6daf4e4aca535ca6b049a095411d91d094d7289c7f78237201d289e11e824f1fb927ee12682551cfd27e69e497af287527ce17397a493e3170c2e286ba93d3005c00e80ce93c705e41f58a5913c6065426282b093cf22fc1ae80d093cb14c4a3549e382f20fac4f1493d886a584a24dc5a50a32126c2c348bf917e24f494d90d105ce448a41cc83915ba4bc24f1c5b5032920e65738838927b22fc94d82df05c6436a1b7c37106dd21ce102893c897f26f421a93b910e612fa4f0d04f2422096c9a749d9ae62407240bc81713b2476411d91c693b30934120924e93af6224acb4409886e10224eac095093261e24e9c1352db653c24e8c6f72b5d273601696728d67027c35940718b1e) (ReplayFast.packedGroup 6 0xfb41f483930702034415a8b8301122f4471a8e450152331c57d878f17a60bc45ea962522312f4e8ec9203240208f45e94cc7829e0b9c17490cb21ae058411e8cc70fa5391672282e705d21fea722ce4511da4762722c2f121ea0934b944e3597062f44044839301a22ce41f6877d0eea02ec6b488172ff2386c738824d1d7535a617382e92196390c7d597f9197708ec8644bd585e243d411b90e897a302241f6839317aa4adc5e8920497ab0e4c1f483ed01120344635921921b61e3c078922b17aa3a241f691e507262ce43be87752ff2475411d8ff30a8a1f8a635c2e52202093412782371f8244cc9ef90f097ab5844b12960e97a30934127823720864cbc9ef927a97070fb41f4839316160224516879517a22bec1db878f170606ac48e91d92406591c9008255047a3f8c5e9d625238d2e0e5ce818b17052f4619e833b18d658bc57e4ba784422e9c17291ca96170e4c13894cf16152ea62e285c7164353341194b0b8b7e0e4c1388dab0aa20f5c6c997eb009e15a41f68b2126c6171c58583d7009e28bc5cb8bd1145e0fa40778ba7178e1e645e24ba784420ed48764b97974e28ba585d50708222e5c5858b0d160e2bf458481ab1b86100c90d82e923f52e5e5cb83390176205a5cbcb9717362e745cc80ef1b852c862df873f07d2528c18f839304e2364cbf58569145e004c5908bd117522e9e5d38b0c97a3300c3cc8c00975309c42df873f07d2528c18f801316420e4c1eb8d932fd6013c2b48a2f07da2ea46038bc504420ed4b054ba981de09c42df873f07d2528c18f801316420e4c6d58551145e1e645fa8dc317f52c863ab86172a0e073a2dfc271145e0fb41f48393303a4e643f882c11ad2006400585bf1b2636ac66f854d0aa22c845818bd517ae2f440778dc317a52c86590832506462bf45869507174f1e6458745bf872609c4160800b003235a43f89399303a28bc1f683e90b7e2c841938be5176a0ec405a808a96432bec1d88ba9016a205a57dd32122260bc48fc45bf872609c4160800b003235a43f88a2f07da0fa45e68ba717b202f40458817076e0cf45c48187160509c651782710b7e2bec1da83b117712bee59087790ee61dec1f683e918e2022465d82ef9d820bbca3f8afa99770fa41f68b210ef231c43b9877b072632ec71a824f1c7739dc1774e3587260fa41f68b210ef231c465d8917059a485a65dd47f1a964f3c0048cbb1bf34c0416791249977095411e822d200d31c6956931f011209546ed93cf206d2c8651785bf04e20fb41f48393164231c41d88cba922f47ac48b824f046e4c049ef926499770fa415b92e52606022417382e923d6441c9b297772602095411e902d27ba4992638c27114352c865908d0517160edc5c4818b17ae1e543cc8bd9153a1d5ca8393c2971732ec9564b2187620adc9504afba1f20b3c9504271872609c450e42ef98aa2e2c8ee8e79242e095404d82ee84e30fa413887790ee61dec51783ed072631c432f808915f6376c5c5865f1bb62c848ee8e79242e0954177809b18a92e2e5c582cd25412e2e12782cd26012bee1db8afb1bf228b257dc65f0e56246c08b811d01f62e2c5c18afb0ffa03bc70bc339219d378e19d833d1706061c57e4d39a95e34de3c79203049e4cb2638c3171bc634dc6fc8df101121e543a68c711c2e4b2492992c70486080c8ee4c719a7231c42d18bc49c2f385c9e78e35242e08dc9464e35847a571a70bd62314d6080c82a4c71a766531c11695c3014631c2707d3db045937e61da8b87031637ce3ca8bc49be34ab498f808904aa08f481b96c724e1378e18b83d70e56246c39f8517022e04743ae804f01f6080c5c38c551bb74ab498f824f23f12e1e1da83b7170d31566ed8c55220d376e16682cf21a534de5da8bc904420ed469c926524e20b3416791cb1a1351fc876427187d2376c1388a2c99774b2c16892a084e3022413885bf87262872138c3e9062e28bc1f68393196e09c4b008cbb1a124cc49cf82dd05b644642df92029a131e3c99082dd05b61d1c88991f90b7e4c7265dd2e50f1e4bba138c39307d25c8c51783ed067a32ec3a492a921264c0c3ca82711a1132ee19e8a2f07d20e4c16682d1059e1e543a68cbb24320ed4684c3b71a6e2c0265dc3172d96080ca639365225d32de6848cb719761d24b0d4cbb846e08f411d8de305a20d449a98cbb2b9e48626f1d3090e9247d46eec203278532de65b874924d932de16682d1059e475465b87b92eee1d342fc935e9a1358646eb927b24c2342416e82db21d216fc8e34ddba946246a6ebc237047a587411d83512c41371eb0e92609b87100c25b951c9b57514ca8a87589b272cd468e4d91845a006450485d5298d35a616182c10baa006411949f393e64bb416d932e9a871a3c00c822c9a7b06a493c82e5059a30643f695f89a734ecc1169723298e580405195c31c6a31c626e858698c7318c17290e5048643f2631d709249d310e49c8586983343bc872824f219111c687a9117047a43a21abc79517210bdeb178a2882e358bc04487630b3e0fb41f484d507260e040788591029e454c69a96f30fa61f5c9fa9325104e20ec40a8879112a0bdc1db817106ae0d6428182b5043e58d416882db2c32444c8fc823d2eee4c7a17bc1872c5e02241f48393070211c46228c7105ee045c39f891b0fda)) (q (ReplayFast.packedGroup 6 0x396460c93b30c92392469c8de30ef61dcc5cd46498b2209341278161222e1f5c1738a6e82cf0fb4324816709c70fb41c9877d0ef21dd40688b391bc6093411b84e327be380cbfc464986b60fb41f483932196433c8698e411c860cf43c790d90ab61df43ba97f92192099c68f455b8ab6432a1adc3ed07d20e4c1ad90cb21a61e3c86c85450ab71fec86b9625047a43222a2c0df0ef21d5ca8386491e550d6e1f6839306b61df43bc877501a22ce46d585112ff2138c11b8de289c743a417390f086b70fb40b3c3931cb230640b38d9101a1059e1f683e907261dec3b98bd11a860b341ad40df82ce037c1c98a4e82cf059c2a280df0ffa22c404483ed07d20e4c50e89ff0672138c8fc8e711fc619f471a41678a8a037c1c983812c5e061c2ad89f301120a7450e8a39155a24244838aab029216340b387d30fae4c9443c954d0f2a2a4455785552e02514cc2d87e293e7037c458c393284d156e06f83ed0726022405d962d122d151606f83931561087e3bc854481bf087c53080df14f2087c517814f07d20e4c1c088b12c5e061c04481ab15e629242ad87e301e257bc29790d315f258d4b6a88df8aaa1c64a29455b8356061c2cc8cdf0a922be4a1e833b0ee61de473892010ab6237a458c0df043e022451781ab1422138e0758e1681bf29e410f8a2f07da0fa41c98e3b0032138c07180e11d0a037c4f980fb0b3202240d58dd71ce222c48e349f3826a02f44f98e2e81bf037c07184e3002607ac19d81df03ee3a0c09a81371bde3cfc60d81d09d0703ec24a8e829d0b087c5304e8386720cec5c04e3b843e28bc4f98afd14f2087c05d8a611c5f38bc7f181ed1e2538be0f581f71e1929e610f8a2f07da0e4c53c4de3a1ea0b9c8804d399a72378c87a82d92539378e17282cd21e534e68ec91092195306e48d8af894f302ec48b89f388a229e248bcfdf202e0b3417382e5202a409c3f68fae8cfb1df459d8de28ab757dc2a1854903210d6eafc835b0f1e245c950435b86b6093c76d930b1db258321adceb71d6a5834953421f8ec60fb41c983810ab603a4044867d0ef21fb413889f317a20b34afc821f06b52f461f683e917a231c21adc14f06b620bc3ed8161049a096c9524bd19a722f44127976c93e70e4c1f483ed011219f43bd87730ef2156c3f68c5513e6306cafc8a6b06a22cec732809a98ab38ec6ed4c1b87d20fb44f9878f2c023a14741922704aa026c62a49f39cd2477473391d70f1e0d448f1960d238519f6044855b07da0e4c69b867d13e634148f297710e921c547178c1b0efd38be1f683930b3203ec6428d9326c2623c7ef49f38cfa156c0448d3707da0fa41c989f30efa166405d8a6b2c1e0b4464282330baa19dcbb891f30f1e47aa642c0092bf527ce33e855b011234dc1f6839318361dfc3b387692ee227cc16891f12bf209549ee8fe093e758449ee960e8cfb156c0448d3707da0fa417381ab190a27cc33e824f049a3a2473b8b3b1c5d3a263be961120d239fe04c93608cfb27cc1f683931a0a3b3cbb880e30baa39dc3be85992c2219f407f4e779cee1dfa4f9c3ed07261d9c4f99771049e341273bc3ed07261dd4bfc8de32b3932162d385230a423bfc7689693046e1e3c18f8eb32d0e3c1a60dc55b011234dc1f683e9072639dc64285110b4e148473c8e890eb20edc3a4878f18363a14b468ec69cef3a1c59c8e4d85a239aa642c7750112156c1f683e907265fe46f1808b076e0ed42ad8de30eea0e4cbfc80891a6e0fb43c78c851a0a478c7ef91e52ee224d43a48e4c9cc75fac6c980fa990b321411d91d523a60b443a4866b238a5dc4726c5c70d2e1bb48c94de38eea026a642cfdd1fe63fc41a895ed0e924e647268de301f65fac6424e4d83f2077c0fb8fed1fb63c34b238059006e59e46d54de3830e364c60d4d3787da0fa41c98d371ce247e4737878f17a61df45c14bd3a3b248045e988de97071dd45c14d3787da0fa41c98d371d76341475c92ad2ee21c5469c877d170534e65e892b304b6405a69bc3ed07d20e4c1278237049a27cc663877d1bb62f4481f49f387261d9c3ba977113e5331e66383930efe2e0c70d93df1d3d331e59d8e1897070fb41c997f90136205a57ec135006e03da2adc089198e2e0c3bc87730ef60fb41f4839315fa156c6384afd998e2e0c3bc87730ef60fb41c98d371cee34e457e95bb0ff534e669b881727662e6c69c8a172c1a310e12a8eb897372ce46214afd9706331c1db83b50762393473f85bf1bc6398c5168afd2fd603bc5cd4e7f81d627dc0c38a309cef0e4c1f68b830ef61dcc3bc8cc71a6e0edc1da83b10b4e5b047268a309a6f5ca469b8e1b05ca383269bcc5505ca5c2c70c90172c1a34da62ac78f18a939361f6877906760ce40d587fb1c9a061c73180f10fc61cac5234e63830e284a726cb0101e227f46768a0e98ab3fbc7048fdf1fe25834513455b98aa022c77d8b390ab5331e5c1877907d20e4c6638e4d1c8a3152726c08907262e0c3bc8cc707da393416682e51cb2306404c9625016a002c347878f2219396610f823718c5156e49c855a9c9b0e4c5c18779198e0fb43c78e451c9a0b3cafc962523e5393686690d906a2589460c4e47822e246a722c68f017b006400580bc998f0fb41f48c71198e022471ac78f17a5331e0448bd1ae16589469c4b838ec6) (q (ReplayFast.packedGroup 6 0x4a3c17490ec970f2d441ac4b858f72171cbb84b838476092487c977725912d465a8823b255a0ba49654b5196160ba4965905b047a573c9a94b0bac3e37c2580c9f324ca0b441678d09251d29d6a63822d0b8a4f424f9cdf1115e49c2177c39307d2037c22289f314ea27cc1c98a39077e0e4c1f480df088a4eb41c08a1d146a2abc0a495ef0fc616641c182ef032129d60c58a6d955e1e5455549f387260fa406f8445076a27cc0c59689151127ce1db83b5146922765d493912799208e53a8a6c82e305c441183b514f5208e1c98a908e43514454e4715a1ea43cc7d782d1279e4402385d47f2eee2e2c11e870a86b343e47db823d2b9e4492177c54904bf2ca4a1d417187262a4412f85bf01be4eb44fe962f02e22a6c3f187952cd62a7a12fc5bf029e1d8c12f838101d605843e988272e8629ea12fc39315220fa41f6839301be1fc427185bf275a0e043b1814f06b220b441788030fb62a6412f825505de1c2c3be977709f61f8a385d301263e0b449a942ef81be0fb41f4877918e251fc6fc425f81be06a41f683e907024ab412f8b8b0cfe1dec3b982ee89c708ec1248b8b0ef24b22222c4451bba0c5c3fb8270888b1cfc3ab875d0fee145c48d431194ea3452138c73f29460c7a0b3cd1b02ce096cad641679fbe090c7ff40df811227cc1f6871501be0c440b388171d76476433e8bd482cf0c4406f87150ef22c044f9827102ce0fb41c982e705d2470c865874904424e645468b5119d90c4606f87150eea1de43be839316022ce41f692b723ca3b4473b8c6a81bf1c543bc89f307da0e4c06f8237062249ec7598c6b0cfa5612188c0df049a08dc38a87750ef21df417882e7198e138a06fc0bb0e2a1dd43bc877d07262c0459c89f304e2059c1f683e9102e022c48b8d690e924e6406f8fdd015e398c54683b51ba5037e1c98b0107da1c543be8b3913e6205c3ba8779122e35a49cc80df01c62bf41098311043a0becbb887410e16173c3a4827102ce07541eb8221047638345858347104622745a887210be23fa4022844501fe55149f6865496a30e4c27280fb1b2605c46a34b0b824603ec24a8a8c922f3fcc11d91d48e2b0e4c58089f307da245c5358b0b17061c545a882e91c8a584238ac7ed0e292e0e8e3823d24012d4660c823d21ad1c56bb880e30e2a157c2cc877e961708dcb85824f05ce34f494c4917960227cc1f68393122e5c2c63182e70fda584248bc9f307da0e4c8f091c3049202ec48b4b0193e6059c1f683e901122c045858b5117061dec3b9970d18aa0d440148e65238e0b3c04d8c1897073414b0882d105b6375c8e34b5187d20fb40b389f301122c0458582b701be1de43ba80d10cfa144429185a30a4216946fa831b0e2e1d640398213043a068c65b86171ace358c4358d2a9617205c04582cd05a20d448e191d50ef229aa580c08913e60fb4afc877901a23414580867d2bda57a48004b019d3608dc73649f3872608b4a6380190baa4d8c58089f301112c063bd859914df321406849f387da0e4c457822d01320064a6385d526c62424051800911ba4ecc3bf8a6f1e0a161a484c90913e63832537c3ed1a7229bc4fd89090b0d29be1f68a6f2e512bfe127966f2eb2285a53cc24f20620b3481f49f393e6093c76d82cd1dd927ce75d82cd1d6d2426b6089091d0209547344909859a096c76d435ba82e31e2138c35b030e284c0b38a2f04e202241c983ed07d20edc6c880bb01150d6e2df83d712120d6c02797eb1769118e3cc8c0c86b727cc4848a2f08c62f2424a80fb06b62f0a231c271145e059c1f683e907260ed42318ca301c608b407b803d0115118e5178167076a0e0413882b513e6151448481a70b7e0fa41c98a7915f62c2c5d3896b172208b4b91811d002200242314a79945e059c1da827107da0fa41c987791a862e9c63849f3921209c4517816707d20e4c57f8b11092a03ec5858d43160208841da8ba724e124264fa8a2f0f2a24240c58a2892130e040b38a2f04e20ad42a2833d07262ce45c28b8d0b46165c5c383ed07d20e4c8fc8ddb255a08dc3ba97f924e115163b18151076e5704a8541678726059c50e435b81de0d6a0b3c393070215144f9816712122ac43ca8a392a7a1f4c992954d155e5fac54849098a8a03a466f890902cd29be1f6891714d6350cb37824f1fc60b3c7f041678726059c55580eb072629ba0b3c39302ce2aac537d62f13fd059e2a2839302461254557833d024627cc1c981910b462ac404485450b3213741f683e90726059c69b8b830ee61fb45e88c550f1e2f4a4f9c39303162aac2a28187092a24261c986499a5a2aba2a2c0890a8a03c43f145458726151407d962f0c9224246bc95b31aed242669a8aae8c930fb406f854501f604d410e962f0726193c555855bad2a2ac22a2c5450726156c53789f3121258bc1ad8d7f1af214bc3244a6f8ab615141c98a6f1af22d443ca962f1ae929be29986489213156c2a2839313e635dcb1786490a5e35f22adc3ed01be0fa41c9838121a629bc3fd855b015243643c78d791212599c6c24a6f9c82433c1f683930efa1de43ba90db017635a24f9c39316ae0d6c5aa454581be0fb41c9812301d603ec0b38d790a6a192486590cf067a361448487790a8a541c86c86d51b05242686590d70ab61b8460f8d828c930fb41c9838109c6) (ReplayFast.packedGroup 6 0x43d495b82dd253934fe6c896b89a17342c3d1879d1a8d342e6a087971a7d09ce685927904e609049004c9daf8232726c8c7a30f2e32ca69bc0bd0abd30de61b81d703b634da6bccd791b22092c12690509b23596c9624d79a42647941288ff299773eac65d90ca9aef390473582dd1d0d35d67f091d704aa47c26b4d5ed2bd5358640b8d611a09358e34a966b288a0114a56954e9ac30b3416889169a8741a416e90309a7b50246a587809a77013430595b89a6f3d9411f8f549a6b4a1c13a90869a5b3ebc7888125202d34ae3b5837c80db00b40364d1fa576407412292549a373d9c1534d159eb64a1c5d692309a133c548278bad1ff533b61fe83ff093e01ca129d34d19da342411c825323a134268f08247238533b69a6959304b25cda66bca7d0111331e6638cd7202e094c81f4cd784ba09449594cc7a55640d412a9316996f02649ef98150f093236bb48c4518960ec46394bb1991a0e241c38bb0991b335c1c88be098f30adca944c718ed62372636c49f2dc2262c2504c6ba88a1d72631cf93036d31561c9950c912f041c4da887507de4c9444b49e58b1e2792624c8af11ba1e1261dc7050c221c22393c5990ece1c9c3c14c37986e48c411b9234986f092c11f922c819719a40654c1bab8a2c4248cc9192e9a30dc1da8c72983350840bb4bd3aafa2f44828823b25112f46128823920252ed65e88bb521e92f46bb38bb597a20b845da4bd1a1ee0b2c8794bc3a02a0b3c7d74bb5859e4a7a56ecadd1d7e38541228e9695bb2b7475182511c212b7611d82391c4129f653e8bb5178608ec56e4bc3976a4a14128900e976b094c12a823d20092e9e136923096eb03ecbe38b7497370ba48a64b9189ba61825c5c9d701112e1e3bc816682e703ac0b94b8381e252ac9c397cc96eb210ca404b518aaa213c9fc97d519792d1611694c7002200642e685d5039e4d8c18b435984420d62594c013000e03fa536c039281129ae2aa9453022e4ff43f6891a939b11c404c830292335d34625403d807a00fc06845bf8a92097a27dd781063e038ca9b44f9a88a1d62238c02509c611c48bd44e3804a45b2238c23722910cb61c988af009e0e4c1964359804a45948b687490ef245ba196ca7506235b1c181c303123245241268fd4860744e4bdd8fc882fb013c1f94097806a36f404b416794d6059a037c22d2e46028c0be404f81120d64027818700de0e4c1818ab1075e2922181c39300de013c0c38c3a85e700e4b5a80df9a961d5a027c31105e60f5c027806f01be0ec41ac40df80de0bec2df82f307260fa41f680df0fe20f5c02780fb062227fc17d832501d6444c881878f0606446486f88ab08e243a2188c2f301f601bc17d85bf0726037c3f881a907d20e045a8831116ae35e4192949b2c2a444c88187191b0a0c0c3ab8ddd21bd0c4603782fb0b7e0bcc1c98b5101f6037c3f883e9056e441c88183ad064a2d12179c06f05f616fc06f93ad03520e4c1c0838304be14b42a4831115620adc2718b7b064a03ac080832d05e5138e3e78a108623037c12f8549275a0e0cb35806f05f616fc1c987f107d20e040448a6d0fbe053c1d88cf5105e32343ed973916dd097e2cc8171a75a097a037c08901be4eb41f68393070205c4517806f1a9a053c188947f2fb6010cbbb80bb0eae359caf78d611ef615246518b4d2e6a0cf44114311829e0c442718d612bde2a646b387d710f213e438c88cb2a4a2d34b178d6489f31d5c9e186531ab23e246ae44e386224eb40d485992cd60e0c1338b291ace359438c85490b1a2d34b79833d2ea61f5a188d3ad01e203ac6b08b4d0b321524594826680df0e4c06f806f0622061cb1793ad0fee2e141338359145e138c69a8d7918da0ecc69d44e387260fa406f844509f23612188ca2f01be4eb41c9806f0fee2e141338b51113a0fa4222831121d2138c57c44f998f20ecc6a34311945e037c9d6839300de1fdc5c2826716a222741f4844507da11c418884e3867a2dd429984e288e311c487a95cf04763eca271cb7518922d5a188cd850442351a133c59909f501be51780df07da0fa418b806f04ce2734188976109c61dec3bc93cf16522d4438544e3945e037c9d683ed09f22d44271823b21e6440416890f496a303c40758b748623045c1888140939b00e410081b284cf28bc037839307d2037c53a83171bba0d6422293ad03420fb4a3f80430f725ddcbdb85c903aa080405d882316a2048c133823b049202bc9488af91ed6273418342679a0e099c5474b5181f6328c2cc943b023e0c4628a831a80df02ec1c983e901be29d418b8ddd07da0c44100806f28fe5ddc5a888230e2a0b449358b0184aa4932037c3ed01be0c440ea93ad05de1de44118b0101d60b3c934926b2002499c0378f5685df0bbc874927b05ba4982177c2ef21e20b3c93643118cbe5edcaf383110e2a0bbe17482d121cd05c6177817096a329d4800882316170b4438a4b01a1de27ce87282551f591c5692f901304aa4a62271c0df07da1c5411e89f3222e442c7de82d1279e138a4f9c7792b9e1572385c70b0476092487e470b9f5e08f47de44e3a2023f0411e95cf22650bbe177835981be0fb41f4839314ea27cc58084e30e160d645858b87059e4f3c81649f394ea0fb41f487f7170a2e1c4f98b51170527ce5c589f2970f29d45858b871717)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240401140018c6656d4000400580ba014c00294e3098a12a467380892a5628142c88a03140e14c420180f12706536c27b400580ba014ca7184c50a9a165c67385a7000a049c39f811d10ba0c2438c89b510fe1f749bd819f154a609c527430980e650343aa86430df21dfc2be8843002a260a0cfcac3154e3dcc52a412780ba339c093819f2b4622cc552419f8a6a164454a85571521049e54b95a3154d001607694e3098a12a42cb8ce70b4e13943b581570176022407d8127000a0f34a42885d010e5cac0cf80af1c023edc24e878f1f7d067e5618a550356019c792400581760e3c3b580ed0b2e16440cf80050612058470087d70fb2161c43c886708ca10164da95270905067e29a859f152e2b0c56887390ab1049e27280fb011202ec1c780ed19ce0f5c0938451079a2174156819e87bf193447343a181e20c366758160861302bc532412781da1644093845102c21f5c3e68879106e3ad44df412799aa33bc4598cf680a7017402983090f3a049c18683858e7e50645b1432b851e1a6a186c12706122d4c8a98b488613049c5ab8b7b029e0a661c2852f0532053cbef8eb085331c64468412785321e7414c830900c70e3429a80ed06561c644da88cb10fe18d40a78787112a35c4186880f066a19342a88d73024e018c34e432b8e7e03b4a8394ad061a0cac6e18ace865732a47b98db8861b35c46e18d6a861314d42c8838d0612053cad184eb1196357420187192fbe3562184c0ed1a9a12446b8429985320c2427280fb071a1cfc076859107ae0e54044830d0fae21e44da8719295a1e0434a9507036a0cac8688f8903563282195cd6d1b6a3dcc653430da86e2aaa184c38d0a6a16441848d5b1a92053cc3184eb19f6119c2008d571abe19342a888e68613568c0028d6c853335fc0a783852b46232c6b287190e7e0a62029c05d0742014c3ce83d7293a2dac5a483a51cb20e340788b33015e05849fa883f30e62cfa029c05d07421e741eb949d00a5067e7d783df1f6d014e02e83a1071a118454d80058a6a03b42cf859109aa267c085883706561ce41d288b31d161f243e587870a1a0fdc2f88405103623549fa8309061a067c0b294b30e1a014c307814d02961e4400288870d4a1eda230cd5b11be34ba1d0ca1107ae52741d043a98c9a1544a5684610e0e1c8c30d882087430e341d480f107422a84248c10b106e0cac74594470f9611dcb0b43a19aba20dc3e688411a660e846ed8cf687530f5ca4e80f11aca267c41b87190f9618d46e68f892fbe370214cd4ad2a0e3a6a02ec29900ba124457b8c290752385c54e8b350e32390a614cea11871124602e84911d8d017614c8ec7296e2bdc078805d15160e341d48591155a28340a787632de614d419a8c2880bb0a6476394b701e2139407d8af70b2e15342d1876b00ba2a7454588df14190a6676382990f3612441d3ca8f071a3aac1d38a4885333b1c76782990f3652dc725859101e20e345588a112de60e6c19a8cca9c9752dc07884e501f6165c2a685a30ed63b44550805d82ae1cfc08e83cd290a01742958e4f07ba392a768c3a1071a5a7442087cd106e2842767c79b151d3b1e7618af70f3a3b0c5774c29a90e1f4c9fa850b104e235441f8c290f21237e19a838d01da0ea439c883702161f243e587cd103623549fa8841061a52ccade969c874f0e9c46f8cc49d871e6c3d28af29d8300440e94ebf9d3e0c7275dd82909993a861d5838d1d413ade1d2969c9d6b35742018d589d67194c3af8a869d473a8c5bd4eb196e233ec5b34ead963e31944598c5c9d572a84b738a489d530e941cf8a909d4f052467d4ea398e661d46bf4ea1adce3a746624e9f8a564facc214e9d91be2a7274dcd7f16f637047b98cb29d2b052429a838d1d2920de29a88369167042c19588b2860b0adc0a78321071a0c1274cca8d052629da74acb3728622a6273bc1931ced3a2e2c89497280e26fa744d08f287e4942741ce83231d3a160b380889d070f8c8ba422784ca089a73bc4e501f63912736d3f52de52d8e5a98b6316d6398e0a78cfa9cb30c845a44e4989ca03ec1eb81931c8a2c5407883212175391607696b085370a6c1f24e43948a38ee1c68cc49c6b1b7c95e4cc582923312717d4c7175d331654c8cc511a1385eb738a4485430a8452d4e03a48e1b649244d3b887234ea6fcd6e716910e3e1c78088895f063c661416f895e53f40b74dd783ae482a0dfc037037e020a434c18710030f2c1f982ab13f114de29b949884c302bc1c5868304420a541308801100a209c434953f1bad37be1e4876b0726055c1bd9485023a1cfc6f744cfae8e133a6fac56f0b021e0a3ead50b0faa1f826f8c2f51a4124ee1e583ee8fdb045c2aa94bd0e7e4ff497087590fda24ea6d0c31d1b42004c0e74def93120c7a6f1c82728b1376e19598729baf0eb4ba04dd3909e0376a979485079a03726d0c555109e54bc0e78efd000e6112249cda1092536ae25380729b431e746d04da58a3a53ca48dd4452831124e2498da48d1f04741e5873f063e246ca0f815303060fcc347987a98fb31f46d5920d04ba3fb26d5c25904b6412a63ed0632446095c9a449f9a82a31f224dc30b13f25d44be2405d80ba14642c3849b2b7d2fae01c963c96b7077491d4b0596b62fac5824d93a7f21e02583c4b7160d36461248f789a83) (ReplayFast.packedGroup 6 0x2bb224bc56f092d024e04985e289e756843c0417b8b0605ea275d23921220a1c97c44a189160a1c593449d8f2e001206ed3ad0705001606e8004871f205c37e827281bb12749f084a929b203742758a8d15f2339cbce8ad9094206241c744eb95ea1e6c57c44a181ba291c5668ae30292106c06380d908ce5cea1c7c0dd071e03ac507438f871e1274bce8ce701ba2b645718a8d159a1aa4a98886d27ea05840578088884716943a18422879f119c1e7449d81ba12743ce8af8893b0374578449387fa0ffc6d543e5a63249bc140909487c3540477e43d58e56337c2cc944f0ed6358c3bf439b8e5646b4b35429f8e560e6a0cfc72b1669037606e800530be125400240dd81ba0a7c00285470b321cac66f966b289e50341fd8045033e1cfc59a83d5295a55145ba419f99be03a40cf83e10f3a29c44d983d087c3067c1e8879d12fd0f46b3583fb2e01067e66f966b0e560f5ca83819f276e0f84b9f83e507a24e64248d32123f20b6c9724483a356450416d918487cb1cacb3583fb19be1664a27876b0efe247c6b143e1acd60fec4bc9700800b00143f1429f800a0a7cbf583e0853f001406e83e119be03a414f879d0f4a2a745388c76853f337c1eb83e5053e0f44241879b153a271c6bd4483a73235943228d7e853f5cfc0a4872b0b321dac3c1838101120a7c54e97930fcd0a7eb9f879b053e1f9c6b2446186ba4e621f0c3d709260f821f2cc6f0f3631ca1f0cddf0f3637821eac5470e5a5f821e7c4ab29cd037600280dd14c61f8a1d5cab114222a8456d810b26de164c736881c8657337ca5b85b306550e9641387de87371654a2f854d19fa17d43ab43998312536206ec00501ba1e7435187e3123e1e6cb808aee86534254143931881bb00141cd87e30e5659ac1fd849515e603743d28b35065103762c6966b07f6337c074872b0b32151c1eb8ab112625f94a1b8399289e50346b187d301ba52021d0d66b07f6337c3958599289e358c60f439b800a1f8c145893100c50caebe3806286531cac2cc854713661c82031ccdf0e56166426e85a702ae1dac031877f27ae358c206415382a6576208ac4a100e5018e3b5986e800b0ca40318ce7000a04545238acd1d4e2b6208ac06306520454a5b800500c6339c1958b5516ca398c5b7432b8a6a00142c88acd155e155c56c411580c652dc08a832900c60014673838f01123a6405d988f06562d941d08b6e8657018c1c7876b19ce165c002859109ca0f5c07681610fae4fd443c883f136a26fc38c8401289e1dfc07d89d90dfa452c3788fb91f763efc219878f1ec20f92194c005022a1e6c57a42ed8b3a54ea031c0630f3a045214dc47b15b104560028af880c70014578405d8ae6512a002c05d000a018c1d28115053605241d5838d2dce331438c8b3519ce2a5c67d8a948537339c1c680f103a3022451f8a3d015e0c3208ac3a500ba0014031879d022a0eac0a480f1071a5b9c6628a990e321f4c9fa8b35264a20fc6678d5b2a9602bc67d85031192355c200864d295a4dac0cf829b1915045627283cf03aa045439f9419166a1c640e882b50f3a164462c80f1071a0ccc298959e83a3155442781170e7e368208ac3cf0f3a07542aa859109ca0f5c4bd897907363114078838d16a21a4c1ea871906524b84294851b0a420cac2988c59032a04fc08a97af03a20bb2195c739071a03c42c884ed11a221d443f856711aa21143c8832b1d6d0ca662284e507ae193462c853109da21fc422832919a50f563ab84f30c9a317c057830d18b10f3e1e7873f2a5e5a0a1e7c3d7032a1e741cd8c4506420e9e1ea9190874b018c00283a6870b0d7c1b0831a85331be437f894480c7017400283d7074a207c1f0829900c61e741c2406380c60a641f083d7103e0f3a14cc3e100c605241eb881f1d460a645ab43e19d2a018e1eb881f00c611841eb881f1ced018e1eb881f163e0f840318ea287c3313c58f95a3188d0e9602e800509ca0f5c1d2881f032603ec1f0873f2832120c1d584910e32541c3ab93c30c8610448a182e713ce2bea248c3ab1c75120e1eb881f09ca03ec1eb81931c8a11863ce8b1887c339241d58a67079f1e746fc43a5874a1cfca0c83cf02923a5475843cf874a1cfca0c83e1079d0e9624183a50b5239221f0c4e507ae193ca8380fb01e21c64230873f182642ec1ee83e1217e42f41af88ad004a0222230c46109073a54b738b4c88c32c7c4cf8c46879f2c7c60e8c65304e31721d2cc73188e1804756439b874a0eac62240dd8ec2378a002c05d01ba0012184c64f0ebd067e19083331915037606e819f296e044c2aa85a709ca0c2439f8b35283254bc38c95490f3a16441c68ad51592296c078853108060cccacf8ee3056a3afa184c3d71d5234741e7879d28de2a6c19092e481bb03740cf4305815e2b5206ec1130aaa213c182873f01b90c160ab94b70aaa213c18281cd0f3a0f5c1568a891536296c6608321293d0c163b584e50f3a54bc39d95070c9e15544278a9b1246247cbea886b071a0c844a5877b01761d7c56a977b2e3d067ea5b819f15e614bc5478ab1073658d41828719166a2a820cfd4b7022615540cf873f1ba5067e0788aa106422a84547855507ae213c0cf8a61039a06f414b82ad2465067e579864f2a5e541c38c951b15b61d7c25b8ace824f096c7e64053934e)) (q (ReplayFast.packedGroup 6 0x46fc0f7924694cb342c6934a638dc21bac503958b268928f61d883bd1899289e37086eb2689281e37086e72691271e2a8884e937f1b04265854d109d09a6008823084cb09a48438265210109a61348ba692f73c741348f5a9167085430e97908d471a8c10e434188f64aea018c34100624b0496186c7145520de23d8479257620dc95e434191660d04381864f278518361438a1886830d0401888b30e0a1c0c41b92bb12f64b0495583f5137e406423d8b9917fa0d14584818d2d5e2fe21a0c97b11661c1401892c125560d0430684c727924aec23d80bb203118364bd803125560d043818705258222cc4df90190c1a11ec22592ba86830d045cc460da792183495d49bf92f61c0cb6288b292f722cc38185f900624b040d0863b0ca24f2495d80bb203211ec5fe895b2d5e2fe4497c5972ba1183623d8bfd17d21e8c5fc41c18c1a070231bc2f502f22552018c86d00621c0c51545ef813e24ba13ad04f04de3fea018c8b32d6a00c202bc05700fe04cc1fa41df84ea492c13690a48063289c45993b703be10ac51389c710da17bc01881f71429126e56a8ad90f2a2b6a0efc8b32792077c51385f9138e21b41fa8a63137e1c1431b84cb0a9a16b45038a151446288424d81f712f61f8a4dfc65914ba185c4df4637938e335c51381df07de18dc51e98372d7e073c1e380612766129a531d3c90bf2196c30b8a3d942a26fe4df81f71479298652f8a610f2a296a0efc1df144e22cc4e385f90342298c1fd85592789298e5318f151f0a3dc47bf83e308f62ad2531ca6307c65c7c52a82971505077e43681df1455285e9e2844b27c1077e51388b3138e077c382484d945a287c3d18a288bdf3c547c28f8713ce3dfc203866308f617bc42641df83be10ac2258a17006340d498b80312621298e5288ab503ee5c7a0efc5f92792196c30b81df147a07dc1f18a50947b48ecb8f81e114a9077e78a8f851e9e3dc47bf81df07c611ec64a4a2790da289c3278a2a94674f242698ad715962bbc25b9049268a11ec99d4a2790da28ac45985f903421c1431d96ad098a165c03995d0942f0f8c50f4a07ae3e288a4f3d8551e29188e9fc94450eba144c31149d38f2a303a4e3c8b3007e113c05b809512aa28620fdc1fb03c2491a4dfcf4f137b077c7b8499f83ee48ea4c1caef15ea1e5457b497f92fe3e0c0fb931492ff07ec0fc8f7092f7100c7bf4979a12a4c5c152926e92ab34d41358269214925369419349054a42824a5c1df23ed07b60f68f4703f648320f6c1ef03da3e0a498ca3303da075c7a7492f82f25e8a48fc3f51d062fba46fc94510bb00d442e427584de09d484048c98c12183492348b38176251220ac42b082921be3068ae92d1d21b637086d5269d21762278bae90831e045c88730907f22bc3b58d128edb4eac30b8207034617cc33888bb2d4a5afc9fc876c86832ff41a08be8906f112c9e448218df225323e1c6ff1299167601696750b3912b62568ad6816717fc5b940318062095423d84070f8602ca40ec81d09765d12058c5e508f602c240ecad7097a2b0a40dc5fd2a11205650c8a250d5228ba407c535166d0a8657782a1157512e6b368dbb097237123f3c4b915a91f7651d8a7f018e2ada3e4c07d09951ede51280c714311e865ff840317ed1d962a894528ebf2b642018acc8e6f3ea47e884e71fb11cb601290c48e4300948d1470da06a47dc120926e824f468c093913e8d5b40d4352d1f704b64c5a351c0352a211a6ec4581b3008604ea347ce611d3d0be60d5833b05f1199e0de8ff68c8b0b3480a434386861f62313c005015e2ad22d8d211209e09049434573809e504a2a7d3f129c114cebc09501039d141e23d933c8a0b053c678406794a2019c55944e98e820afca2d449da55609348fb446f8e8632b21d5d1a504f6459a0a1c19722ad00162b9800480cb06540a14005800a1e5c03243999eca4af421a92ba80cb019457941c183825ee4356438fac76412a1c6c4e910de54c215ac5910fc5074626285b481b3509c0b0406580ca036428287e281b300143d080d90a9e0e3403294b70fc6522c0788a45098e074206cc00500ca1f8c299859101e21c741c683372b3e0ad4b0a81a901f6599c888911b0ef2022412d8a1680cb00143d080050f2e2bdc032979d01122b6c5248ae502925eb43e9932501b22a3a032c39900c90d0e433848080cb00143d0800500ca1e5c57b4065800a0cdc1eb8f35071e150c2ca85b109525e74a2f80050c860eac322838d0b2611bc2a0868f029e12744978933159e2b9423380eb2906521ca0087d30fae1f641a185070a1604140848065297e2054431886705da54c43b087650cce579467e871905f21d3c2f58627086e221c04693828d1f00143cb8ab088df127450843abaf3a150c2ca84dd0b46055c3b594850b0e022412f80a1132611bc3378272871f001419b83d7071e001439b8797142203ac1d54645893a2b6a321c5430b2a574c05b8ca312a90e3e2a185950b625e7479a84dd0b46055c3b585870176022412f8993071d184e01a89d2892f15ec24b460f99da5752300d4150d1d12fe01684be8bef095451345f58e7e17da204c5e9081117c60f49818880f11ec20345e38e7633622d9c591137d167601689bc8a0b141400245738f4600122b3c0273001156639586128aaf027c41545038be6) (q (ReplayFast.packedGroup 6 0x33ee918926f03ca3d6a67bcd991b2a1e546cb4cf18d6e364a677c84d19d7001466ecabf15821e5455d4cd980725d4264fc4cb0e012e7e0ca93e28b23369c0028c0689db2e7c65780f10b2214bc0b0938709d9326e5ca8005193632643cc8c9e99ab1af45324cd39292333e3ae8551010d332e97b902b04b647a221fc95b19521f0cb32843f15d533066608e02998b5e0c10c4cad995a3312598cb311dbd33169a486c726953306c2486d9250a09e48514cad8d9a1b649a74aeb95d64c4a64ecc9d1f0132a66549475247532a665481db1e9247da654cf4703b23dc236fc6df268a1b649a146df8dbe1b949a44ca780b6337260fc74512b60b1a5fed38930cd10ce2198bfc92b7256c60f931503b2483264ed20b03b64912643d34f24920a1499a4297852e49122f6c74d0bd909f613e8c8387d64f8a640d349250609248254c4788664cf45fec4391efd10fe21f933f087e2ff213ec27d188d10ce21984351f0531ce7f281dd209531be0138d3a8bd717942f5920e84fb09f48408277210d09f6141827d246131ae62e91e9059e434262ec2cd05ca4412623d09b248209e493e4c45a8322d440434c1f983e256a0f8c1f1241a3d1c0fe91f683e331140f881f31f05269e6408c870f3a320a4d0c9a7134a1e744d04c45a62a07d47b84c29a6964a0c14090a0983f079c0ee91f6983b34fc64e46138c263fea609c40b2e7a170c0db4c03a09e3fec13d90048d7b0d041d5c6bd13c60eaa32dc43f268a196c8264bfd88ee41325fad34b050a4cca5f7d34b050e42825e4d41b2712129c2654bc796de2efe1f58126977b428c7cf825b20f92e9e823825b24112dbe90393351667096c8224afb8396073400896d08c87184c321825b269e0a1c8514ae993c6049a561c61924912a5e42781d294e33d6c7c382811e390eae1d591568d7b29c435e924b04ee4a1a538d27d266e09ec920495f92be130cc17495ba48e46fc0f9923a8d7b0a1413f92308ce7129c0bac1750995196e23b933e8c874844143907c8c333fec12d91be8c27413c1438f9e88eb482c12d9048887f5e6423c8475208d0d061a0924b24620a04840434186822efc13d90a486834a1c1439086852f4d1c143909e80630a5c01883410b2e1e143c086190c06298c21f92c10ece190c95f86132f2a1af2309c6d917f62fd49e492bb080610dc23d8c031eca4064a6c85430c26235a321d6e3003a256cb2088372031186601883410b2e1e143b58b26887f0d042cb87850ed60a5c0188ce7164e4f2495d80bb2582196c80c434186825ab414b92c1006227c421f92bf0db21e0439587e30c864b8430c93e9175e4f2c66b4643961e03ec07790f6887f0d0401896ad0c224fa45d78675068200c430893e9175e335c14b96ad0ca61e043959535257619cc21f4341852e4b0401887810682190cb6193b720324aec32dc47b14450d06b5687810e461cac3948a71052e4b0453180310c9e196c38493cb2032335c33b8bc912ce17849e3834112b529c601896ad0256190c4df87810e524f2c54b8cd6937f18443278b6e92cf5ba42618073288902c604680b0925f2a74b2a8bd88d6b076c7b246b38db24afa339c03f040602dc04a91b48cb72ccc5d74643975e4e9c4a2429794c600c43c0865b140e1acc2cb87850ce60a5c394854d0c86259c63546438d660a5ca7185970f0a00c43398ce7098a26fa14bc65b140e28ac359865b19ce190c14b962f010e25fc50a46438d66196c38484c519ce165c3c287670f0200c435a860314e258bc48f8cd70c861cc248fc59718e21e1235acbaf128a5a1404c9469042d1ace32d8a070f0200c435a8967174e1acc5cf8b6516c618740f79751007225fa359c6b50cb6281c3c08ba70e561ca46038a630062303c3ce892f07de2ba43598cd7180e303c3ce892f178e00fc48f8aed15f6187456146b387de247c60189670cee4fa4a228bc70c3a4b8410d8b0f01f61acc077906b04da43825d3c65b140e38f435ac6b517de2d925cacd1917292a5e38489c796c61adc4e346b594c61e04b5680310e56196c38484a90e322e9cb8987e32ada2ba45f78cd7007e105c5de8bc505ea546c0c880e916a24f1435a8a9697df00c432d96ad14c619dc5e488f31b252e9eb5680310cb604ac5d38bbd8e122ef45e4c6b70e12271e4e384ca977b298c6c98b630d6a2ebc66b84cb007e556457d4ba7978a2f2c3ce8bbc974325bc3ce895892f3281c4a6874d12f104ce09c81330a552e665cc87a30f3a30425cccc0916eb1e5c6054a63834206945d7492f97de2fb43cc8bf28ceb1844b62981f19ae003c5b1412b8256256232dc0310cb65a64a5a86110f0219743d986bb27d219d43398baf19ae2e443c2803f0b2e5d441018a630e61196ea5a80310c2224bc32d88f316df2d8c5b2d14f175d2d8e0d286771b25196e32d8ce72d592cde5e48df317952a565d08e93174524bea5a80310c22193c54a81a511e624bcb564a95975e335c101803f11a62a52599c945164e026405b8007006a55b41e3848e964f2ebc33b8e2e94c7298c5618bc6963318449f447258e4a4fb214bca1f14320a5c50a4afb816e3b045614aed927653240c84ae9975e19dc71783c711652b0e01f93a7016e02541324a978de657242654a9584ca2862538ca2d14cf28bc3cb8a1e905720ac10d41ef83de075c0f1920c83df) (ReplayFast.packedGroup 6 0x9e49428a8b04ee09f64e3933484f332043058279133e1c842f2862d11421ebcb4d8301190658fa049c4a1012633044df409380aa024c94286b32145024e05d84a1029613b40448c81111e082c0ea8093133e1794026827d058d13b625081c11982261a0e0c0550c2105d631688a311221a42069c6df13a232b2049cf830db205d2034c2b100ab12840a582ab0176024c02a934900d25b8437a898680d33bd477b898b05561b0c0ea90a300d2082c7c293170e9a261c036828705064cfc9a79335008e1814b00966106dd01a636181d50c864c5a02ac14b012602ec15586c30942075437b96e12e46015410580d3009a13b430585e50382009c330874d0c5a228445487af0f7e5a6c18082ff00d2048c0cb919d23051986026867513c6463a0e0c5e50c16413c81a963b038218b45a188a105fe1ebca6a44ed809a4d2c0e0933313c64682069cf910cc25b843618f831e2a3e1c7b8860b0bca1d3431688a31122034c14288df1ef9034e04485090d0d0156b70808903aa31f44f084ed0bd6182c04496e113c23e44330809f03aa015435b80d30e9a121c31688a111121abc21f834a8def024c05d814b05561b0c25081d5131a082c51386f72c022b0c0268987164a182c2f28b270e9a18b445088a90f5e1efcb4d830105fe2d0c0138d27087201a40918197233d2d0e815836b20892c9e81a8c6f26252c96850931505064ccc8d0836b032a4bd4a4282ff15362a4c574c79d15412b0e7c18f1d1ee2182c2f280510e9a261c316828311423df43d7836b29aa2af617f8f6c944f052c25080bb0126263410582ab0d8607544de898717de182c2f283290e9a18b445087af2d3613ae17d82ff09d6281e78b8780937b3e0c78e8f711f0e1794028874d131f0a1c163498d81121b0c3e3c1d518fa1adc321c089177a01442f5860b0e9a0b1c316843f0c8622845b796010f5e0daca6a82ff1995024e05d814b01120aac36184a103aa223c640820b01264a147c2904d262e01343a6898d269e1bdc9a284390f8e606a4c6c27b130d024e04980bb029602242508c810c16223c10586c303aa17944cf862d11421ebc13c969b0e420c04b1f89e327c51c864c7903484f33c541248f5a8127052c04482ab01762e7c0b684a11902182c0ea8279250a024c8514279829602ec447820b0112128464082ab0d8607542f28175009a267c16383410dee09e421c8721131a00024cfc74d2c76263e124926e82eb3e0c7ad8f1d02ea3dc2250c14b0942083404480bb1585128625080888deb263c64344a18296083405d888f0942413437a96e1133e0aac4de89bf190e271e1f591a2937f2a243cc8a8e937b26f4ac58982937b4d144c18aef0ca620724cfc2b10c9e2646313884c8deb083444786f5055626442848a8293232c6432146f58562083437a864f0c8629924c7c9e3234512862508088931b048c0cb498794fe001450c48df93c63cda13cd09f04f24a02359c279151512860a584a1041a02ec44786b30d8e2c644f046b3841a223c2508b190d651ade8fb825b20691ace106821104ca01340ea89e103822dbc574820d0c862a2a33ad31903824c3a308ca2b0be3001455e45ed850a3df2250c211041a075436186ff0dea022405d847513c2198c2508bbd09db099402681c106972ba45b742659e8e096c78a41eb944e38d496041db84ca46d20a5c1db02961e0466c88de82eb17942f6414b83b607ac308867502ea0d2c30d8caf131e263401887810e56264438c8cab0e7a03c49708b2501f6232c8708f29223e4484276951b029a052c02685f1004e55aa1a5c34b0c37281c35992c082eb19d430881db137a1c245b281751a16003c4e341758f021cac3848945013202dcb64800f16c61adc30d81748ceb18440f581db0e06261a308c1eb03b626f433a89870c22264653187810e461ca45b2867713222d8a4c3c86d14b913b63c0872b0e3213b4655467583b607ac4de899f0cea2ebc33b89870de6298c1fa83ef164e0f240c8897716a1261e0188005130e26fa4cfc9bd03d6076c38284a900621e0439587190fc65bec52d486d90da267c96041c18cc61e3c14281c0937b07ac53041e39a66476a0f0cb4303c607847c1499f8d8e4b0a0fcd235133e3d3a0f5c1eb137a34647a781db246a48ec0fc96b5248d34660ed89bd133e48d24dec1eb03b634644a5c94b03c226f24a5cf6503ca4aaa0f5c1db129648d48df81eb2475252e0ed8d331296476a699c1d903ae4aaa35ac9310d6a476a693c04d30352646b7689909a3b180c3c04d198072342eba88780993b3fec81a81e51e29076e0ed82ae98e7373c6e487951ba1307e3c78d44977f44fc8ab81d9231d10fe142828313c25b845de41db83b602ec8a7888f01122b0c3618bbf16de10fc4f086f52dc231f45de85eb00a20a0c60f443fb0961e3c142843f1a652efe05d82ad0112453c5df41dba29e076a59bc2ff2305076e156808901762b0c0ed86f70dfe27845df8b6f0f1e0a14c258b3708a231ca0edc0bb111e0ab464e865b2c0e076cac496010012598462a41db81760ab40448ac313c2076cc258bc6993b0ab404480bb1586223c64e96e1177a2efc5b782831a6234bc3ca8d32993b0ab404480bb1586278464e8b6f050a1e3c6994c9d977e02220edc7010cb6599464e94931a16076c90784791fc9342e7c284791e29)))) (q (q (ReplayFast.packedGroup 6 0x55ec11782310012077ca97820b832e049a0efc1750002081c155884d0ed6034c002820a82eb0abc000814b0452077c9a7800102960ab40ba898921462bec4c586ff1d5e4d14b3b8011091608b457283c70f1e4cd2134c1952345077e0ef82ae84cb2f1c1448c1e846b001455a41df8002052c0ef82298c3a603cac441df83be05d20f5c5c30b8a09a40e741758002052c156870115f6262c4c4878103d6073c008822d046205d45e495c283d71e04380898b0b8617342e7822f02ea2f2439841df829600044c4884701124f0437f8eaf002208c49cb85c503be5b745de89e108ea12fc0698ba683bf00040a58b3d01124f04b6e826483872dcc2e181c2829702ec000888f03fe052c0e780070365052e44785c30369027e01c8d3c80d31874b6e81ce80ab53244a481d280a32a2c57086a915ed00060a581d5000200c40028051249248d437080550e8a027c0349247042a077c7fd82550469077e10a92350dc2075411440698002052c0289249246a1b84018800503d601a401f88d304d901a60a5800100a2027c0f580550ca60fbc1fa923b246a2ebc8df8213006a155c0ef8069032108d615485e5046909b60ea828280ab01449248001246a1b8401880050296075402a89451ff609540f592470bca48ec3a682a9046b203440588a5112218cc316842b04fa16e20f5d249246a3fec12a89450dc200c400281d50552202c4488235292611ec13e92450896490a02ac27500a2492400092350dc200c4002814b03aa07ac02a8229ae4a0ca4114405580aa07ae0f5826c85075c94114d235246208f484081db054608a213ec47b2792490a136c14b0002084c01f88d300a2492400092350dc2052c0ea9081054a5c9491842358d1a16ec34840d3acc21e12028c0010176335c136814b0002298c04f80bb19ae034c13e89450072083c3ab86030506014451941df85ea08d40ef405182960004531809f0176335c069827d128a00e410783ef0aae01443ab8603050624a41fa96e900fa1cf40c88b6303be0bd2141c3f515da0fbc01887090e0612a433b8967046a0644a9794451202241449188f70a6e245211ac187079208d4040427d813e00040a580d301762514b8a821b0ca628ca069c0010176335c069826d8d8621b458c861a82eb166462a40d381a6260a028c1d525824aac95f908f02ea1d342f28051131e4b0a0baccd703aa4b0495592bf211e182c3a685e500a218b445087af29aa0bec17f929f2ff60dac00c82c081a7000405d8cd701a61c0c384814b02ea126410d417581a6000438480bb128a052c0ea821b0d1605d413e828304da0702141d0a12146425484e874d053507065468a890f2a2a3a0bac1d525824aac95f90192576182c3a685e508f6623c0ba40d39306000405d80d3013e25140a583f507de05e40608651072e083c01893c9050e070413782830de6196c24d4283806200140a581d50e0a050c9a79341095211ec14141c195062a345448a81146a164c25b853903810a1e32889452792083c9608f6520324aec41b893d05072b6456a8a3f0a7216340e0cc190b55034e0a58651000202ec4a2820f006200140ea93c901a602240e0826d214609547cf41c1854e20341ed81c10de6196c54140d3a5823d94847804d05061bcc26592c3090e0a1c0694329812a20aa163c1db151507ae00081eb02950a0e96092bd25760e642ce41eb841e217204fc275013e00040a582830c36562c0f54283813e184213ac09f1185050e13a87d1028507060a189e704aa2eb49a741439e2a2eb4827409f800202ec0a581430382027a13cc005157628043f180ed2a3507064a282792a0e180c3818cd70cee00c40028a6303822444a2241c1a832070213cc2790e1109f6825904d1f3e58ec2f28c2c84f3251401880050d16082e55a8abf2e3e1d349a485072095027e0008143013d070666b87030cee1c24018800514c6132c4888cf0828700040a5864f19d600c2069c66310dd027e10d814a80ab000410a814a8003052c25080552492380c92380010556022405d8619041648ec3a6923b1e9e2bd43ab947f21c204945068093a77e14a49704069826a0b94870400180aa492425092470bca380c0a581d5011202ec30c8ffb041609247a7923b24621d34034800121025b8492588c90c5a228c42597ff275a490a000c06d2486011c3028415000101a6091814280ab1284049806900aa32b4b70809f0db2428c4df828304f9027e85089bf05064ccc1f591a080ab052c2508055012601a40e082792dc25c8c04f80d3262e2a2c643836b078e0b1a069c20b2e465b840ea8a8b0652182c2f2834b01a6013433a874d0c5a22843d794d505f60c0417f8a0725e50d2e10596e12e4607541f5836b078e2a741a58b370cc10d2e55e8f7086534c545fa836b078e1eec97a409fae465b8404f808913c20ca421f8b6f07923312194cd450f1e0d2a13cc055012601a413c90a315160a1c141934f266a58041b583c7262e0b1e3dd92f684f3052c2508055012601a40e081d504f2082c16383292c022a2c2759883011113ae7cf9035050641145a183c70f750ca62f2860b137a013454583290e9a18b445087af09d65352163c0893106412a13cc7c70111070604c844f276a00d410c40d39e6e3e1c4f185ec8127128404980d3029602ec447820b00aa12840ea81c10112) (ReplayFast.packedGroup 6 0xf5c32786c3017607d60a180df942a02bc52a40958c9a000437c864f034a2edc0fa8c95012a5e7c64b956519250146028809f0416084c658409f800200ac338914a80a3000437d821300021bec1058a60808f0a4c153402b8056000453680df013e000401585ff03420d04136875727124f34391800f008e0a84a7c866f09a6127c5629343268e1b34028426d8682027c329802b041a037c9e484d32cd60bfc57787e315962b5c40e956481bf000401580df013e5c54af341fb8c9e193404140df813e00ac13682c70072037a0f0c1e103f648d2163c34b005609b410d832884db027c1a5826d0592194c16342c980565ad413683aa858f0aa416484d3058d0eae1a581f9193509b604f834b000200ac361864f0df25b3404496b503f207d404a826d25790d2e04f802b068208343ab80010bfe068469e800f078a188a153d2c30d9a4afa149c6d50dce4d2a0fdc1e103f5027e04f827c83f707ec7a7426f9f6a411c273905084db09b4153880d07b6342411d8d1483f3252c0fc409f8056027c13742838e9a623a137c26f06960a0c10d426f86960754137829307ae1b0c14180010056083c32886f92792022413683ab054e20341ed96ad1a120f0e228988f0f2a0c121d5cf6520324af457392ba86970eac000802b050609bc2ff8089036e09b401c8e3f03c2529c1a59230875700ac141826f2d6a29841d5808884df0004ae7802a84db09b4601823b04dd050e80c81431ff50eae4a58cfb193a0d2e11d9234852702241418a6504da0a4c66e429bab522de2141c29b05060d060158329abce0002141c2ab19a909be918826f250d09f6141827c85ff0b1c164c6d30dd64b0a163d2bd0daa4d1a015c02b03b50a8e1f581d8854333fca918622805700ac15080bb011216c415182c705920eac54542c98d9a1b4cb2784d30ca600d2151c0890b6200041a08e37010a0224151964f0da62a2a163c3ab1c6d0aa6bf28aee817f133c151856f0b0202fa152c72309e50a8e34b866f099d0a8615183ab000200ac15580bb01121bf415182a519da0a82152c3ab14c90a8e01580010dfa02ec67682ab068229941a0808900560004150c9a10d261a54a22952f01b7065c0ec402b8056076a042c5fb2f9500d6906904b04824a0a018d20724fa0904822402b80561af4526402b806a036c5d9820b00560fd41f78031010a18dc36a9787058d07665b48fcc81b7256c01a802b19522efc1f581d900621f0c57586d301b50a6e35e8e3683b34c3c92081d9240d0a1ead58b7c8507260c3cc879f15f109f6ad38af083c760cc89f402b800200ac0edc0bb176500d601a8c9b055a00d404297e5054102160f19234806b0ab401a8084812b30740fa864d1932325425b8c92810b02244d3826d0526294201ac001055a07bc37c820b0d26025404481db2b1a00d467689a114ca1934b6e8b51010909b691a925104f64b0a134d2bd1bae49120f7c1ef246a592495f420b8d6a24c491a40958112563404a94690d6a30dc8df41f5800a2e5201fd3f929d100c6925921103b24c62015c6fb12b5000601580bb128a335c01f803100025f8c43685f103ea082c101875707de1c6439587e304cb2bbc29788d12c6a052455683c91489082e015803f000202ec66b97e310da29744a28d0b000e00e4757817483eb00ac01f80010176335cbf1886d130507b64aa8e88838b016c0bc977482eb25fc95f92ab03fa3d920a5c1ed23b63d940fa92be807f000401f817500560fbc05d8cd701a722ac1e3960080db0a2495c40699eca423c95592bb257e1d34036403f805600040ba803f0c3a00c40028911038900fe000802b02961c240ba8cd713aa01a45d7803f0402075430e8031000a068c3c084170c0602dc42180d32dba1e140e98599190a082c6c99559307d082e5d786c314ca570c7c589cf176a1b044a6897912f6130c5d541dfa88a4b82034c00102ea00ac30e8031000a01a466b81cf002e07165b18cdc80d300040348174829705d40e2864f0c8e00ac0008203175e19dc30e81a3088617840158031000a052a0e2c175005600c40028001038a335c4a286770bf2052c74841c582ea1bcc000861d0346077cb428eaf2cee005c2b781c483bf00acb628bae82eb00ac38180bb000200ac4a282031a16001c757414b95762b043c087230f2a2afa015c0010296077cbf1800102ea081c65681df040a07540a593c1011202ec4f08c7d0bd61824105920f262e3e14826802b0e9a18b4451884b05ce48a417282cd22424bdc0718f7505924cfc99a982b08121e3ca8d8de6841700040a593c102ea082c04482070176278463e86090bd632b40ea86b70cc61d3431688a11112099404488b52e46329c1e3848716de1e3c35542658002052c0ef80bb01124f041328bbc84170ac40efc1750002052c9e082ab0112077c9d388ab2dc25804a42826c83bf05d415586c30002081c0ea814b2782077c9079349262e09a49a785eb0c121d340b6862d114220c491482cd05ca4bdc89082c90e22236cbb8933505f60d243c783dd0785077e000814b02ea077c103808905564f0405d8c7d0d6e1d3413e94c9041509f64268275800a2afa136c195024d077e0ba814b000222d44c58205040e09b40e9800700220184b6e822d04624e5c2e281df0e02034c339426d829600040ba808905564f042e185cd0c3e)) (q (ReplayFast.packedGroup 6 0x260c030c02b007e016400080611dfa4f9c75785d105510186015803f00b2068c000820904020154030849300d21a4cbea839907ba027c05f4069807e00ac10487570e321cac0008061008e1f8c0fc826507dd018602c820900aa1d5c10081a30cd6187445993f92ab2003c040403f817600040ba802b00d2018437886fb011200fc53081c103e24f040e1406980d200fc677406980c2000401f802b00d25b4cb6696dd1d5e073c0a5861d03da38fa034c061000205d40448693007e00ac0348a6103820a440f6908f25860f1403640698452579cac64061817605d401f8061055633ba030c03f19de00040ba803f005601a40e081ed115e04bc4c5801101a61c1c2d081d32f16188426583ef07ea08741e493ad00c2117a069c6172e0901a60ea800102ea0224361803f00561bb4377956d043a034c9d6845d00d2085c0e089cf03722b245678795159905d601f827c80c3154c0c8403f817600fc00080610056068c5db869302ea1bec37886fd229e1f8c24981f127120e6452a8a53094a1fcc52b4175807e0004030802b03323abc0e781cb0c3a05d438395e717922ecc2d093b28333001c0088d3d017f04bc5d9403f817600040158061007e193c04481a3176e1a4c05f86f103fe560437e849307320f6c3bb9549109e143c28880512c9e311c8db40bf80c2193c000802b034602fc02b87070c3a0f6a05fc0610c9e000401581a3176e1b0c37783a10c420754044844d0ce6262c0cc403f8c9e075404481a30d261a5436182ab2a0e08743bb95cf1a7a4eb4004800f025e00fc30e819880c307e405d8001052600ac03080bf055e0852163c1f105d5085610a83e4817f0a4c157800100560a4c0309513276e052c17540618c2e17cc75796bf0cb2001c03097eb0aa250e405f8ade852700ac00082c7081207fc04482c900ae2ff414980352c9e07843728de48593268c16480be8813000401582c70eae1cac38c83ef0fc6102410a826488131d5c395844d2a250b1e0d18617040e080c3298bb30ce2134c02b82c68733021448d42a983460214154944519a502561cc9659086e02520bac1752d410f960ba8a5c87bb54bca0c86a287431c1c24986950d260e841ee8d010a261544bcf867287c712b4577439987323d921eed3f91be90f6e34982a8850336bc0028c0e838730a41f281fd03e629c40e185b120fa0a048e44293834619c43b6812f1316028c14943c583c62bea1e1c00100560eae30e83aa852702143ab94450eee0a4c3ae41e183c23c521d5c66b0d750ea60028b9887333d6c11b8f46812b482404a92ba833301a40f68217073206643a683e31a3617a4319862d086e18247c343998732411a0ccd319206a06649374399a682066493f434b805a10221a0d37503250bfe66d81d28593068c335861d13e21ecc2f042c7854a4fe467f42a9a7f21d5a08ac11512c10a9e6db8dbf1b9212ac6ea40e581ca0b020efd3f909f100ae0ef800100560a863358cdb0d7509961328a2a852f5bacbfc42938ee22caa10ac2150dd61b9495f4215a57a1b9c9a141ef9b6612e20f0cf5b04823d1a0efc00103be29b40f041df800200ac37880890176563437681ef03c208540008695034a1bb43358a6103be04ba134c399042e10cc940823b2091085e941823b209507860f0800100561bc4376821b2bcd078601580010dda1bc410b81e101121bbc335869501765634b2b81a511f2298452a8bb7288a1f8c1d4977b14a610ccab24213992632943ce8ca0822b00144e04095846e49fa02bc3fd07fe0452028c671107d00ae01580010b7a124c0288671034a025402b827c812b021404a41f985525f9455d81f58f362bca0ebccf715b61e5c3ce8dca80af00040158057028717fc9e8812e813f00443f4405780a2015c10a805100ae07bc00080890d2a00ac33881a5013e050c0eb823103bf00740ef964c83af02ec1eb86c303e9050e02b805103de298204fc05100ae07bcb50405780021a54028802b0ce2069437e8ced00ae0256311875680af16f4044867100ae0aacabd8a651322184a02bc95b14c1014600080510056598c04f96b500ae07e404a4057800200ac028809f2cc65c9402b83d72d6a1b0c04481d703aa050c1e196ac83af07e45304057abce193c677405180a200042f98057005619c404f821303ae155c24983ef07ea0694410827d0ca618fca2293f90eb232f428984a503222b1414b82f483af0144b3280010be6015c01586710426027cb69882105fe075c67681a5288a155c13485510c7a4fea134c6590c2a1294562826914b9075e6588c7303ae09a423b87fe80af000437c8ced0df6084c028802b0ce2069402b863b0ca2155c1188011001200643078429000219c437d82310012004404496d32d7a06942f985e109be0fd404081330e1e1c4c41c420b87de078e1e394c680af000437c8ced042601440158671034a0a4c5a880010df60224338820b04da5af4b3281a50542112422b863900f61c9c02b852b0e1e35e453087ff03ae623c3f1874909ce078c09a9110854360d411842938ce259341184213842600042f9937f0055084e67780510056000433881a50be61be467694450c9e000433881a51889075e80c8ffb03ae3f92105c09928d1014604f821300a2027c10582ea84db39cc75e824d1c3d0146028809f04160256044802b012a) (q (ReplayFast.packedGroup 6 0x1f8c54c97070fa61c649928b352a9a353a062c0570b2e01c401784af30be0ad42cb979519ce538c2548005070229a43138235012a1f8c55b8611029203c423380918d0605a202bc02f00e252dc0488495296e0e0411a80c50fc6015c06940c5a96e031407d82b529c612a42cb80050b460e043b58157017629a431387e3000a015c18681611c02363c3ec85870d06219c59640c5856a538c2548381098a1f8c02b80c501a70284282806c818b165c00283810ed604140028057061a05845ac8d890fae1f64233887910ce1012048d4b7005e125401780710b2e5e5467394b729c612a400280fb018a18445008ab70d3e024408380d30141041e2cb979519ce01c400285a302ae02ec53486270d0638047df8fbd19b61ae2069c7630919031611a807180e228ba061c0e919be5eca038c071143d02460748cdf160901c6038879b0c2101c6517802f29c6131467384a914460e042cf8091143e27d40368a25296e0a7c233841b012a1f8c26a858f080614c40388a1b0e7204442868853108a21940448eb72706095423e4091805e538c2628ce72826165c5118123031e287c03680910fc61cac66f832b19fa03a40508c7b073e1ccc39f8a1b11f655d42b04091944a03bc40a986a80e3532459a86250e3201c2017c0c3005e034c3f1402f805e2b6406180910702165c1c9962f009e330c5578089141e05e456640c3805e09d4048402f812200bcb17804f29b203ec3f18089072602ec06180af170604e40a789fe818700bc04880bb0702022402794d90fc603c438e94ab10fe206417c962f01f64fcc28b839315b62a9c5028a550f26308c19e8ad7147e585461582ab035201bc5c3405789ca0014582402f812200141c08ac1121e242c55a87930c22339c036802f0fc6150cbce8ab700ae52dc04a8a69029202bcb9c84d10176097c3e98681297e54c41e787890d4e0314061810680af00149f084a9156a1cd41c08a0100c2015c082c62714d1015e075853d0b26058446c847f0fae1f6438c886310ce578c3a7402f8f261cd42cf8381005e52dc6888094805f001455a861119ce01b4272853d0b26242c4878381140203b40308057280604b422986290c56042408288cb061a053431380ad0fd600ba0bcc14f02d505d625582ed10c24e0a0b5c40301da16cc0a5d38702d502465168a672c5e013ca6c80fb009e53643f1871d291e12a49f9852d0b2e330c044962f0702288c51780bb13ea28843c9813901de0cf4515845310fa096c0488a2482730cf40778fb2826704d446b41078b260bb426884d909b6381c34281ad110d036e38c872b2c6a1f8a069c04f29b102fe0a48107017d032e70982411ccd02fe29a8a7301da204a050caa3000a287204aca3b000a284a036cab3000a2882030c061140101a65a38b4a80c30cf455f405b867a314a02ccec913f638a202bcabf0e3a1f8a023cb1d17020edc5aa40419e2636447ac403b804a3cea015c04b019500060158041008e0814156802b0082011c102803b1dfa18847668001016621cc2de93a3007e015c37e805501120f2c6de8031006a16c43c7870d0e9a2be202bc02b0082011c102803f04f9015606a97a30142127a023c05519de015c020802b00021bc437e8ced0d26068c02a8047007616f45a880bb01b6022202bc1f900ab011c01d8001008216f401593a300aa1bf415596ab011202ec0f080352c9e10e402b81f114c1015ea0d81f114a5015601580410076015402393a3058d0156023803b000201042de802b2746022402b83ab00b202ec38680350b621d343668deb0f1e015202cc3ab0b7a4e8caac80852712134c05d86972c9e19bc24f8ac480af00ac01d800100b60bfa02ac2a30061011e0158041000207fcaf34041805600ec023804100ae016c757967d00aa1c1c4c4895f176501560158047007600040208055081617449f3805b1d5e0aa446140578816170c774405597d60162020c02b008e00ec02d8eaf00aa59f40d1800100ae5b34b69814b183a326c5db87070112010404a95cd0986084a02bc03b0002015c2de8bb280af011c1944055808e00ec01589892d5602ec5d9893b1825011e01d8001008e16f40ed4047808e00ec67783f507de05e4b9e8d3c808f0004015803b00ae011ca83805b00aa08043b887770b7a3c8ca348bb280ab23f454b404780ae541c38c864f043a00ac01d805b00aa01840d18001176e011c30e87070952065c7418279143d018602b864f005600ec02d83f500aa0fbc0bc819080b30fbc2ab83f5038a2eca02bc02b007607e402d83ef07ea17bc0e281791766080c02a8190808f0f6c0078d3c807f3bf430f80591d5e0154667403b805600fc02c8001008e081443980b31dfa4f9c7668eaf0926188430f80570dfa022415682a90176018445d88472e2e5d2403f813908b200ec0998ef31c420a0c7704061811200d42d882ad0e1a1d340ec83eb00621e3c6a381c31971015e015803f008e08141574047805600fc030804719de3bf42e18ee927ce02ec5d983c507dd011e0308cef005600fc104804700ae1c1c000869307de0fd405d820100b22ecc45781e313160f24bc587c90321015e00080470d261a5401f802b0402082403081a30c3a22cc377805710d6210c677874109c2022402c83ef061e078c38b8bb31cea1ddc9ea4047807e00ac1e18209008e) (ReplayFast.packedGroup 6 0x2c4a1d0ca2d00462bc2175ca2905d62aaa1cfd7170fd90e6e517806315e50d6631f8ef8846b0d6451a83bb04690e665508a4907722a3a1c6cb8d0f322e3a1adc73d0aa25f62069c55501a50d661de8234867b02fcc11430f95620c3c5574329865235ea195cb17077a2d5a194c4311af90c3e3c98aac861b28ac3cc8a2886130edc1d88b8885ff0b1c5dc83b517b50be667a8a9a858f0b1c1d683bb17cd0b1e5dd83b117950afe5178a2d0f2628aa14dc28705350a9e506879314210a462e382c4846b29ec1df8a36842f085c60884631811085e0df8c0b0f26301a0dfc79f13a506b64f489a280bf0afc02f4109a2760b3c89e41078722599a05fc0bf06b5036e2aa83c70e7e045c47e831f007f00fc0a04013802630f2066c799189d018e1458062817f1e543cc8c7480c702fc32487e300c602fc06d8ab101e203345488163154d0336a0d8aa5019a2a9a06dc023147102fe3f180bf029e0e2454c95ef0fa62be4413821714ed02fe05f855500c61f8c29785a90712036c1638001197a541c0279521037e54da06cd83d2716279205fc0fb00c61f8c29780230b52064407880db2c6a42eca83875705ce4f0c858406380c6156a038c2e72161018e3f1852f0b1a053c03880bf01b203c41c496352de657bc38c87d31bd64c94a8b8a9d166a018c5bf40d9817e01c40a784d50b1a166c3b183b70f2a03640cc80f12de6041c4cc87d327ea030428588d5107622543c884652ad21a6424484a90946376206cc0710a5e0364b1a91531d39036605f80710b1a03c43ea96f30fa6209c0448215168102fe038814f004616a463b80f107121e540008c75009e022405f87ed153a1f7c41787db2f9a318205fc38900462c6c0848c3880e316a413e80d90f3214bc2c6807101e258d4b7987190fa62cd49929517154101c606c87990a5e163407883892c6a5bcc38c871f0fa61f5c9fa932510f22254a8b84f72ad212f40d684f1017e01c419c802d009659d49b441ad969a1d945b340d98f32008c5244063ae963512011c1ad02aa001401180d91546243403140d98b5233ba011c1550b5233bc06c815505f20a9c3f1800501e224444869555046a154c14887190e52540c55b83df0046002c20c4291800a29fc549940d2a0e073453480bb14a20ab405782910ccd0be611a81550b5246dc06687e2846b055411a40cd81e2370a03dc5d10bae1aec6764077950e0c24a8340238aaa193434e807b00ee008c066846d29d90b1e1c4864d029e1634297963501e22a6438c87d727ea52b443c88950a4a13dcab48401095211620d6c5a902aa06b2153c5a902aa07e20d6c349072a5d54000412980420fec0944155835a0b1c15380d926e202240aa864885db0aacc424155a6e2061c0aa971305ad06b616385a901b2061c9b8814f054e044c044806f071600040aa81ad05f20adc57c95ef064e0bb217ccd6706b2345a0d6c0d9054e0b1c2d4818701120e2c0008155022616343ca81ad153d05569b88187022601bc2aa82bd05e6213c04b89d705260f9c0aa42ed8fc615249b3982c835b265c8a980e928f61f8a0c1ca9f0f2a2a820aac187057a4ffc01b81132c6e04640c1858501fe05544ca81ac858f16a4163827c85d70e2400042c98d8a4b4a163c0d926e2061c08985a9057a156c1c480010112025c179806f13ae3334157877904221d5a13ac18707964dc408c84410a92550cbf789f881b309d42d480d919dd09d613a80d9058e0b2417585a9000a065c5498911121a0f545d242eb800a02843e78a928593001406c8a00858f09d42d480d9032e5054163853b0e7e001405080db2a0e52b45288067067241ca163c005140109d62d481f901b316a4163827501d614ec0448391059204043e787cb27ea0362164c5a901120e44000804f04ea03ac1538aa10f2a2a7c24a80fb017658a47d442a7854e0f2c2d480890722000402796090b5202241c88001009e0f2c4fc42a78b520a9c163c39305050a9e2d482a704f906661c4818f831e1e640cc42a99c6e0a3cbad42a78b52180402780010712156a151d56d055605f214fc0fb1e4d0a4ea83864f05565e4430193cd05e6001c0e9971484eb09d4145c3930b520a0e00082798722022213ac27514221e5424a8a0e84eb27fc3f1814f071209d4af78a0e84eb16a41c480010fc6013c3008a1122a627f2132c391000108a65af879516c1085e5578215151904ce2a48132812312ac04841b984aa06e210ac76330d9084e19b8b4680d3601403441ef83de0a9a104c2df18b9080650b93c883c315d424b41db8e761c920e5c7670bc507166b18cde828b1dbc0a241c38a42340a0e0c2e717a906e654285f6835b16641cd40638516018a0d4d585122d06663cf8d84831f360c3ca8d8082cb200c3ec41398b1a04e455a85ab096e2aca084c763029e1634c36882f0fb60594672810882f3258c00289c282d3354c0028bd682c3275c2428302829b43f496684e725bd04e62978d8a821304243f1412d87d20f9c2384109829e20ca083c14915324fbc0bb4105800e00e4790821a8123100c298841b0719015e2c980af012100be02b8573005d034e3ab875908aa5482062d3e10fc501c60a4854e80af01c40028ac100ae00bca09818f30be00bc0388057018a034c1c080950fc601b40a48cf281a7504c0c78005070231446c3985f0292))))) (q (q (q (ReplayFast.packedGroup 6 0x45c2a4859909ba03049f5861d038e185c2bb830b26aa03d43ad877f005e30741c9804f031e292a07ac02f0e561de43818cb08183036c01781170e86173c18f831d06ba5dc4a3e83e92d4e036c3a18117063e173c18e835d2ee2030206dc7430b9e173402381170a9213742df80db063e0c7407a94b12abe14ac2f3842702ee0dac59041778ba617442a4859909ba5634129881b1e3213d43b880f328a903d63a1811709ba152406d831d063e0224b5e96cf1cea0dac9ef40db8e864fac0e3868f2dbe292a060c4dd0a9252c40238599297102fe05f92cf25ae1b2496c40bf817e1b6c36792dc817f0b249684083a6ae1b5c371935c80bf1b44374935a808f045c2cc80f4807f0a0c426403b9cae381412d8e5e802316a4044803b002200fc1c08393009e0e7c10b8063004616fc2a4947d017e550c07480f32a7a1f4c9928047017601541f3820507c101560b089cd115e275a023c5490b7e1664027839f0726022417f839707ce06c40bb8e372f5603047959078807f00442d4803f00c60c3201fc0110b525fac1418216802300ec08b80890b5221a4023804f0002004434a80bb010600fc1e3876b0b4221dcbd882a301b61bf4378897710d61d0c18d831f0c42072402a84a500be262c097884706e607ac1528b911c5a1e3c3588dfe854b013c3988c85117d07ae04485a9013a018c3f18731190a10641ab87b72156429c273906c813b15245c88e2304ae39e202fd7b10ed60dec2b88f5f01ea5f4201fc083002202ec2d48047009e000401d8869022e02244578bb305560fac37e86f1309a00fc4bb805f09ba1c9c2a4886b0e86108c18f80d50c423a7c716809d1c460914752409d9c660272041c03b0b7e020c440805f8b52017a041c047009e453a02fc05f0f2a0e6a02fc5a907650046023804f007602243c080110176453ca3f956d05560f1c53e87f72c021c0cb5a82032eca50d2008c0bb008e013c01d80892aba0aac1f5801101b600fa008c0470112013caae83eb055600ec441898b1bfa1e0432e85a9000221a408b82d70ed6017c5c880632b861cc41ab82311f2252d4b0381eb0022002464293bd0282020c47382a485af011c044804f2aba0fac15588830b52000401d8869022e312411697232c02531c2cc80110b9a018c0e78357063e14949c082a58f6e06660cc8f9904ba41fa0ccc25904ae3e92023c03b011216a4b8b804700020fd41558199115e5b1cb65828b8516096412b8fd485173f0c12e914883330fd415580bb02be3f1c11f869b1f85011e01d9717022e0224023818f03620a9418880bd1999063e3bc88af0176057c7e18fcb05ce3f62023c0890d3629d4176403b851602242d481990702013c023803b031e5fac03187e301f62e5c077872d218a5b1c53a8fa904b642c201dc0470332013c145808900760b5c1e5811d03020464188cccd08e25b74155853285af06c4152802508e245248d482ab08510a960d896c706060aac5a241b187ce0c44096403b809e29d40d8803b07ce621201dca75004a46a432582a331164f0c60b803b03fa46ca0d8c3cb283e15ac2c282a32e55011e0cc804f0516022445780472bce0bb4023940903321df43bc95e10fc6018caf381b127965ddc9d6828b115e022402783810b52063c5cb844501de0f9c39b90b5047642da023c0bb051622bc0cc87790cfe013c04482a505ae2004457988507ce0aac37d988702be3f3c7e580470672305a16bc7570df66212152c28b0332013c1c085a9031e5fac03187e301f62e5c07788ad00e301c485d418f8b52085c14d80230b1a03ac0c788cf017d066615285a90002066414580bb05ae453c53a82ab19ad0b5e2d4800101760a94145888f045a531c00c8ca30baa4d8c10442a5851622bc15280bb176616a4000819901760a2c45782a501120aac37d86fd0de2593c1f28283011202ec60d841507d60b5a1f2c19905160224bf5941b00c61f8c202838701de0f920ccc28b011216a40cc97eb00c610cc1c3879917cd0a962d480010516453c69e800b08920aac10681ff03320a9441e93632ec911262d4893b03220fd221fc2391f5a139c804443984a2091487284e724a910562d48001142a105420b8257311e0d148e344179fba400c0f9900c882b091411f8fe31fe23f9c1a2878f18210a2e21c8415051616a4bf58417061910e62d4947688670e1c5f1443187e6081417f43e1822e0f8417f44298356305a20bc3c7072655b4b8b81911bde105206dc117078e0e4cab6873f2fea155442780db063e2ca40e744158ed60e4c1e385a702ae5214274837b1f2216f44c585c5108103d62a480f483b32da4b1581d88813572c18e40f581ea5e82202cb0716110bfe08b84fb062d0b1e17f82c717990f965ef8dc317b90c261848bdb075e2e4a1eecb530aca312a1edc81d15921f9c5774209ace2082417082cb21990f16b76806313d50f0e2e485d10bbe175c45b438d871a2e4a186c30d07350ece516806315e1063e71b833d12320ecc0c743079462285444b89f684570c1c3a3822a87774aac3a692be8713165ca478cc309990d5e5c983571719066610b819907120ca21dcc96f00c627ba01fc73f0aaa045c59a8e47063e1c8cbb8803e873315f42bb955f108508d611a8398861715249db830b2ea23c621dacb0300462d220aacd6502aa2f6a1d6cb7b02aa) (ReplayFast.packedGroup 6 0x120a029c023029e0adcbe688c50fa60e9463b4021809e0e4cad0802f0042014c1f380d505f60b0c0798dc91ade008c15b88c518c103ce1f3804f0ef20e0407a806300461e646328d7102e603ca07cd7772f8903d60178d6d1b9a0adc67a88290f260ec45b586d30d9a372c97e92ff197a1f0ca9040d580a60f9c3bc8cdb005e035407a8d5b1b9a1e4c6e59453010a1d5ca5182710a1e1444289820727a5014e010804f0ef20e4c017838100a6035407a8d5b1b9a1e4c6e58b350c025fac48c8b6b18be0ad42b240f580221e646ae40d59b92004454e405380421de41c995a1005e0e0417d82c300a637246b7806300461f3c63080d516d9014e0178053056e03d2029c02f00a603d66b687991ae1014e01780f5011222bc0298d2e81eb1de41c080630f9e1e64079c02318ca2dc406ac111075e253ca30402197f600bc0108bf880a70a5402940b987c6257405c84b515a902e64ae8ad0816f00bca16407fa522402200ac1a92b364792006c015001a1e7405c40538442493200dc6fd111d005600a890c801b005448680d500a601fc002879712d21534a458005005e06940d0800d00361e6c4b286fd016e223a06ac015139202e6002896c816b169c2c3407f80a600bc05d801e80f708246354053802a045200fc1a503422eca00ac01500f6013c1c98089005e26dc029800f005e02242ee85d9034a007c006801b0b96069c1f38981135e0adcacc89a4802b01ec0278393011206840d38011002a26ac4a9802312e2014c1f389b3076e0a32029c1a10036597c0b0401580f6013c04481a50342069c00a83f300a60adcb2f8d6880a70e5c0278393070202240d281a10036255c011806312e616640888999025a0584074821e802b0e4c04483e700fe00544c289bb05561e644dc401581120f9c0d2801f001a006c0d38015056e566405a83b100a502d61f3804f0342069c146407f8342068c0d381ab064647e444c91bc80f701ec0d081a700fe0fac41c80b50bba172ca0994d90e6101fe03f8089034a0684bb7825280ff01fc05ac001011206940d0800d003602d416582d3238e091405c8fe2816b02240d281a1001a006c0d3965c80ff02240d281a10b2e597c447958d07d65bf203dc1a5034e0dd448381a5034e02240d0965f2ca601ec0448387034a069c1ba81a106a2322203dc089070e06940d081a724c658c48e4407384ae473a010c79917fd00762d48187042e16a4008801d001e4dc49ff9399022602240aa8be7181e25b415b8d211be20a54110806f249a0f9cc09401d8f3206fc0088c0d001e4dc408989651a4201bc5f180891be20af49ff8a9d056e4e64c0983e705e6025c6b4400f80fe24b419f800f067e008400e8314801f04f400740178b2e5e52007c00f00fe005c1dc807312d61e544b14073801e005c3f1808900c64d6403f89ed020e0222007c00f004301cc4d4801d0042062c488402180e613144bb401d80fe11ca00bc07f0885003e00789db002e1e4c4ef401780fe2772007c5c90ba201fc2ef85db0bae24a4b76800f01aa001418c400f80e6165cbca802f001e175c010801d0b92005c044962f0d2e02e4341808101f21e1432e8c5501e660540db812901ea062ca0f890100f65d7c49f84a9126e09844a0407f80fe02d206ac7f912b102d64798005122101fe1fd966b00fe06b4c2380d480ff175c00e8231001e02d404485c900fe04a415581b701e6036e1f68ccc80ff01fc37e86f119d901fe06d800f0ba217249e6807f0c9e0a4caac951080ff036c00785d1002e01fc0e781330df204aa099c0170ba2073c00780db00fe33b4a1c812b913e23e2094c089001e17249e6816681eb0aac0d640db81b6504c07a83fb2cd6036c0078017025254dc09d92e103f6035606a85d70bb6177c2e885c9078903d606d941307f659ac2aa80730b4a5be42eb85db0bbe17442e4817901ea04ac0028975135a272caa696ed264a271444983df027104ae06d9413025503d606d941301e9036e06d8189030e03d60bc80231741036e06d818d00e61694b7c800f0bb600842e4804f058a4f3409482090001036e06d819481e7175c00e8231111d036e03983ff0bae0ff400e85d1002e033c4bb84a7098a1aea06ac5db07850306085957e814f0fecb03855880bf0a3c02f8082813b164434180479b2a00145fc403f808e00fc06085bf055a071c03e86410431011e05384dd0a92045c01f94b10af215dc2d185a708421d0c2e685c3008e4f3400883c7072611bc1bd831f2af659ec30e80db1c5a02746928ded05122a2204ec5790aee15d404e8ef0814f00fc07a801109ba152408b94b10af215d42d185a70846173402394c701aa02ec05380f328fa013c17540f38e86174c2e885cf022e03ccbb896a281eb00fc26e8549022e52c421185a707a603546198e391cb61f7201fc0f5007e0ab406040f5807e03043a185cf008e045c2a4813307d603d4aa184092a8d04ce008962f04ea166401f830b0a92137408b84230e86011c18f966927d6188430b974901aa013c2ba85770af2036c6fb80011a4a02ec04e40f587d62ae4aa3403f81821d0c2e78117038e11bc18e803f07d62ae4a3e403f8b7e071c06082b10c76086407a803f0a92166409993f281eb1d0c08b81c7063a59fc237403f81820ac42e885d32a6600fa06dca4b19f237b2060c0db0e86)) (q (ReplayFast.packedGroup 6 0x442c168911681ab35d4952824d206102f61c980bb0042533c05e40d3ab765ca2066d6c11c3502f600180bd011100860018089004202ec05ec0db02cd00860108773276603340698089000602f4b9196012d8e03541f68021005e08b4a6380a30ef6161c28c9829099e02e472e40d58a46148418d80030112231c28f40d3a766000c01780892e465804b639747099e02e47f5921d243e1b1cc4140cd8042000c04483e70ef61dcc05e80cd01a65b1c04480759aea01d43fd40d381120f9c05e93b31cfe242402b8e0e819b4ecc7338e691c1d02f605e8e7f019a034c12d8645202d034e95282cd256503361268a78817b2bfc69c4075859e23b202bce6713f63822029c24f2029008600180210b3231c43bf402181a23214116401da3de488416891fc80070e4c3ba877d0ef2000c338966306ee4ecc242869716562ea406b8a6e80070074010804f0ef20e4c33f802f0006014c59a805700ea02f4068821701aa0ca205ec07507ce013c001805300ae1de40448b352b420e4c010802f26c65dc405e946102761f8c10b843101e202bc65881ab1f5501d6027800300a6015c3bc8089166a56841c9801d005e03349b19771017a205c00a83291c6e0ba417382212191014e1c995a10586000c00e8021009e02243bc877d0eea00bc02b80d1019a0f9c069807500a6039a03ac00f0ef2000c1c995a10586013c02b80cd07ce0344074801d004219fc006802f1a42085c03a832881cf00bc64680e7015e28a2073d02d206e0b347f340d38a22169c0698c8d015e02ec71240cd811202ec0794057aeee6164a0440539676026a001c05300ae000c00e80210ef20e4c66d802f01ce246406640e78eae0214c299452819b00bc1c080f880a7015caf38003003a008404487790726568401782c3191a0344066805301f651041f380af092a0de465840578006007401087790efa0e4cad0800d005e0e0402b8b3926c60b0c073891901ea03e610b833d1e5e0a6a07ac00f19fe514c28893d680af00740448779072600bc07a8be1178a0884177977700ae085a07ac02f0726000c00e8089123200843bc877d0cfe0e04057859301ea0f7402b80d1019a03560748075811202bc0a7807502ca5f32029c02f01122e345f08b0d17ae0adc1d7832525ca49841f3961d2539000e00e804f01121de41c995a119b600bc029800317c22c3410b86010eae0b0c5eb865300ae0adc1928cc91b8e4a72001d5a107260074010804f005e022405780d50796047430081190652110471b93630756088418d80bb2022000c80340d58042022405787790efa0e4cad082c301aa03d6ae7977701f21f8c078855c81ab0e4cad082c300420224057801d0ef219fc017805705360ca4075814f2f9a1f644018075019b0224068944101e501d601783810552022202bcc2701a1014ead0839300ae0b0c0294057809e00bc300827c80a7008404495a107260074af38053015e19fc017838100ae35ec5a98c8f01d606ac14e82631a52201202bc021011256841c9801d2bce014c05785a70efa1dd433f802f029e01d415b8057075a32cc07581ab219a39ac04d8fe080eb02bc0178381153a0ed464580eb03560a74be6816504c5015e01783810fbe20a467a882d16ee2c8c40186d50356098a029c04f011200bc6038be11816085c5ce860103560a741618bd7056e0ec48eb83e723d50076007804f0ef20e4cad0800d00220b0c02980570fc600742ff96632b9e5ddcaf394090d2e3cac004800b05de01d4066802f0112085c5cb875701de2b4c6ee855d07e608ec17a90dd04f643fa066c66f0ef21df43ba802f02ba2cac06993d70a360332069c521019b1d6410b401d80ae014c1c995a100220b0c3bc877d005e31fc00e80d1190a608410b8085197a1a5c28d852127ad015e05d877d0ef21dd404480cd12fa1034338946101d2015c0b680f909ba014c1c995a100220b0c01080d317c62a7415b83af1ad20f9c93291eb04820352069c01109761e6404480f301a62f9a079cd611ad1034e027802f07ce2f6c1848217056e034c97e40cd80a60e4cad080110586013c01780cd0f3e12544978b1118f22f92066c01117c62a7463c8b0e80af014c0178057171e007424a821680af015c029802f2cd6085a02bc0530bfa1a5c02b801d005e0e3202bc66f0ef21df43ba8799172600bc2d382171722151c0a940538022008404487790efa0e4c33f8381015e018c0118053153a12ec02b8c3f029e19e458a94611e3203a420083432f99015e057858b02925ce43ec93f510ce225424085ab080214b47bd40538efa1de403180f90046008404480af0726568400882c3009e19fc1c080530976015c06681492e72120c3eb87d9075e1f34433917f09020cac2008f18819b1de403180cd01d203aca308cdf050d03361c987790042568400882c30efa018c07c80530976008c04480af0cfe03340a787cf0f325f3458f87d91e32219cbcb40cd87261de401095a100220b0c3be806301f2014c01180cc81ab40b476b809b220d015e25d802301120e041cb83e71a0a034414a80e9128e30c40a782b72f9a015c3e9856326ed014e011804f0702014c1cb80d101d203544a38c4c81ab008c044814f056e5f343e99325104e545c1a982211871014e01180630112035415b87cf00a623140749461163503560118d83147a) (q (ReplayFast.packedGroup 6 0xbec0b683d7005e06541d3426f805e0ea2133c5e50c1607a43174145800a2f8205fc1451a25020e38a92df0492409a02fc0bf00be1b7404142619dbe08e475c4047805e0e04023852f04c2098c4cd8be884c700143ce8bfe84c331943ce8c5083b70984515402183b6151c66f966b2fea097c0d78021014d098604483910c2205fc2d48001004a1842117c2810f3a0792022c595005e337c395966b016e1e040228769081a553a105c02f2c0e1cbcb8e41e58c2205fe5778a2b2c5e28340a5c08907222b5c4928089310600bc2cb814b19b607942a1817f2f5606e43c141e58112620c01780bb2c5e60ea0a5c597011200bc3c08c550e322ab40a7817f0fc603b40a589b482ff150c395986515ea05fc52241c1a79a0b1401c9434815302a406f80888153022402a810901525634aae8671041604240e088b900aa022408480a915f656320e0d6bf0112042402a80a92b1a5574338801f04c20794131864d03821c9c044822f04ae0944084814d23b1098e044810900aa02a4aae85f326fe56320f2c089045e095c084825123760224117825704a2015408480a92aba563433891d904620794c1a8f4284c302241178257021209448dd8055015255742f9958d0ce258bc12980871e8607948ec425399ce1a5a117c05501520224084958d2aba000413696bb0b2e0142110c221202a08e4800422184a209149264125824a06060c0825104723c3a092c12504a2091411041259a5a08e480181251f590886927812521c90826810824524b1060678882451ea905361d996ad00c6296c1978a9a825b0c1c3f1410980aa453a073cbd301ce503c137823b21d6139c93f40e7887210fc4ec409b8eea1de43be84852ff200247828d7680e302241c9804f07e601c4073812d013501c6230981d00e1026e0278e551cae0224084913b05a245343bc87730ef6026c181412d849e0b9417382cd115a4e648c587792319039e8b9913908b60b341ec40558726013c03f80550112579c40496cb1a1901560278089072602ec02a407f80fe013c1c9802f07ce039c096814d00222464146414d825a039c1f3807f009e0e4c044802f051a32340a68181035644ec89e82fd05a24534395806306122f320c0c393009e0f9c073812d182a0a320a6c28d011230540d5913b227a0bf419d8a9e825b039c0278393029a1c44096939900e104b60a687110baa173c07380bb07ce013c1c9802f002204b417f8a6b045e33448ae988715e104b60a6871101ce0f9c027839300e203ec2cc812c829b039c05d804f072602249b19771003201c43bc822d1999039e05d8393036a06ccbe180e6825b4e6407d8cb501c6576c28b8532823322bc46e877e80ff02ec027839300fe0f9c0c0807f009e0e4c1f3811901ce05343bc812d026704cc8e291d505a2471a096c07f009e0e4c1f381190112039c0a68779025a082410f91f51fc21d244588221055e1de404486fb0a121d5c698421f8482054a104d0290482479a096c07f009e0e4c1f3811901ce05343bc820909220d44012812d284e054a104c07f009e0e4c1f3811901ce05343bc82cd05a245320a6c07f009e0e4c1f3811901123334073c04f01120e4c01793b70cbe29d4af393c32f6e1a6c133875705de035c3f182490aba03c40778c1b161901fe1c9808904124edcaf381b503665edc32f96cb04ce171c00587e326c601fc0a680e701b6350c16e823b0e2908261c9804f0412022445783028413013c5c54119823227e4160405385b2035412d8052823f1cfc08f831e801f003c1cc41df801e077a102c00f07a907ee0078d9283d7003c5a841c5801e07120eec00f2889070e00781c28393003c43541c1801e18e20dfc00f2725047e007811e8373003c42141b1801e4fe20d6c00f272906a600785e0834717fc68e418f83ce3f6a0c4c1f303ba3fe20bcc17903e62d6a0bcd1bf03ce47da0bbc089048a095c8e78e7b00a103de07b80fb008a3dea0b3c25904ba3f8a0b2cd9d1b1a366c2598da680e301c40b282e5173505968cd82f1227904260b285010211059685c90bb059a42c2038c071218d05860aa8e6f1dde0b6c769415582aa39347434155859a0b9c76e413d827a38320a9c15320860b6c8144153859a57c209ec23b1cd104ee9f68cbd01f504e6288885e826704cc93d82cd24d904ce17382db24c104b637d808901763f8c12291f70ef224748c9412b9c2239941268e968253059c40b8779002a07041748cba824f474c12b9010822b0a2c09341139046041c11e82491a0d01fe089871500fe139c4f94113847a09244ec40bd817a041c16781b921c9041e5809000817b1c2c11e8249059e4052012c04f017a041c1c9808914ea0092083c393009e02f4083947f0cbe4f3c00187f702260f9c0ff831714ea0dfa089c08914ea03e2083c04f017a000c0838113005e0fccb018ad302765d7c3ab829a82270e4c08380bd275a000c017808901ae1fc444e826700221f8c08983291c6e085c11080f121dd044e1c980bd020e000c06b87f1005e013c008889d07ce0224179839f2ebe2cfc5a98b772dca2daa07ac0f51045041e00780bd2f6e1ee42e3800d26ca33fc017827c81f3208c07382cf01b5035e06b80f925da0b7499740f981ae0ba4167930c81eb039c16892df20d208ec94c40e7a54a40c411d926a81b71c2c87740d7a266) (ReplayFast.packedGroup 6 0x230a023c0cd1a96002c9e7865f005e51fc30181a10cfe011c05e80c30e223c5c49c987f0406071c0d4814503261dec7c584dd04be103c0b04193828a180c33f80cd28fe4f3c02380bd0e220684061865f1e2e071c0d482031a96002cc3f8313127200e49d6802f0ef653e43ae850f02c31444595893508d61c0c264805f0c21051602380c30c0619fc066947f279e02f47b7817c808f05846a5800911fe19fc32f947f03ea011c101958904e2076a023c14502fa05846a580090cbe19fc0fa80470072086c3a98193045a0d9c0ed82951d1e3a340ef41619a960024c0180cd02ba19fc0998d4b001223fc023802f28fe05f403485bf039607845f88ddd1aaa368c0b48db101e2314c1de90e282bb352c00488ff028a5d84118825f2b8505166a58009300504ce6a5800911fe197ca3f81330406072a023c1bb0186011c099cd4b001223fc0669803066e0c9c0178381062e05f41098133179e16fc6208d111aa1030e33f80cd279e51fc30180bd0fee3c5c1ae93bd013a097c7c5409da8fe1c443018d4b00161fdc1ae8f17277a070432f803904364f3c3a8864f0ca60a0c28e8527023a0e4c12f81450185011e0dd867f019a352c004865f005e180c38c88ff02c21dec0ae8231045a262cc0185d506ce0e4c595831704be1cc40fa8611013a0a543418ce90fc61e94099804682bb352c00488ff019a06ec33f802f0702064c0ae823307260d7c18b80690b7e07845f88da91aaa368c0b480f10602251c62941e1800a0c845ec416997e2008c6d4415d8ef6352c004816100164f3c33d95c30b7e097c595836702d2057417a817c8327352c004867f0cbe07d401281db0d06348c0028bc0819b4f3c3bc8d4b0012208c0b080cd043a064c0f0421d9c32310c77541f58c9e562438141e18ef6262c2c341df805e180c0d088c30ee61dec1ac85870cf6077a0e5d58904e21c0c0ed41c58e12078438141938ef2352c004819306ce08b20c9d3cf104505a609c802f072a064c1b38d0c82ab03c46cf413982ae0e5209ad47f2d6a34b2099cd5300462f3a04dcabb0046287a032c005066e0cd4588403d906a0e5400182d1007a20d401780d101f6019404d9415092a01a204dc169106901960c9914c800702ec04d813300ca000c044803d106a00bc068815501e635d409a835f227616f41a08afc826b0ddc09a4133807a000c09980d0826b4ecca6f4133826a44ea032c03d106a04cc001803d106a034489d802f03e9000e01e8065000604cc41a400380ca00f4001801d011220d401780bb01ee189c50f8a2914460cdc25d8479311e28acab991f0817f0d9c05f409b807a44ec027883480cb019401e8003003a3d1468281f7011247d4068800d017603dc0798d750ce2026c8f6842f038a628a04dc47715ce087452a4065807a000c00e80bb1a0a022401e883501e635d404d83930dd61842001c03d106a022405d80f7000601948f88139004a620c31386831445000e0e58f45106a34146ba81f70ce2089c00186972ee622f2113c6f9043a1d5c9848a5e843f021434b406580ca20d20e5c8352bfe35a4032c6fd004a01920b0c369302904e637f87572612623a099c3ed227500f604482cd05ce04cc01e81391a0a08dc227926c827320d416682e702720fb48c64139906a034409983950ed604e409dc77f0b3234da09cc0d10cfa20d2099c2cd05ce055441a80f7043e096c936930d0ce21dd43be8d1281ef054c137406581a220e40b082270be61df4044802f001a0e5446181db027204ec0e594a30a0614540ee867127ae19f409980e102ae087c07b82630da60074b598064844f1d5c41c802f1185030e9e380c3160a431485b8fa9218242cc85a86e1044d030e017800501862e343d28b8e828b00bc0c981170a5616940ed814509923b143708f0084e309c413a92b3254a0b3c87e427584ea09ec16790ff0d8a43ea13dd2b10d8a4ad213ad2a70d8a4a8a138c2710d961b748969307059e4caa138d75d04e20b3c89586d1226109c698286d1261509be7f082d11fe5098e8f982d1245507d609a819682db1f8c5598403156905a6017819682cb4ba48fe82db264d05160178165018605145778c5b096231a20a2c02f02d205142598c5882d312f425a8c56828b00bc63380c31b35036693b9329049240f2061c27b028a03640a8839d069205b400283d7005e0f4c3ce97e7075260e4589853b066a030c27e4145828a03641a4827102da00141eb802f02d21cfc60583d303ea045c723831f04c61e6c57742638e7e2cd4a64952f2e9e3aba0fac0d9069205b41eb83d3005e0e740028b0d03260cd48c84145828a00140178b74828b00140178c0881b309bc13a814504f6036439f811705060e142aa8b35299200141eb802f03ea1844044877911fa37745ce8333017609ca06cc14504f609d4002879d0f460a1c59a87192fce0a04aaa8c0517ee03641314287800a3042141d7cf063909ee138802f07ae2ba40b4427584f600140178be0828b00bc13a814504ea09ee002879d17cd09d613a827b0503003401797e7040a0ea213dc275001a00bc0fa83a9040a2bba13ac27502da00141eb802f03262c3460080fb066a03bc85d427584e200143ce8bdb000a1e7460285890a5e1e9458981db066a10b440780ef0e321f2c31a84f7000a00bc1d487a10e7e52b2138c3210746)))) (q (q (ReplayFast.packedGroup 6 0x8fc0d6418f831e09140c481fd1e19063e0d681fd1e8106260e590348303485c82b8257266905e661788cd06622d5a05cc4a901724df41ed4167a37a095c7fc415182f2054412b8245035a079c8dc4151839606240c740738212076200fc0bb003e02240178073028f059c356407380361d1466d962f030219542a5801730ca054201ac03500e609140a3418182f6007c044802f030206b68e3900304ae49ba0c0c02f0112007c0bd801b0b5205fc0c086cd054205f20c0c035048a40f20bed319048a41020bdc01b0b2e5de40b7d443115d0486833934f04ae489a07ec5a309ba16540dd401f80361d1400f8cdb2c5e03f40c581210caa50e4260815183b61e4c5178793054e29245728adb02de2a3a090c01f0176006c01781352ef2048209ac089026a1d3401a4135811204d40ef4147847e3fb209ac08904ae0914b874121803e02ec2cb802f0b46070407687830afa01440e441158cde045207ec01f0176006c2cb8cdb0e8a00bc66193f307120a8432a851301fa129cc1481159bea17ec34b40fd8b2e022401785a30b7a1d3401a81771fda08fc0f0401f803e0206017891e803f00bc040401b803e00bc1fa80890176006c07e98870df6045207ec01b003e00bc1fa80fd0df6621a07ec01f005e0fd400d80890176543c1558745310e5cb42fc8c6327c503b607690650e9240f2076c7470781006e00f802f07ea0aac084801f0035039e0fa81f0818f4edc208979f082617147c980818176223a00dc02f291e02ec040801b176502069f989a90b2e00bc0e3899302fa04bc3b880a3165500ae8019017047240d200fc0df02c200bc1f78081003e01a44c9812f115e028c1b885971656522a00fc081018a4f8406f8161011202ec0c5818d005e2ecc9e2809f0dda5ad400f802b2a56031c95e92ab2576039c7b240c7847649bc93f92811eb607dc573402b9766022404f96b5206a4064823904f200a412478a874903ee10d413583070ca22a0200fc089017600bc06f8bb3013e5ad40b086ed01024f849e285ff018a0fbc0c5818d030203b400f8239200640243a481f717a20c1ca3f8651024a031a00fc02f17665ad40c093c5003e1d147ff8d1f202e409480f84350e922f4c7c5813504420d3c0158f9b14b205ecb9e841f036e2d3c31d81ac81db0944122952b24aa495c92780e7868a2b9a04fc09f037e094412282090e9a493a04fc3bb071e08ecb1c92828103037c0b0802f07de022405d818b031a16b426384c50df21bbc52c809f17664f241c187e30102039c38c947f01da07b41c7962d038a14240a88c3481db02ec0df80ed2a5626c409240e7838208ac12881be810300bc06f8089017606341f781610b5a131c26286f9013e2ecc1e380810afa15fc014837d04c23c5c3a54081805e037c1f783c7031a022405d81610b5a131c26286f9013e2ecc9e483830fc6296437785af0316048401c89b1010203f407387191e2e34ac0a380ed03da0e3c0e2d52b0a12232c5e040ed817606fc12882452a5648b4872908324ba03b430641bf837e405c11c9002837f07843a6812d84724082090c5a3011202ec0178bb307de0f1c9e483830fc606fc003800b0086048407395d70e32086c35f812c837f00bca048bb2813f02ec01785a3132604bc457809f06de1374b2581bf038a38643a68e26838b0944a958b2f1d7106fe05d8e1f166254aa0b0c02f0176335c0b087030e1219dc2d68c55298d058605d802f128a17e466b80691326007c2d181c50b5a05842fc8231298e318c051863b037d07163828c3b0cee1b0206fc1c501bd080e155810883eb31f43a6816782ce40fc12b920083e331f4b1d874d0d4907863a6900c81bf0aac04480bb031a00bc2d1859719ce04240e3888f01be07240e581df8e9a3fb411f900c8397400c11f8fe2839302240bb8257048a1d348e340df810e02ec0f8803501be58ea0e3c597005e168c6248c550ada01420e2c2ab017600bc37d859702121e1462a88dd111d070656393150e8e4c6a0ddc98b11ba383a039c073201906660cc8bbc8353155442741a7836606d4005829083271dac6d6947082fb315465b894482c317340b040cd8f0603343c041618baa030a0acc76b02b202da0aec79b0266076a08fd84d023d029e053966a818314d40604145834e1c440d44133800a00bc07c854d11de165c06d87230e52213c06140f98f2e001451640db8a9a00bc05b8781281a03363b381c8818f1f8c50284031405030e0e480bd83721e1204ecae3148e031c546409399ae5ddcac6406780ce2802034c4c5131631b4289948a808f011c9e7947f0ef202f4034898b01f101a605e85830aea15ec061839300d21c8c395877b0ef2011c6a58039001600249e7865f005e51fc30181a11e2e282404e955901b6080c0e3809303522c1449a846b038a08bc264805e817b030c03487230ef61dcc3bc8047019a352c00593cf0cbe51fc05e8f171272282404e873f1656080c3ae40bd81f202f41b385871db60b3c72940c38ef201a40238d4b00124f3c32f947f0fee0e5407c81f5004902f676c82cf1ca101a602380cd1a9600249e7802f070251fc38c8779017a03e40ae813300d2600c0be406983c201a46d4816917e2314c2df814930ae368a05ec77b0ee61de46a580090cbe00bc3fb8f1712720d747c5839304be4ef45958203038a) (ReplayFast.packedGroup 6 0xac1f680312ede0224c418039042e1e64053839a806300ac04480af00e6002c1f683910002062c0c68a3f2a56052401884510092623c24a8569197e1f8a024c01b0f26052a018c02b00e6014400583ed01120e44000818d2a5602bc0c58a3f07d658a40b981592c59002e039804f0056014405d80891766024c2ff93cd001600c402480852a5603bc3f180dd0e4e00e400882c5176a08ec93182cf24dd0216039818d00010126875823b21ed00c6128824500620b848724039860a28a2018c251048a493a015c0310092028c37886ed021200ac08294088057012405186f1011201cc042804f00a202ec018810900560754376809f019e1bbc36183d705f600443d588e5114a2094319834708564f249e697770072049413440a380e6013c06280b9002202941f783c701462ec205cc0890176014405280c5006200ac04480ed1e2e03da051c0c5014a02ec0288089010a00c405c802b0092068405187070c761a4c2cb80cd028a03de16582208147012400d85a9018a029405d80510112028c05c81d50d8600c41eb86f9098e033c9e4860901ee347c11c900881ef17a407b40a38146404207bc0f70c59031605280bb00a2022405c81d500921b0c01883d72032413c00085a90036031437c84c7019e4f2482385e91bf603de453888b0f55031600d870728ae031432782010ebe411a067d00d025a412a05cc1090061028e0519024814b01241018030809300c404280730176009434b8f2b021201249d680a501660834a7c9389279a5ddc00380090152134c1ed8fb920760b8400040a98316538c0678eba814b022401880851e56076c012869700a202ec1f780a501724062024c031034202140448cdb03723cac34b802500a201cc05d804907d64eb4054800103b602e601580b901db0b8c5e940b9814a384c56e802b0eee51fc5e193d706da1fda054c08907d600ac05b838328fe3e2c0ed8bc3014b1b5480886d5014708e4827404980620684042808919b606e40848f2b004a014403980bb03b601240c5818d016e4eb41f7838303fe08347c581ad06ea0c5c05182350d9a4152051c17d209e41641a68178809302240ed808500620424795802500a202ec02480a5014607fc0d680a920b23ff413b8e36815302a482a827f1c6d02a636681da814b029411c904b0da2413a052d0110da24032051c0bb0092076c0428f2b20421b34812404999b600c432b802507dd00c6042805100e602ec04480a307da0fac212812700621e3c05282ab03b61b3401a8207009202a471b827f050a3fd2054c01f15f1012605180a5011201cc1f6805101760214212812707d60aac0ed86cd006a081c10886d32c9e5dbc66d81b90d2e568401880a70ca61f8c4a184d3031a02dc07d8751009202a40ac866d02b6047a054c11b2fee0b1a052c0a3014a1b0c15740a5811202ec028807301460fb40428425024e0fac018878f03120f5c0ed86fb006a04d430487a711ca229401180a50b7619a420b862c804702242d48011000202a45d18023148102a60a88ecd031d00c60189007047e3f9a052c78f0f52238444488c104fe3f7416f9004814702ec0398051009e2eca042c5f30bfe014403980bb0112013c34a803503b61b34150812680bb03dc0a98fe280a302140af8073009e0fbc039804f015237d402e8671014602140af81870316169c05d85bd2296061407687570a3a029405c81190b32014205cc5bd19b64fa405c84cf184104661558109025e592c45f40a9810a057c2d387770b7a22bc6d28050814b30440118de8814701cc04286710176022402780a3311e0294b3186970be617ec0db40a580e6021404480a3311e02ec027815f030e062c2d3808907de262c45785bd18e20aac37d94f3021214740db8777052d028e027815f030e062c2d380a52ada02a42de9573131622bc3bb95dd290a064a042c0850ce2028c052854d034a036c42781b0814b19c410f40a3810a05ec042859702de19c4042867f0bf61a5c1298069145a02245238ad915c62b340a4839109a10216039804f0286022404280a50ce201cc15585bd0df61bc41f586fd1316128c0978c71032206940f580a30176000408a81b70eee046412b814d0e9a39f40bb414d9ce239bc2c3411982321ff47f1874d1fd90466044826515290456c47809d1f463e9c7cc8f9d1f421e3c0f98cb8814b06ec3a280bb01120464b5e80850ce20fbc08a874d03c604bcb2b80a501461dc43bb8b910b0e137c31d814c837702ec04496bd010a01cc0c88671034a000409780a5014604540f587710eee623c2c38e130496382208ac0890176000408c82e31af10216338808903b61a5c2fd85f32cc6336c05d85bd022a02140db988f27d2133c05c90610d9a41720dbc1c101da095c48e87490e9a489208cc119093a095c12891d88233405c81a824b1fc501ce039867102321a5c01296632b420fc42fd867103c604bc00c82c5115e510c2cc8c8525f5057e1e488ae823301cc0af87790efa0e4c08c415f80e65c4c1f888af06d60b52039c15f01120bb40db80bb00e602220dbc15f036e01fe155807e836f06dc05d8b8a836f02240af82ed2bcd049e09385b0835b4044366900c82bf00941fa81db011206b42ff8f2b0212009405d820d02be3f5c3668858835b009404480bb03b1049e0938245047e3fc20c7c18f03e6)) (q (ReplayFast.packedGroup 6 0x199413b8223206a40dc9d28031205100ae003803303d210dc01586d904cd00ce139803304924eb4939403384e64eb481c40278fea22343f7884b086e56dc3418266800f208c1399279207e023cb0193ad00824c8c21b802707ee17a4003932f0cbe07540ff923f009a159c026860b033a458444d82fb044a3c5c976803185720aec4434007a75a4c8c2f4871900625edc0da81b3222e035c2e180070066069c42482fb0f5e45840e7923e806310dc1fb819d03aa07fc91f860b005618c438e871b069621243d785c1044a226a015c43711521efc693402180f659c200dd6b50eb9005e002800f145d004e508800f801e004c002879d1451004e00d87e3002e00440078abb03f233bc04d8195143e025407880131526058c55a40138aaa5554a5e88fd0026201a00dc0170022003c48681f919de08140cf8aa31526026c50f8ce30129005e008800f121a07e467783d10022280400781f919de1f8c07780172a0e1d5c528864d0672021c033829e802f004400787190136004450087e3002e0e0451d899d143d005e008800f0112099450f400f8036004401085a903ca1e6c02287e30b2e003c5009465143e02540a4802b0e32005c5498031156609e4b834031a9921cfc08b94e3005e168c0449559088e02ec1c8865f056609b200bc02b0e32004401085970b5207943cd800f1402519404a8a1f003601143f194e309520444aa683bd0fca11a443884ff0a6201b400b8ab72aae2ad2015c0110b5200840f2879b001e280450f801b008a1f8c05b8b350ed62a4c8a980a0801f00442d4802103ca1e6c00d890d008a1f8c2a6802f0a6a00ac50f8031014233d4b1a8a930e321cfc08e80b70f021d54a72800e8063287c2cb802f0ed6055c05b87850e3226d443f878701822a4ca4283cd0b7a0dea015c1230036004440f40218266004455a890b121a1b0c00d8745005e16a401594e319ce036c5db87ab0952131455987190fc605b447088e3156e14c44f294d709aa1f1443a887b297e216c1e79531087a012c046878d0d52009c3d880c9021a518a00dc02f0b5200442cb802103ca03e4673801b1402243455f8ab528ca287c04a85b503a205242548ab70062082c39380c3007e2a4caa687e127ea16dc044403180222ad42338ab3083605242c9853d0e6a242c2cf802b0fc605b426a80910f12221442a883b02ea0434087885710c202bc05580ad0f6a10ec344847c804300443cd8793157d006e00885a902ba2afc3c981e50112287c00d83910d2a287c3138ce700da02ec091802f01d63ed407d8f8d2eee343c9f0904705323c5437e84372cad006e50f862701762ad42c98ce700da048c2cb802f0f0a1d843b580a10716053c70e816b0fc64f84bce854304be2adc030829918fa05d421b88d88023002c01080890062006c2d487990022076c13289f514360c9405d81470406331a00dc0310f0200340108089006a28a42cb8c550f0a28743b4838700361ca42a681fb03ba1d741ad83590c2e021c0848ca91429006e516801b057d00d60188021009200e45788a0f006a165c54f8c5519ea2aba01cc0310f020034044872904ca00e42a6859706b202f201cc1090042125407d87e300620224132839101e2611c2cb911121a231540d582cd13ee293c2a28a30806b00c40108089006a042401c404981121e4c0bf801b04c900e65078a5f0722485201ac0310cba0084044803503b609f43c98597141e2a3462a8785061e1d845548a470316507a01ac0892e260aac0b0826480630084044802f00aa0e4c0278035141628a455580310ec62a245548a430c020f2c151827c806b015401080890f2a1e6400881db055600d451695070c9e011c4598702806b00441c98063092a060c55787cf141d00c65058a2905f22aaa010c035006200340cf83d1004100d601885492e42022413e825f006a28a457882650e6a013c02a839305562aac1f9814f0ec60e5c01c947d01d22a24ba0882f0fb65f3456a403994522aac0a7808907222a6ca37832726da51cc521810300de547c04b8816806b00c4b90827d0a92022412f8795002228b41d0818304ca291c02a839302220aac557807119c100c6018962f07661e5401887e314522bc404494ab04ca21d41c9882715560854544403181121554018962f04ca013c02a839f06b20a4c012403185ee02242d487990022018c0ed81a9006228741c3800105260152018ca1b01120e4c00080bb14320a4c50a81cd229e0c8c0de8166805723a401589330062243c01a892b0f32249c1e8806311e100d64998795005700ac4878031800a23c2015c8f10062240c49080351256006c4908031120600d4495802b126500d613c962f11d615a4c2397eb0e3223d44ce87e28063248447889330b3e1ce4b1788eb006214b429f85410a6a522c489892b0fc6131c02240318216135c1fc850d0f0e0402015c793124d008e095813d048208dc70a400b80e60144015800b07da008c0c680312ede336c01a85ff016604242128697037208349d680b707064f34ae1800700124e24a7c80a8806b0224a95801f311e029c3f180fb01de00d4120824521a100d68758257219100c601580730046022400586fd01be538cc474023811200ac01c80bb00a2002c03983ed0002091412b83eb00621bc415586fb021200d409391cb0f1e008a018c0730016) (q (ReplayFast.packedGroup 6 0xc00580708007022400a8003000e004c05d80150006011cbed8009004e0e4c5c24013802a000c023800900321ee4bed801b004e2e1407183652bca004a00dc0150006011c1ca876b0275006600a8003000f02ec0034015804200b2001c089017600640018395009e00244eb4003803200240178381003a000c1c9876b01763a1440b8029004604a43bc877d01d203cc00a835d06c61d24173808b0b0e0ea400d884d03ae36c46d4816918a6381c70584650b261e2ca9e81490839007605d80090032008c40b8e85005e0e4c094877901f600f400a849506ba1d24032801d011636c40b4805b077e299200cc009005e006401080bb003e065c666401f800600840384019801600bc3bc806d2ae633ba009c0090abe017c07f40098112002401283950ef2004a004c01f0032009400f836906ce262c0158d4b0c06002411885d5000a1cc43bd8b2b02e100ae4c58025003e0da41b3877b000a2cac01580992af657d4ae1402b803e0094002877b13160da41b3802f00622e4402595c304623214015884d07520552018c02f0b4e065401d402b9c02394412d8e40804b0e4c00fc01f072a008603f8024803f0cb41ca802b008e007c3bc802100b2015c12d824f1c250086015877900424ec4023801f121200e2010c02b0ef200cc018802b008e007c01a8057004200e61b4806b005500d602980d280630cb401840338056011c00f80331c1a385412787791c5500ce015803304b609343bc8eca806700ac0238e6904aa1de4740402b865a00aa00fc32d003e00ae009839480430cb41ca401f803e0cb400295c32af5007e26e877b089e574c288804c80330e4c009c005002600649b28073046100660448019003700bc4c8401980260d84b928050802702241b080d1005e39fc0eb884d015e0172002c013001e00bc0018005066a1f8c07780fb000600bc3504005800a2c343ce8b128027000c24a400d8016003405d80dd0b2a00bc62a80fd111d003600c800d00264f34004800b005e165c01a400d802600640da93cb003e165c009800d005e002c3c0801b007e15341ac401f805e0aac0058cd6803302ec00c401b805e165c05e4019805e002c040888e802700bc0d1800b005e52d405d8019031a062c2e285c3011200bc4a2888f18fa0fac7c8802b0066051c073806905561b0400981150672006c52040198b86006430380bb29b20224017894518fa00aca8782ab018d0066a6c85c50b86022401780bb111e31f47c88199003e00ac03494c70462204400c8c85013a00bc00d8020805700bc44780890b5205fc9f486cd0db2048200dc54d0be9000e00180550059000e2aa800300362cd465e875729461cec0a08211041e03441618361058a006404480390251006e015801b00d900ae001802b07da5aa43de402b8112000c2aa80470ef2013c1c980630176019a00dc0032a72013c02280772a5e146c2908003005e54e40ca864f001a04e43bd81b10ef21dcc2c3938f08d6006a001c02b000600bca8387572946076c108937907da010201bc02503f100ae015872b01c22ca407f8043006e0184a97804880db00bc0fc4061808a1cfc3a881d3043100ae015864f0093076c012802f008100ae759877b0e5615543b98d370e521de4022800d036200bc3ae851b0a42070c2c3867b08d6006c26481ef01121ee4015401b805e327a001c01b00065484027802c8007006c39d873f035e1484022802f00fa01e402495070eae083c03784d300050126290851b001a00bc3a8872b0ef606c43bc80ff01c24e3c38184d30091006e54385550eb20d54b358c8526c215543ac87730ef2011400681b10ef62a1c1aa966b2a5e00bc03080790036134c78280ff1d0a00941ed80e101c619ec05a806c80c32a1c2aa875906aa59ac59480610262013c0448779008e0e547428385091d018659494bd0112011c2474007808e018403a800680bf010c742402781ea044c013805f05a20954041407586c22272039cca30b7e3212038c02f19dd00761148b5c80070f6c00182cd0039018e09f811701c9018606b805104aa018c6a04007808e208c003806080cf019c69c405180a21572037c02f09a60f6c0b2406d805e0654648406b8ef6012a033c075049a093c81f82cd01a9018e03182e9059e4aa2031d10105a243ca030c08305d21c2c872405f904603d4683823d1616041a028c05120660b3c821405185d20b748144007808e001c02f870b047a0144834405f808e001c38a8fad00a30ba4411400784760954003402b984a014412d802a800f4a6402f90ef2fb64a5400382d124d6038c2718043275a254407f81371ef5017e174927880a33fac82f82432015012602f81da80833b0c024879900822fca014c029019608dc11d8e08809b5b1c638804b86be0d8405f404980822fb2022c55506b10106002800e807f570c398869709dd00e6294851528d24d840a04035a72e1e12010d0d5004100ce0c0803304ba09647f340339666481a018c3610729003e0078ac0805b003c5608005145d00ae8e682491fd5009e13980d91046009cb018040804f001c019882304e600b421b802700560924203922f10a207fc3e097b7036a43a42e1840b210a012c05880eb00d500ae7fc81ff036a06cc2e18e30804f001c019802d07ee1794139819b0c1601343d6802722c20bec0159003048e) (ReplayFast.packedGroup 1 0x17001e0034005800118aa1664008839a8003000c000800504f22872002c00300020e1c0444003805e00dc001800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35535 : (runProg 6 (evenMask 217) (s35535,get4 s35535 0) p35535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 17] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h72 h78 h86 h87 h90 h92 h102 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,Z6960,(R u1 Z3 1)⟩,⟨Z1018,(R (R Z4741 u8 8) u72 72),(R Z7449 u92 92),Z1018⟩,⟨Z1731,(R Z5178 u78 78),Z1731,Z1731⟩,⟨(R u113 Z2556 113),Z6034,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3716,Z7086,(R Z189 u72 72)⟩,⟨Z1164,(R (R (R Z4817 u8 8) u72 72) u87 87),Z7599,Z1164⟩,⟨Z1966,(R Z5330 u87 87),Z1966,Z1966⟩,⟨Z2744,Z6336,Z2744,Z2744⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R (R Z3996 u8 8) u72 72) u87 87),Z7236,(R (R Z511 u78 78) u90 90)⟩,⟨Z1365,(R (R Z4907 u78 78) u87 87),Z7708,Z1365⟩,⟨(R u43 Z2213 43),(R Z5496 u86 86),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2887 u128 128),Z6660,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z774,(R Z4252 u127 127),(R (R Z7343 u16 16) u92 92),Z774⟩,⟨Z1519,(R Z5055 u127 127),Z1519,Z1519⟩,⟨(R u109 Z2325 109),Z5747,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u126 Z3206 126) u128 128),Z6850,(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,Z6977,(R u65 Z32 65)⟩,⟨Z1044,(R (R (R Z4759 u8 8) u72 72) u78 78),Z7477,Z1044⟩,⟨(R u107 Z1818 107),(R Z5211 u86 86),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),Z6068,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,Z7140,(R u65 Z233 65)⟩,⟨Z1219,(R (R (R Z4848 u8 8) u72 72) u127 127),Z7635,Z1219⟩,⟨Z2044,Z5385,Z2044,Z2044⟩,⟨Z2796,Z6414,Z2796,Z2796⟩⟩,⟨⟨Z559,(R (R Z4031 u8 8) u72 72),Z7261,Z559⟩,⟨(R u26 Z1414 26),Z4946,(R Z7746 u92 92),(R u26 Z1414 26)⟩,⟨(R u107 Z2236 107),(R (R Z5541 u87 87) u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2967 u62 62),Z6742,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4382 u87 87),(R Z7365 u16 16),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1577,(R Z5085 u78 78),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5775,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u64 Z3282 64),Z6893,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R Z6998 u92 92),(R u65 Z68 65)⟩,⟨Z1101,(R (R Z4778 u8 8) u72 72),Z7531,Z1101⟩,⟨Z1862,Z5248,Z1862,Z1862⟩,⟨Z2664,Z6174,Z2664,Z2664⟩⟩,⟨⟨Z300,Z3843,(R Z7181 u16 16),Z300⟩,⟨(R Z1301 u90 90),(R (R (R Z4867 u8 8) u72 72) u127 127),Z7656,(R Z1301 u90 90)⟩,⟨Z2080,(R (R Z5426 u86 86) u87 87),Z2080,Z2080⟩,⟨(R (R Z2839 u87 87) u127 127),Z6462,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z615 u92 92),Z4080,(R Z7299 u16 16),(R Z615 u92 92)⟩,⟨Z1431,(R Z4975 u87 87),Z7779,Z1431⟩,⟨(R u43 Z2252 43),(R (R Z5580 u87 87) u127 127),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3041 107),Z6780,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z959,Z4570,Z7406,Z959⟩,⟨Z1594,(R (R (R Z5107 u78 78) u87 87) u102 102),Z1594,Z1594⟩,⟨(R u49 Z2505 49),(R Z5810 u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,Z6915,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,Z7024,(R u65 Z130 65)⟩,⟨Z1119,(R (R (R Z4798 u8 8) u72 72) u127 127),(R Z7578 u92 92),Z1119⟩,⟨Z1888,(R Z5288 u102 102),Z1888,Z1888⟩,⟨Z2681,Z6296,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z437 65),Z3887,Z7206,(R u65 Z437 65)⟩,⟨(R u26 Z1319 26),(R (R Z4885 u8 8) u72 72),Z7685,(R u26 Z1319 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5465 u86 86) u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z2855 64),(R Z6536 u92 92),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4170 u78 78),(R Z7320 u16 16),(R Z692 u16 16)⟩,⟨Z1497,(R Z5020 u127 127),Z1497,Z1497⟩,⟨(R u45 Z2308 45),(R Z5697 u127 127),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3105,Z6815,Z3105,Z3105⟩⟩,⟨⟨Z995,Z4656,Z7430,Z995⟩,⟨(R u64 Z1638 64),(R Z5143 u78 78),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2521 113),(R Z5856 u127 127),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3462,Z6935,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,Z6964,(R u65 Z20 65)⟩,⟨Z1025,(R (R Z4745 u8 8) u72 72),Z7454,Z1025⟩,⟨Z1755,(R Z5184 u78 78),Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6042,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3735,Z7102,(R Z193 u72 72)⟩,⟨Z1168,(R (R (R Z4821 u8 8) u72 72) u87 87),Z7603,Z1168⟩,⟨Z1999,Z5352,Z1999,Z1999⟩,⟨(R Z2756 u62 62),Z6344,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4008 u8 8) u72 72),Z7242,(R u43 Z521 43)⟩,⟨Z1383,(R (R Z4913 u78 78) u102 102),Z7725,Z1383⟩,⟨(R u43 Z2223 43),(R (R Z5502 u86 86) u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2892 u128 128),Z6713,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z810,Z4280,(R Z7348 u16 16),Z810⟩,⟨(R u26 Z1525 26),(R Z5061 u78 78),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u45 Z2330 45),Z5754,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3213 64),Z6857,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R Z6982 u92 92),(R u1 Z37 1)⟩,⟨Z1065,(R (R (R Z4763 u8 8) u72 72) u78 78),Z7484,Z1065⟩,⟨Z1833,(R Z5218 u86 86),Z1833,Z1833⟩,⟨Z2642,Z6086,Z2642,Z2642⟩⟩,⟨⟨Z247,Z3799,Z7149,Z247⟩,⟨(R Z1227 u8 8),(R (R Z4853 u8 8) u72 72),Z7641,(R Z1227 u8 8)⟩,⟨Z2049,(R (R Z5396 u102 102) u127 127),Z2049,Z2049⟩,⟨Z2807,Z6428,Z2807,Z2807⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4036 u8 8) u72 72),Z7270,(R Z587 u16 16)⟩,⟨Z1418,(R Z4954 u86 86),(R Z7759 u92 92),Z1418⟩,⟨(R u107 Z2240 107),(R (R Z5550 u87 87) u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z2983 126),Z6755,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z883,(R (R Z4420 u87 87) u127 127),(R Z7373 u16 16),Z883⟩,⟨Z1581,(R (R Z5091 u78 78) u86 86),Z1581,Z1581⟩,⟨Z2435,Z5780,Z2435,Z2435⟩,⟨(R u64 Z3289 64),(R Z6901 u16 16),(R u64 Z3289 64),(R u64 Z3289 64)⟩⟩⟩,⟨⟨⟨Z87,Z3632,Z7003,Z87⟩,⟨Z1105,(R (R (R Z4783 u8 8) u72 72) u127 127),Z7535,Z1105⟩,⟨Z1873,Z5258,Z1873,Z1873⟩,⟨Z2669,Z6188,Z2669,Z2669⟩⟩,⟨⟨(R Z321 u8 8),Z3860,Z7189,(R Z321 u8 8)⟩,⟨Z1306,(R (R Z4871 u8 8) u72 72),Z7663,Z1306⟩,⟨(R Z2096 u102 102),(R Z5443 u86 86),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2843,Z6478,Z2843,Z2843⟩⟩,⟨⟨(R u45 Z622 45),(R Z4124 u78 78),(R Z7303 u16 16),(R u45 Z622 45)⟩,⟨Z1466,Z4997,Z7787,Z1466⟩,⟨(R u107 Z2272 107),Z5658,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3065 64),Z6788,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z982,(R Z4586 u127 127),Z7414,Z982⟩,⟨Z1601,(R (R Z5112 u78 78) u87 87),Z1601,Z1601⟩,⟨(R u113 Z2509 113),(R Z5828 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3432,(R Z6920 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3677,Z7032,(R Z162 u8 8)⟩,⟨Z1151,(R (R (R Z4803 u8 8) u72 72) u86 86),Z7583,Z1151⟩,⟨Z1913,Z5294,Z1913,Z1913⟩,⟨(R u49 Z2694 49),Z6304,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z459,(R (R Z3895 u8 8) u72 72),(R Z7217 u92 92),Z459⟩,⟨(R u26 Z1323 26),(R (R Z4890 u8 8) u72 72),(R Z7691 u92 92),(R u26 Z1323 26)⟩,⟨Z2176,(R (R Z5472 u86 86) u127 127),Z2176,Z2176⟩,⟨Z2859,(R Z6552 u92 92),Z2859,Z2859⟩⟩,⟨⟨Z696,(R Z4178 u78 78),(R Z7325 u16 16),Z696⟩,⟨Z1501,(R Z5030 u102 102),Z1501,Z1501⟩,⟨(R u45 Z2312 45),(R Z5716 u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6824,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z999,(R Z4692 u127 127),Z7435,Z999⟩,⟨Z1654,(R (R Z5149 u78 78) u102 102),Z1654,Z1654⟩,⟨(R u49 Z2525 49),(R Z5867 u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3467,Z6939,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3557,Z6968,(R u65 Z24 65)⟩,⟨Z1034,(R (R (R Z4750 u8 8) u72 72) u127 127),Z7458,Z1034⟩,⟨(R Z1778 u102 102),(R (R Z5191 u78 78) u127 127),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2602 113),Z6052,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3756,Z7119,(R u1 Z201 1)⟩,⟨Z1202,(R (R Z4838 u8 8) u72 72),Z7614,Z1202⟩,⟨Z2020,(R Z5372 u127 127),Z2020,Z2020⟩,⟨(R Z2760 u62 62),(R Z6364 u92 92),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4012 u8 8) u72 72),(R Z7248 u92 92),(R u43 Z531 43)⟩,⟨Z1400,(R Z4918 u78 78),(R Z7734 u92 92),Z1400⟩,⟨(R u107 Z2227 107),(R Z5521 u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),Z6719,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4300,(R (R Z7354 u16 16) u92 92),(R (R Z825 u72 72) u78 78)⟩,⟨(R u26 Z1536 26),(R Z5070 u78 78),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u45 Z2336 45),Z5758,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3237,Z6870,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3606,Z6988,(R u1 Z42 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z4768 u8 8) u72 72),Z7492,(R (R Z1091 u86 86) u87 87)⟩,⟨Z1847,(R Z5224 u87 87),Z1847,Z1847⟩,⟨Z2652,Z6112,Z2652,Z2652⟩⟩,⟨⟨(R Z269 u8 8),Z3813,(R Z7173 u16 16),(R Z269 u8 8)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z4858 u8 8) u72 72) u127 127),(R Z7647 u92 92),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2054,Z5409,Z2054,Z2054⟩,⟨Z2811,Z6442,Z2811,Z2811⟩⟩,⟨⟨Z592,(R (R (R Z4046 u8 8) u72 72) u127 127),Z7287,Z592⟩,⟨Z1423,(R Z4960 u86 86),(R Z7766 u92 92),Z1423⟩,⟨(R u43 Z2244 43),(R (R Z5563 u87 87) u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2996 u90 90),(R Z6766 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z925,Z4496,(R Z7381 u16 16),Z925⟩,⟨Z1585,(R (R Z5097 u78 78) u86 86),Z1585,Z1585⟩,⟨(R Z2482 u128 128),(R Z5787 u127 127),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3319,Z6906,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,Z7007,(R u1 Z100 1)⟩,⟨Z1109,(R (R Z4789 u8 8) u72 72),Z7569,Z1109⟩,⟨Z1879,(R Z5269 u102 102),Z1879,Z1879⟩,⟨Z2673,Z6218,Z2673,Z2673⟩⟩,⟨⟨(R Z348 u72 72),Z3868,Z7193,(R Z348 u72 72)⟩,⟨(R u26 Z1311 26),(R (R (R Z4876 u8 8) u72 72) u102 102),Z7674,(R u26 Z1311 26)⟩,⟨(R Z2100 u72 72),(R Z5450 u86 86),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2847,Z6488,Z2847,Z2847⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4136 u78 78) u87 87),(R Z7308 u16 16),(R u45 Z634 45)⟩,⟨Z1477,Z5006,Z7792,Z1477⟩,⟨(R u107 Z2276 107),Z5666,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3080,Z6800,Z3080,Z3080⟩⟩,⟨⟨Z986,Z4604,Z7419,Z986⟩,⟨(R Z1621 u127 127),(R Z5129 u78 78),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2513 113),(R (R Z5834 u102 102) u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3439,(R Z6925 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3684,(R Z7054 u16 16),(R Z166 u8 8)⟩,⟨Z1156,(R (R (R Z4807 u8 8) u72 72) u86 86),(R Z7589 u92 92),Z1156⟩,⟨Z1944,Z5304,Z1944,Z1944⟩,⟨(R u113 Z2714 113),(R Z6312 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R Z3979 u8 8) u72 72) u78 78),Z7225,(R u26 Z478 26)⟩,⟨(R u26 Z1327 26),(R (R Z4895 u8 8) u72 72),(R Z7695 u92 92),(R u26 Z1327 26)⟩,⟨Z2201,(R (R Z5483 u86 86) u102 102),Z2201,Z2201⟩,⟨Z2870,Z6572,Z2870,Z2870⟩⟩,⟨⟨(R Z747 u16 16),Z4206,(R Z7332 u16 16),(R Z747 u16 16)⟩,⟨Z1507,(R (R Z5035 u102 102) u127 127),Z1507,Z1507⟩,⟨(R u109 Z2316 109),(R (R Z5731 u102 102) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u126 Z3189 126),(R Z6839 u92 92),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z1003,(R Z4720 u127 127),Z7440,Z1003⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5154 u78 78),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2530 49),Z5978,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3501,Z6943,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3570,Z6973,(R u65 Z28 65)⟩,⟨(R Z1039 u92 92),(R (R (R (R Z4754 u8 8) u72 72) u78 78) u87 87),Z7466,(R Z1039 u92 92)⟩,⟨(R Z1782 u102 102),Z5203,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2612 113),(R Z6062 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R Z7135 u92 92),(R u65 Z226 65)⟩,⟨Z1210,(R (R Z4843 u8 8) u72 72),Z7628,Z1210⟩,⟨Z2032,Z5377,Z2032,Z2032⟩,⟨Z2787,Z6406,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4024 u8 8) u72 72),(R Z7254 u92 92),(R u107 Z551 107)⟩,⟨(R Z1408 u92 92),Z4932,(R Z7738 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2232 107),(R Z5532 u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2946,(R Z6732 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4326 u86 86),(R (R Z7358 u16 16) u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1573,(R (R Z5080 u78 78) u102 102),Z1573,Z1573⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z5767 u102 102) u127 127),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨(R u64 Z3272 64),Z6886,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3612,(R Z6994 u92 92),(R u65 Z64 65)⟩,⟨Z1097,(R (R Z4773 u8 8) u72 72),Z7513,Z1097⟩,⟨Z1856,(R Z5231 u87 87),Z1856,Z1856⟩,⟨Z2660,Z6140,Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3822,(R Z7177 u16 16),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u26 Z1257 26),(R (R Z4862 u8 8) u72 72),Z7652,(R u26 Z1257 26)⟩,⟨Z2061,(R Z5416 u127 127),Z2061,Z2061⟩,⟨(R Z2834 u127 127),(R Z6454 u92 92),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z609,(R Z4062 u86 86),(R Z7295 u16 16),Z609⟩,⟨(R u26 Z1427 26),(R (R Z4965 u86 86) u127 127),Z7774,(R u26 Z1427 26)⟩,⟨(R u43 Z2248 43),(R Z5573 u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3018 43),(R Z6774 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z4538,Z7398,(R (R Z934 u86 86) u90 90)⟩,⟨Z1589,(R (R Z5103 u78 78) u87 87),Z1589,Z1589⟩,⟨(R u49 Z2490 49),(R (R Z5795 u102 102) u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,Z6911,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,Z7013,(R u65 Z117 65)⟩,⟨Z1113,(R (R Z4793 u8 8) u72 72),Z7573,Z1113⟩,⟨Z1884,Z5280,Z1884,Z1884⟩,⟨Z2677,(R Z6242 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R Z352 u87 87),Z3882,Z7199,(R Z352 u87 87)⟩,⟨(R u26 Z1315 26),(R (R (R Z4880 u8 8) u72 72) u102 102),Z7679,(R u26 Z1315 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5460 u86 86),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u64 Z2851 64),Z6518,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4152 u78 78),(R Z7315 u16 16),(R u109 Z663 109)⟩,⟨Z1490,Z5012,Z7834,Z1490⟩,⟨(R u45 Z2298 45),(R Z5679 u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6808 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z991,(R Z4632 u102 102),(R Z7424 u92 92),Z991⟩,⟨(R u64 Z1629 64),(R Z5135 u78 78),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2517 113),Z5847,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3455,(R Z6930 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z181,Z3710,(R Z7065 u16 16),Z181⟩,⟨Z1160,(R (R (R (R Z4812 u8 8) u72 72) u86 86) u127 127),(R Z7593 u92 92),Z1160⟩,⟨Z1959,(R Z5311 u127 127),Z1959,Z1959⟩,⟨(R u113 Z2725 113),Z6320,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z3988 u8 8) u72 72),Z7230,(R Z507 u78 78)⟩,⟨(R u26 Z1333 26),(R (R (R Z4902 u8 8) u72 72) u127 127),Z7702,(R u26 Z1333 26)⟩,⟨Z2205,(R Z5489 u86 86),Z2205,Z2205⟩,⟨Z2878,Z6592,Z2878,Z2878⟩⟩,⟨⟨Z758,Z4234,(R Z7338 u16 16),Z758⟩,⟨Z1515,Z5048,Z1515,Z1515⟩,⟨(R u109 Z2321 109),(R Z5742 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 Z3202 126),(R Z6844 u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z1007,(R (R (R Z4736 u8 8) u72 72) u86 86),(R Z7445 u92 92),Z1007⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5167 u78 78) u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2552 113),Z5994,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3519,(R Z6949 u92 92),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R Z6961 u92 92),(R u1 Z12 1)⟩,⟨Z1019,(R (R Z4742 u8 8) u72 72),(R Z7450 u92 92),Z1019⟩,⟨Z1742,(R Z5179 u78 78),Z1742,Z1742⟩,⟨(R u113 Z2557 113),Z6036,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3719,Z7095,(R Z190 u72 72)⟩,⟨Z1165,(R (R (R (R Z4818 u8 8) u72 72) u87 87) u102 102),Z7600,Z1165⟩,⟨Z1967,(R Z5335 u87 87),Z1967,Z1967⟩,⟨Z2750,Z6338,Z2750,Z2750⟩⟩,⟨⟨Z512,(R (R Z4003 u8 8) u72 72),(R Z7238 u92 92),Z512⟩,⟨Z1371,(R Z4909 u78 78),Z7710,Z1371⟩,⟨(R u43 Z2214 43),(R (R Z5498 u86 86) u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2888 u128 128),Z6664,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z775,Z4268,(R Z7344 u16 16),Z775⟩,⟨(R u26 Z1520 26),(R Z5057 u78 78),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2326 109),(R Z5749 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u126 Z3207 126) u128 128),Z6851,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,Z6978,(R u65 Z34 65)⟩,⟨Z1045,(R (R (R (R Z4760 u8 8) u72 72) u78 78) u102 102),Z7479,Z1045⟩,⟨(R u107 Z1827 107),(R Z5213 u86 86),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,Z6070,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z237 65),Z3794,Z7141,(R u65 Z237 65)⟩,⟨Z1223,(R (R Z4849 u8 8) u72 72),Z7638,Z1223⟩,⟨Z2046,Z5387,Z2046,Z2046⟩,⟨Z2797,Z6416,Z2797,Z2797⟩⟩,⟨⟨Z565,(R (R Z4032 u8 8) u72 72),Z7263,Z565⟩,⟨(R u26 Z1415 26),Z4947,(R Z7750 u92 92),(R u26 Z1415 26)⟩,⟨(R u107 Z2237 107),(R (R Z5543 u87 87) u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z2973 126),Z6745,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4400 u87 87),(R Z7366 u16 16),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1578,(R (R Z5087 u78 78) u127 127),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5776,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u64 Z3283 64),Z6896,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R Z6999 u92 92),(R u65 Z69 65)⟩,⟨Z1102,(R (R Z4779 u8 8) u72 72),Z7532,Z1102⟩,⟨Z1863,(R Z5250 u102 102),Z1863,Z1863⟩,⟨Z2665,Z6176,Z2665,Z2665⟩⟩,⟨⟨Z315,Z3854,(R Z7183 u16 16),Z315⟩,⟨(R Z1302 u90 90),(R (R (R Z4868 u8 8) u72 72) u102 102),Z7657,(R Z1302 u90 90)⟩,⟨Z2081,(R (R Z5427 u86 86) u87 87),Z2081,Z2081⟩,⟨Z2840,Z6464,Z2840,Z2840⟩⟩,⟨⟨(R Z616 u92 92),Z4100,(R Z7300 u16 16),(R Z616 u92 92)⟩,⟨Z1432,(R Z4976 u87 87),Z7782,Z1432⟩,⟨(R u107 Z2269 107),(R Z5581 u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3045 107),Z6781,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z960,Z4572,Z7411,Z960⟩,⟨Z1595,(R (R Z5109 u78 78) u87 87),Z1595,Z1595⟩,⟨(R u113 Z2506 113),(R Z5813 u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3375,(R Z6917 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3672,Z7027,Z141⟩,⟨Z1121,(R (R (R (R Z4799 u8 8) u72 72) u86 86) u87 87),Z7579,Z1121⟩,⟨Z1889,(R Z5289 u102 102),Z1889,Z1889⟩,⟨(R u49 Z2682 49),Z6298,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3888,Z7207,(R u65 Z440 65)⟩,⟨(R u26 Z1320 26),(R (R Z4886 u8 8) u72 72),(R Z7688 u92 92),(R u26 Z1320 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5467 u86 86),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,(R Z6542 u92 92),Z2856,Z2856⟩⟩,⟨⟨(R Z693 u16 16),(R Z4172 u78 78),(R Z7321 u16 16),(R Z693 u16 16)⟩,⟨Z1498,Z5024,Z1498,Z1498⟩,⟨(R u45 Z2309 45),Z5699,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3121 45),(R Z6819 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z996,(R Z4672 u127 127),Z7431,Z996⟩,⟨(R u64 Z1643 64),(R Z5144 u78 78),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2522,(R Z5859 u127 127),Z2522,Z2522⟩,⟨Z3463,(R Z6936 u92 92),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z6965,(R u65 Z21 65)⟩,⟨Z1027,(R (R Z4746 u8 8) u72 72),Z7455,Z1027⟩,⟨Z1756,(R (R Z5186 u78 78) u127 127),Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z6043,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z194,Z3737,Z7105,Z194⟩,⟨Z1169,(R (R (R Z4822 u8 8) u72 72) u87 87),Z7607,Z1169⟩,⟨Z2006,Z5358,Z2006,Z2006⟩,⟨Z2757,Z6350,Z2757,Z2757⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4009 u8 8) u72 72),Z7244,(R u43 Z522 43)⟩,⟨Z1384,(R Z4915 u78 78),Z7727,Z1384⟩,⟨(R u43 Z2224 43),(R Z5503 u86 86),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2893,(R Z6715 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z813,Z4296,(R Z7349 u16 16),Z813⟩,⟨Z1527,(R Z5067 u78 78),Z1527,Z1527⟩,⟨(R u45 Z2331 45),Z5755,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3215 64),Z6860,(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,Z6983,(R u1 Z38 1)⟩,⟨Z1068,(R (R (R Z4764 u8 8) u72 72) u78 78),Z7486,Z1068⟩,⟨Z1837,(R Z5219 u86 86),Z1837,Z1837⟩,⟨Z2648,Z6088,Z2648,Z2648⟩⟩,⟨⟨Z256,Z3800,Z7150,Z256⟩,⟨Z1245,(R (R Z4854 u8 8) u72 72),(R Z7643 u92 92),Z1245⟩,⟨Z2050,Z5404,Z2050,Z2050⟩,⟨Z2808,Z6430,Z2808,Z2808⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4039 u8 8) u72 72),Z7283,(R Z588 u16 16)⟩,⟨Z1419,(R Z4955 u86 86),(R Z7760 u92 92),Z1419⟩,⟨(R u107 Z2241 107),(R Z5554 u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z2984 126),Z6758,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u26 Z894 26),Z4470,(R Z7375 u16 16),(R u26 Z894 26)⟩,⟨Z1582,(R (R Z5093 u78 78) u86 86),Z1582,Z1582⟩,⟨(R Z2457 u16 16),(R Z5782 u127 127),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 (R Z3290 u62 62) 64),Z6902,(R u64 (R Z3290 u62 62) 64),(R u64 (R Z3290 u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,Z7004,(R u1 Z89 1)⟩,⟨Z1106,(R (R (R Z4784 u8 8) u72 72) u86 86),Z7536,Z1106⟩,⟨Z1875,Z5263,Z1875,Z1875⟩,⟨Z2670,(R Z6194 u92 92),Z2670,Z2670⟩⟩,⟨⟨(R Z323 u8 8),Z3861,Z7190,(R Z323 u8 8)⟩,⟨(R u26 Z1308 26),(R (R Z4872 u8 8) u72 72),Z7665,(R u26 Z1308 26)⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z5444 u86 86),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2844,Z6480,Z2844,Z2844⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4130 u78 78) u86 86),(R Z7304 u16 16),(R u45 Z625 45)⟩,⟨Z1467,Z4999,Z7788,Z1467⟩,⟨(R u107 Z2273 107),Z5660,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3067,Z6794,Z3067,Z3067⟩⟩,⟨⟨(R Z983 u87 87),(R Z4588 u127 127),Z7415,(R Z983 u87 87)⟩,⟨Z1604,(R (R (R Z5114 u78 78) u87 87) u127 127),Z1604,Z1604⟩,⟨(R u113 Z2510 113),(R Z5829 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3433,(R (R Z6922 u16 16) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3680,Z7044,(R Z163 u8 8)⟩,⟨Z1152,(R (R (R Z4804 u8 8) u72 72) u86 86),Z7584,Z1152⟩,⟨(R u109 Z1930 109),(R Z5297 u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),Z6306,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z3975 u8 8) u72 72),Z7218,(R u26 Z471 26)⟩,⟨(R u26 Z1324 26),(R (R Z4891 u8 8) u72 72),(R Z7692 u92 92),(R u26 Z1324 26)⟩,⟨Z2177,(R Z5476 u86 86),Z2177,Z2177⟩,⟨(R u64 Z2860 64),(R Z6554 u92 92),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4180 u78 78),(R Z7327 u16 16),(R Z697 u16 16)⟩,⟨Z1503,(R Z5031 u102 102),Z1503,Z1503⟩,⟨(R u109 Z2313 109),(R Z5724 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z6825,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z1000,Z4696,Z7436,Z1000⟩,⟨Z1659,(R Z5151 u78 78),Z1659,Z1659⟩,⟨(R u49 Z2526 49),(R Z5870 u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,Z6940,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,Z6969,(R u65 Z25 65)⟩,⟨(R Z1036 u92 92),(R (R (R Z4751 u8 8) u72 72) u78 78),Z7459,(R Z1036 u92 92)⟩,⟨(R Z1779 u102 102),(R Z5194 u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2603 113),Z6054,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,Z7126,(R u1 Z206 1)⟩,⟨Z1203,(R (R Z4839 u8 8) u72 72),Z7619,Z1203⟩,⟨Z2021,Z5373,Z2021,Z2021⟩,⟨(R u126 Z2762 126),Z6372,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4015 u8 8) u72 72),(R Z7249 u92 92),(R u107 Z545 107)⟩,⟨Z1401,(R (R Z4920 u78 78) u127 127),(R Z7735 u92 92),Z1401⟩,⟨(R u107 Z2228 107),(R Z5527 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2934 113),(R Z6721 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z826 u78 78),(R Z4312 u127 127),(R (R Z7355 u16 16) u92 92),(R Z826 u78 78)⟩,⟨(R u126 Z1549 126),(R (R Z5072 u78 78) u127 127),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u45 Z2338 45),(R Z5760 u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3269 64),Z6871,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3608,Z6990,(R u1 Z44 1)⟩,⟨(R Z1093 u86 86),(R (R (R Z4769 u8 8) u72 72) u86 86),(R Z7502 u92 92),(R Z1093 u86 86)⟩,⟨Z1849,(R Z5225 u87 87),Z1849,Z1849⟩,⟨Z2653,Z6120,Z2653,Z2653⟩⟩,⟨⟨(R Z273 u8 8),Z3816,(R Z7174 u16 16),(R Z273 u8 8)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z4859 u8 8) u72 72),(R Z7648 u92 92),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2055,(R Z5411 u127 127),Z2055,Z2055⟩,⟨Z2813,Z6444,Z2813,Z2813⟩⟩,⟨⟨Z596,(R (R (R Z4047 u8 8) u72 72) u127 127),Z7288,Z596⟩,⟨(R u26 Z1424 26),(R Z4961 u86 86),Z7771,(R u26 Z1424 26)⟩,⟨(R u43 Z2245 43),(R (R (R Z5565 u87 87) u102 102) u127 127),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2999,(R Z6767 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z4510 u127 127),(R Z7388 u16 16),(R (R Z930 u86 86) u90 90)⟩,⟨Z1586,(R (R Z5098 u78 78) u86 86),Z1586,Z1586⟩,⟨(R Z2484 u128 128),(R Z5789 u102 102),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3322,(R Z6907 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,Z7010,(R u1 Z104 1)⟩,⟨Z1110,(R (R Z4790 u8 8) u72 72),Z7570,Z1110⟩,⟨Z1880,Z5274,Z1880,Z1880⟩,⟨Z2674,Z6220,Z2674,Z2674⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3875,Z7194,(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1312 26),(R (R (R Z4877 u8 8) u72 72) u102 102),Z7675,(R u26 Z1312 26)⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z5451 u86 86),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R u64 Z2848 64),(R Z6494 u92 92),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4142 u78 78),(R Z7309 u16 16),(R u109 Z657 109)⟩,⟨Z1487,Z5007,Z7813,Z1487⟩,⟨(R u107 Z2277 107),Z5667,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3092,Z6801,Z3092,Z3092⟩⟩,⟨⟨(R Z988 u87 87),Z4608,Z7420,(R Z988 u87 87)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z5130 u78 78) u102 102),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2514 113),(R (R Z5836 u102 102) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3451,(R Z6927 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3691,(R Z7055 u16 16),(R Z167 u8 8)⟩,⟨Z1157,(R (R (R Z4808 u8 8) u72 72) u86 86),(R Z7590 u92 92),Z1157⟩,⟨Z1950,(R Z5306 u127 127),Z1950,Z1950⟩,⟨(R u113 Z2718 113),Z6314,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z489,(R (R (R Z3980 u8 8) u72 72) u78 78),Z7227,Z489⟩,⟨(R u26 Z1328 26),(R (R (R Z4897 u8 8) u72 72) u127 127),Z7697,(R u26 Z1328 26)⟩,⟨Z2202,(R (R Z5484 u86 86) u102 102),Z2202,Z2202⟩,⟨Z2872,Z6584,Z2872,Z2872⟩⟩,⟨⟨(R Z748 u16 16),Z4210,(R (R Z7333 u16 16) u92 92),(R Z748 u16 16)⟩,⟨Z1509,Z5044,Z1509,Z1509⟩,⟨(R u109 Z2317 109),(R Z5737 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u126 Z3191 126),(R Z6840 u92 92),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨Z1004,(R Z4728 u127 127),Z7441,Z1004⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5156 u78 78) u127 127),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2549 113),Z5982,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3505,Z6944,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,Z6974,(R u65 Z29 65)⟩,⟨(R Z1040 u92 92),(R (R (R Z4756 u8 8) u72 72) u78 78),Z7472,(R Z1040 u92 92)⟩,⟨(R u43 Z1789 43),Z5205,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),(R Z6064 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,Z7137,(R u65 Z227 65)⟩,⟨Z1212,(R (R Z4844 u8 8) u72 72),Z7630,Z1212⟩,⟨Z2035,Z5378,Z2035,Z2035⟩,⟨Z2789,Z6408,Z2789,Z2789⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4026 u8 8) u72 72),(R Z7255 u92 92),(R u107 Z554 107)⟩,⟨(R Z1409 u92 92),Z4933,(R Z7739 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2233 107),(R Z5537 u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u26 Z2950 26),Z6735,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4328 u86 86),(R (R Z7360 u16 16) u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1574,(R Z5082 u78 78),Z1574,Z1574⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5769,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u64 Z3273 64),Z6889,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R Z6995 u92 92),(R u65 Z65 65)⟩,⟨Z1098,(R (R Z4774 u8 8) u72 72),(R Z7522 u92 92),Z1098⟩,⟨Z1858,(R Z5232 u87 87),Z1858,Z1858⟩,⟨Z2661,Z6148,Z2661,Z2661⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),Z3823,(R (R Z7178 u16 16) u92 92),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨(R u26 Z1258 26),(R (R Z4863 u8 8) u72 72),Z7653,(R u26 Z1258 26)⟩,⟨Z2063,(R (R Z5420 u86 86) u87 87),Z2063,Z2063⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z6456 u92 92),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4064 u86 86),(R Z7296 u16 16),(R Z612 u92 92)⟩,⟨(R u26 Z1428 26),(R Z4967 u87 87),Z7776,(R u26 Z1428 26)⟩,⟨(R u43 Z2249 43),(R (R Z5576 u87 87) u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3028 107),(R Z6775 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z936,(R Z4550 u127 127),Z7399,Z936⟩,⟨Z1590,(R (R Z5104 u78 78) u87 87),Z1590,Z1590⟩,⟨(R u49 Z2491 49),Z5797,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3351,Z6912,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,Z7014,(R u65 Z126 65)⟩,⟨Z1114,(R (R Z4794 u8 8) u72 72),Z7574,Z1114⟩,⟨Z1885,Z5281,Z1885,Z1885⟩,⟨Z2678,(R Z6264 u16 16),Z2678,Z2678⟩⟩,⟨⟨Z406,Z3883,Z7200,Z406⟩,⟨(R u26 Z1316 26),(R (R (R (R Z4882 u8 8) u72 72) u102 102) u127 127),Z7680,(R u26 Z1316 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5461 u86 86),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2852,Z6520,Z2852,Z2852⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4160 u78 78) u102 102),(R Z7316 u16 16),(R u109 Z664 109)⟩,⟨Z1491,Z5015,Z7837,Z1491⟩,⟨(R u45 Z2299 45),(R Z5682 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3102 u92 92),Z6809,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z992,(R Z4636 u102 102),Z7425,Z992⟩,⟨Z1630,(R (R Z5137 u78 78) u127 127),Z1630,Z1630⟩,⟨(R u113 Z2518 113),(R Z5849 u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3456,Z6932,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z182,Z3712,Z7069,Z182⟩,⟨Z1161,(R (R (R Z4814 u8 8) u72 72) u87 87),(R Z7595 u92 92),Z1161⟩,⟨Z1962,(R (R Z5313 u86 86) u87 87),Z1962,Z1962⟩,⟨(R u113 Z2726 113),Z6330,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R (R Z3990 u8 8) u72 72) u86 86),Z7233,(R (R Z508 u78 78) u90 90)⟩,⟨Z1360,(R Z4904 u78 78),Z7703,Z1360⟩,⟨Z2206,(R (R Z5493 u86 86) u127 127),Z2206,Z2206⟩,⟨Z2879,Z6616,Z2879,Z2879⟩⟩,⟨⟨Z764,Z4236,(R Z7339 u16 16),Z764⟩,⟨Z1516,(R Z5050 u127 127),Z1516,Z1516⟩,⟨(R u109 Z2322 109),Z5743,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 Z3203 126),(R Z6846 u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z1008,(R (R (R Z4737 u8 8) u72 72) u87 87),(R Z7446 u92 92),Z1008⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5168 u78 78) u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2553 113),Z6006,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3521,Z6950,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3533,Z6962,(R u1 Z18 1)⟩,⟨Z1021,(R (R (R Z4743 u8 8) u72 72) u102 102),(R Z7451 u92 92),Z1021⟩,⟨Z1749,(R (R Z5182 u78 78) u127 127),Z1749,Z1749⟩,⟨(R u113 Z2558 113),(R Z6040 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z191,Z3724,(R Z7097 u92 92),Z191⟩,⟨Z1166,(R (R (R Z4819 u8 8) u72 72) u87 87),Z7601,Z1166⟩,⟨Z1969,(R Z5337 u87 87),Z1969,Z1969⟩,⟨Z2753,Z6340,Z2753,Z2753⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4004 u8 8) u72 72),Z7239,(R u43 Z516 43)⟩,⟨Z1381,(R Z4911 u78 78),Z7723,Z1381⟩,⟨(R u43 Z2216 43),(R Z5499 u86 86),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2890 u128 128),Z6682,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z776,Z4270,(R Z7345 u16 16),Z776⟩,⟨Z1522,(R (R Z5058 u78 78) u86 86),Z1522,Z1522⟩,⟨(R u109 Z2327 109),(R Z5751 u127 127),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R u126 Z3208 126) u128 128),Z6852,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3583,Z6979,Z35⟩,⟨Z1046,(R (R (R Z4761 u8 8) u72 72) u78 78),Z7481,Z1046⟩,⟨(R u107 Z1828 107),(R (R Z5214 u86 86) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,Z6072,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z3795,Z7142,(R u65 Z239 65)⟩,⟨(R Z1224 u8 8),(R (R Z4850 u8 8) u72 72),Z7639,(R Z1224 u8 8)⟩,⟨Z2047,(R Z5389 u127 127),Z2047,Z2047⟩,⟨Z2801,Z6420,Z2801,Z2801⟩⟩,⟨⟨Z579,(R (R Z4034 u8 8) u72 72),Z7268,Z579⟩,⟨(R u26 Z1416 26),Z4948,(R Z7752 u92 92),(R u26 Z1416 26)⟩,⟨(R u107 Z2238 107),(R Z5546 u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2975,Z6749,Z2975,Z2975⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4402 u87 87),(R Z7367 u16 16),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1579,(R (R (R Z5088 u78 78) u86 86) u87 87),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5778 u127 127),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u64 Z3284 64),Z6897,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,Z7001,(R u65 Z70 65)⟩,⟨Z1103,(R (R Z4780 u8 8) u72 72),Z7533,Z1103⟩,⟨Z1866,Z5253,Z1866,Z1866⟩,⟨Z2666,Z6182,Z2666,Z2666⟩⟩,⟨⟨Z318,Z3858,(R Z7184 u16 16),Z318⟩,⟨(R Z1304 u90 90),(R (R Z4869 u8 8) u72 72),Z7658,(R Z1304 u90 90)⟩,⟨Z2083,(R (R Z5428 u86 86) u87 87),Z2083,Z2083⟩,⟨Z2841,Z6472,Z2841,Z2841⟩⟩,⟨⟨(R Z617 u92 92),Z4108,(R Z7301 u16 16),(R Z617 u92 92)⟩,⟨Z1433,(R (R Z4978 u87 87) u127 127),Z7783,Z1433⟩,⟨(R u107 Z2270 107),(R (R Z5583 u87 87) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3052,Z6782,Z3052,Z3052⟩⟩,⟨⟨Z970,Z4576,Z7412,Z970⟩,⟨Z1598,(R (R Z5110 u78 78) u87 87),Z1598,Z1598⟩,⟨(R u113 Z2507 113),(R Z5818 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3382,(R Z6918 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z156,Z3674,Z7029,Z156⟩,⟨Z1149,(R (R (R Z4801 u8 8) u72 72) u86 86),Z7580,Z1149⟩,⟨Z1890,(R (R Z5291 u102 102) u127 127),Z1890,Z1890⟩,⟨(R u49 Z2688 49),Z6300,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3889,Z7215,(R u65 Z446 65)⟩,⟨(R u26 Z1321 26),(R (R (R Z4888 u8 8) u72 72) u127 127),(R Z7689 u92 92),(R u26 Z1321 26)⟩,⟨Z2155,(R Z5468 u86 86),Z2155,Z2155⟩,⟨(R u64 Z2857 64),(R Z6548 u92 92),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4174 u78 78),(R (R Z7322 u16 16) u92 92),(R Z694 u16 16)⟩,⟨Z1499,Z5026,Z1499,Z1499⟩,⟨(R u45 Z2310 45),(R Z5701 u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3124 45),Z6820,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z997,Z4676,Z7432,Z997⟩,⟨(R Z1646 u16 16),(R Z5145 u78 78),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2523 49),Z5863,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3464,Z6937,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,Z6966,(R u65 Z22 65)⟩,⟨Z1028,(R (R Z4747 u8 8) u72 72),Z7456,Z1028⟩,⟨Z1771,(R Z5187 u78 78),Z1771,Z1771⟩,⟨(R u49 Z2588 49),Z6044,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,(R Z7108 u92 92),(R u1 Z195 1)⟩,⟨Z1171,(R (R (R Z4823 u8 8) u72 72) u87 87),Z7608,Z1171⟩,⟨Z2017,(R Z5362 u127 127),Z2017,Z2017⟩,⟨(R Z2758 u62 62),Z6354,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4010 u8 8) u72 72),Z7245,(R u43 Z525 43)⟩,⟨Z1385,(R Z4916 u78 78),Z7728,Z1385⟩,⟨(R u43 Z2225 43),(R (R Z5505 u86 86) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2902 49),Z6716,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z822,Z4297,(R Z7351 u16 16),Z822⟩,⟨(R u26 Z1531 26),(R Z5068 u78 78),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u45 Z2333 45),Z5756,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3216 64),Z6863,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,Z6984,(R u1 Z39 1)⟩,⟨(R (R Z1089 u86 86) u87 87),(R (R (R Z4765 u8 8) u72 72) u78 78),Z7489,(R (R Z1089 u86 86) u87 87)⟩,⟨Z1840,(R (R Z5221 u86 86) u127 127),Z1840,Z1840⟩,⟨Z2650,Z6092,Z2650,Z2650⟩⟩,⟨⟨Z265,Z3810,Z7163,Z265⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R Z4855 u8 8) u72 72),(R Z7644 u92 92),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2051,Z5405,Z2051,Z2051⟩,⟨Z2809,Z6434,Z2809,Z2809⟩⟩,⟨⟨Z589,(R (R Z4040 u8 8) u72 72),Z7284,Z589⟩,⟨Z1421,(R Z4956 u86 86),(R Z7763 u92 92),Z1421⟩,⟨Z2242,(R (R Z5558 u87 87) u127 127),Z2242,Z2242⟩,⟨Z2986,(R Z6764 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u26 Z900 26),Z4476,(R Z7378 u16 16),(R u26 Z900 26)⟩,⟨Z1583,(R (R (R Z5094 u78 78) u86 86) u102 102),Z1583,Z1583⟩,⟨Z2476,Z5783,Z2476,Z2476⟩,⟨Z3317,Z6904,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,Z7005,(R u1 Z91 1)⟩,⟨Z1107,(R (R (R Z4785 u8 8) u72 72) u87 87),Z7567,Z1107⟩,⟨Z1876,Z5264,Z1876,Z1876⟩,⟨Z2671,Z6198,Z2671,Z2671⟩⟩,⟨⟨Z341,Z3864,Z7191,Z341⟩,⟨(R u26 Z1309 26),(R (R Z4873 u8 8) u72 72),Z7669,(R u26 Z1309 26)⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z5448 u86 86),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨(R u64 Z2845 64),Z6484,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4132 u78 78) u86 86),(R Z7305 u16 16),(R u45 Z627 45)⟩,⟨Z1468,(R Z5001 u127 127),Z7789,Z1468⟩,⟨(R u107 Z2274 107),(R Z5662 u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u64 Z3070 64),(R Z6796 u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4592 u102 102),Z7417,(R Z984 u87 87)⟩,⟨Z1610,(R Z5127 u78 78),Z1610,Z1610⟩,⟨(R u113 Z2511 113),(R (R Z5831 u102 102) u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3434,(R Z6923 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3682,Z7045,(R Z164 u8 8)⟩,⟨Z1154,(R (R (R (R Z4805 u8 8) u72 72) u86 86) u102 102),Z7586,Z1154⟩,⟨(R u109 Z1931 109),(R Z5302 u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),Z6308,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z472,(R (R Z3976 u8 8) u72 72),Z7219,Z472⟩,⟨(R u26 Z1325 26),(R (R (R Z4893 u8 8) u72 72) u127 127),(R Z7693 u92 92),(R u26 Z1325 26)⟩,⟨Z2178,(R Z5477 u86 86),Z2178,Z2178⟩,⟨Z2867,(R Z6556 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z724,(R (R Z4186 u78 78) u127 127),(R Z7328 u16 16),Z724⟩,⟨Z1504,(R Z5032 u102 102),Z1504,Z1504⟩,⟨(R u109 Z2314 109),(R Z5727 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3150 109),Z6830,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1001,Z4700,Z7437,Z1001⟩,⟨Z1665,(R Z5152 u78 78),Z1665,Z1665⟩,⟨(R u49 Z2527 49),Z5960,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3498,Z6941,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,Z6971,(R u65 Z26 65)⟩,⟨(R Z1037 u92 92),(R (R (R Z4752 u8 8) u72 72) u78 78),Z7462,(R Z1037 u92 92)⟩,⟨(R Z1780 u102 102),Z5196,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2604 113),Z6056,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R Z7128 u92 92),(R u65 Z221 65)⟩,⟨Z1205,(R (R Z4840 u8 8) u72 72),Z7623,Z1205⟩,⟨Z2022,(R Z5374 u102 102),Z2022,Z2022⟩,⟨(R u126 Z2771 126),Z6402,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4016 u8 8) u72 72),(R Z7251 u92 92),(R u107 Z547 107)⟩,⟨Z1404,Z4925,(R Z7736 u92 92),Z1404⟩,⟨(R u107 Z2229 107),(R Z5529 u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2937 113),Z6722,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4322 u86 86),(R (R Z7356 u16 16) u92 92),(R (R Z827 u72 72) u78 78)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R Z5078 u78 78),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R u109 Z2356 109),(R Z5763 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3270 64),Z6872,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3609,(R Z6992 u92 92),(R u65 Z62 65)⟩,⟨(R Z1094 u87 87),(R (R (R Z4770 u8 8) u72 72) u87 87),Z7503,(R Z1094 u87 87)⟩,⟨Z1850,(R (R Z5227 u87 87) u102 102),Z1850,Z1850⟩,⟨Z2654,Z6124,Z2654,Z2654⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3818,(R Z7175 u16 16),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1254,(R (R (R Z4860 u8 8) u72 72) u102 102),(R Z7649 u92 92),Z1254⟩,⟨Z2057,Z5412,Z2057,Z2057⟩,⟨Z2816,Z6450,Z2816,Z2816⟩⟩,⟨⟨Z602,(R (R (R Z4048 u8 8) u72 72) u127 127),(R Z7293 u16 16),Z602⟩,⟨(R u26 Z1425 26),(R Z4962 u86 86),Z7772,(R u26 Z1425 26)⟩,⟨(R u43 Z2246 43),(R (R Z5571 u87 87) u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3005 43),(R (R Z6769 u16 16) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4512 u127 127),(R Z7390 u16 16),(R (R Z931 u86 86) u90 90)⟩,⟨Z1587,(R (R Z5099 u78 78) u86 86),Z1587,Z1587⟩,⟨(R Z2485 u128 128),(R Z5791 u102 102),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3325,Z6908,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,Z7011,(R u65 Z115 65)⟩,⟨Z1111,(R (R (R Z4791 u8 8) u72 72) u102 102),Z7571,Z1111⟩,⟨Z1882,(R Z5276 u127 127),Z1882,Z1882⟩,⟨Z2675,(R Z6234 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3880,Z7196,(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1313 26),(R (R (R Z4878 u8 8) u72 72) u102 102),Z7676,(R u26 Z1313 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5453 u86 86) u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z2849 64),(R Z6496 u92 92),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4144 u78 78),(R (R Z7310 u16 16) u92 92),(R u109 Z659 109)⟩,⟨Z1488,Z5009,Z7815,Z1488⟩,⟨(R u107 Z2278 107),Z5669,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3099 u128 128),Z6806,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z989,(R Z4624 u102 102),Z7421,Z989⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5132 u78 78),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2515 113),Z5843,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3452,(R Z6928 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z175,Z3707,(R Z7056 u16 16),Z175⟩,⟨Z1158,(R (R (R Z4809 u8 8) u72 72) u86 86),(R Z7591 u92 92),Z1158⟩,⟨Z1955,Z5307,Z1955,Z1955⟩,⟨(R u113 Z2719 113),Z6316,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z500,(R (R Z3983 u8 8) u72 72),(R Z7228 u92 92),Z500⟩,⟨(R u26 Z1330 26),(R (R Z4898 u8 8) u72 72),Z7700,(R u26 Z1330 26)⟩,⟨Z2203,(R (R Z5485 u86 86) u102 102),Z2203,Z2203⟩,⟨Z2873,Z6586,Z2873,Z2873⟩⟩,⟨⟨(R Z749 u16 16),Z4216,(R Z7334 u16 16),(R Z749 u16 16)⟩,⟨Z1513,(R Z5046 u127 127),Z1513,Z1513⟩,⟨(R u109 Z2319 109),Z5738,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 Z3193 126),(R Z6842 u92 92),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨Z1005,(R (R (R Z4733 u8 8) u72 72) u78 78),Z7442,Z1005⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5161 u78 78),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2550 113),Z5984,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,Z6946,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3574,Z6975,(R u65 Z30 65)⟩,⟨(R Z1041 u92 92),(R (R (R Z4757 u8 8) u72 72) u78 78),Z7475,(R Z1041 u92 92)⟩,⟨Z1807,(R Z5207 u127 127),Z1807,Z1807⟩,⟨(R u113 Z2614 113),Z6065,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3765,Z7138,(R u65 Z231 65)⟩,⟨Z1214,(R (R Z4845 u8 8) u72 72),(R Z7633 u92 92),Z1214⟩,⟨Z2038,Z5379,Z2038,Z2038⟩,⟨Z2792,(R Z6410 u92 92),Z2792,Z2792⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4028 u8 8) u72 72),Z7257,(R u107 Z557 107)⟩,⟨(R Z1410 u92 92),Z4934,(R Z7743 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2234 107),(R Z5538 u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u26 Z2962 26),Z6739,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4350 u86 86),(R Z7362 u16 16),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1575,(R Z5083 u78 78),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5770,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u64 Z3274 64),(R Z6891 u92 92),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R Z6996 u92 92),(R u65 Z66 65)⟩,⟨Z1099,(R (R Z4775 u8 8) u72 72),(R Z7526 u92 92),Z1099⟩,⟨Z1859,(R (R Z5234 u87 87) u127 127),Z1859,Z1859⟩,⟨Z2662,Z6152,Z2662,Z2662⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3825,(R Z7179 u16 16),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1280,(R (R Z4864 u8 8) u72 72),Z7654,Z1280⟩,⟨Z2066,(R (R Z5421 u86 86) u87 87),Z2066,Z2066⟩,⟨(R (R Z2837 u87 87) u127 127),Z6458,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z613,(R Z4066 u87 87),(R (R Z7297 u16 16) u92 92),Z613⟩,⟨(R u26 Z1429 26),(R Z4973 u87 87),Z7777,(R u26 Z1429 26)⟩,⟨(R u43 Z2250 43),(R Z5577 u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3033 107),(R Z6777 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z941,(R Z4552 u127 127),(R Z7401 u92 92),Z941⟩,⟨Z1591,(R (R Z5105 u78 78) u87 87),Z1591,Z1591⟩,⟨(R u49 Z2495 49),Z5798,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,Z6913,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3660,Z7022,(R u65 Z127 65)⟩,⟨Z1115,(R (R Z4795 u8 8) u72 72),Z7575,Z1115⟩,⟨Z1886,(R Z5284 u127 127),Z1886,Z1886⟩,⟨Z2679,(R Z6270 u16 16),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z414 1),Z3884,Z7203,(R u1 Z414 1)⟩,⟨(R u26 Z1317 26),(R (R Z4883 u8 8) u72 72),Z7682,(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5463 u86 86) u127 127),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,Z6526,Z2853,Z2853⟩⟩,⟨⟨(R Z665 u78 78),(R Z4166 u78 78),(R Z7317 u16 16),(R Z665 u78 78)⟩,⟨Z1493,Z5016,Z7843,Z1493⟩,⟨(R u45 Z2300 45),(R (R Z5686 u102 102) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6810,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z993,(R Z4640 u102 102),Z7426,Z993⟩,⟨(R u64 Z1632 64),(R Z5139 u78 78),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2519 113),(R Z5851 u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3458,Z6933,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z187,Z3713,Z7073,Z187⟩,⟨Z1162,(R (R (R Z4815 u8 8) u72 72) u87 87),Z7597,Z1162⟩,⟨Z1964,(R Z5328 u87 87),Z1964,Z1964⟩,⟨Z2731,Z6332,Z2731,Z2731⟩⟩,⟨⟨(R Z509 u90 90),(R (R (R Z3992 u8 8) u72 72) u86 86),Z7234,(R Z509 u90 90)⟩,⟨Z1361,(R Z4905 u78 78),Z7706,Z1361⟩,⟨(R u43 Z2211 43),(R Z5494 u86 86),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2882,Z6620,Z2882,Z2882⟩⟩,⟨⟨Z772,Z4240,(R Z7340 u16 16),Z772⟩,⟨Z1517,Z5051,Z1517,Z1517⟩,⟨(R u109 Z2323 109),Z5744,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 Z3204 126),Z6848,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z1009,(R (R Z4739 u8 8) u72 72),(R Z7447 u92 92),Z1009⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5169 u78 78) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2554 113),Z6012,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3522,Z6956,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3536,Z6963,(R u65 Z19 65)⟩,⟨Z1022,(R (R Z4744 u8 8) u72 72),Z7453,Z1022⟩,⟨Z1754,(R Z5183 u78 78),Z1754,Z1754⟩,⟨Z2574,Z6041,Z2574,Z2574⟩⟩,⟨⟨(R Z192 u72 72),Z3733,Z7098,(R Z192 u72 72)⟩,⟨Z1167,(R (R (R Z4820 u8 8) u72 72) u87 87),Z7602,Z1167⟩,⟨Z1996,(R (R Z5339 u87 87) u127 127),Z1996,Z1996⟩,⟨(R Z2755 u62 62),Z6342,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4006 u8 8) u72 72),Z7240,(R u43 Z519 43)⟩,⟨Z1382,(R Z4912 u78 78),Z7724,Z1382⟩,⟨(R u43 Z2218 43),(R Z5500 u86 86),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2891 u128 128),Z6704,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z809,Z4276,(R Z7347 u16 16),Z809⟩,⟨(R u26 Z1524 26),(R (R Z5059 u78 78) u87 87),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2328 109),(R Z5753 u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6853,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,Z6980,(R u1 Z36 1)⟩,⟨Z1064,(R (R (R Z4762 u8 8) u72 72) u78 78),Z7483,Z1064⟩,⟨(R u107 Z1830 107),(R Z5217 u86 86),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2636,Z6082,Z2636,Z2636⟩⟩,⟨⟨Z244,Z3797,Z7145,Z244⟩,⟨(R Z1226 u8 8),(R (R (R Z4851 u8 8) u72 72) u102 102),Z7640,(R Z1226 u8 8)⟩,⟨Z2048,(R Z5392 u102 102),Z2048,Z2048⟩,⟨Z2804,Z6422,Z2804,Z2804⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4035 u8 8) u72 72),Z7269,(R Z586 u16 16)⟩,⟨(R u26 Z1417 26),(R (R Z4952 u86 86) u87 87),(R Z7757 u92 92),(R u26 Z1417 26)⟩,⟨(R u107 Z2239 107),(R Z5548 u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z2978 126),(R Z6754 u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4418 u87 87) u127 127),(R Z7368 u16 16),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1580,(R (R Z5090 u78 78) u86 86),Z1580,Z1580⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5779,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u64 (R Z3286 u62 62) 64),Z6898,(R u64 (R Z3286 u62 62) 64),(R u64 (R Z3286 u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,Z7002,(R u65 Z71 65)⟩,⟨Z1104,(R (R Z4781 u8 8) u72 72),Z7534,Z1104⟩,⟨Z1869,(R Z5257 u127 127),Z1869,Z1869⟩,⟨Z2667,Z6186,Z2667,Z2667⟩⟩,⟨⟨Z320,Z3859,(R Z7186 u16 16),Z320⟩,⟨(R Z1305 u90 90),(R (R Z4870 u8 8) u72 72),Z7662,(R Z1305 u90 90)⟩,⟨Z2092,(R (R (R Z5430 u86 86) u87 87) u127 127),Z2092,Z2092⟩,⟨(R u64 Z2842 64),Z6476,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z618,(R Z4120 u127 127),(R Z7302 u16 16),Z618⟩,⟨Z1438,Z4992,Z7784,Z1438⟩,⟨(R u107 Z2271 107),(R (R Z5585 u87 87) u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3063 64),Z6784,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z971,Z4580,(R Z7413 u92 92),Z971⟩,⟨Z1599,(R (R Z5111 u78 78) u87 87),Z1599,Z1599⟩,⟨(R u113 Z2508 113),(R Z5819 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3388,(R Z6919 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z161,Z3675,Z7031,Z161⟩,⟨Z1150,(R (R (R Z4802 u8 8) u72 72) u86 86),Z7581,Z1150⟩,⟨(R u45 Z1892 45),Z5293,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2692 49),Z6302,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3890,Z7216,(R u65 Z449 65)⟩,⟨(R u26 Z1322 26),(R (R Z4889 u8 8) u72 72),(R Z7690 u92 92),(R u26 Z1322 26)⟩,⟨Z2175,(R Z5469 u86 86),Z2175,Z2175⟩,⟨(R u64 Z2858 64),(R Z6550 u92 92),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4176 u78 78),(R Z7323 u16 16),(R Z695 u16 16)⟩,⟨Z1500,(R Z5028 u127 127),Z1500,Z1500⟩,⟨(R u45 Z2311 45),(R Z5706 u127 127),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6823,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z998,Z4680,(R Z7434 u92 92),Z998⟩,⟨Z1653,(R (R Z5147 u78 78) u127 127),Z1653,Z1653⟩,⟨(R u49 Z2524 49),(R Z5865 u127 127),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z6938,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3555,Z6967,(R u65 Z23 65)⟩,⟨Z1031,(R (R Z4748 u8 8) u72 72),Z7457,Z1031⟩,⟨Z1772,(R (R Z5189 u78 78) u127 127),Z1772,Z1772⟩,⟨(R u49 Z2591 49),Z6050,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3741,Z7109,(R u1 Z200 1)⟩,⟨Z1201,(R (R (R (R Z4825 u8 8) u72 72) u87 87) u127 127),Z7610,Z1201⟩,⟨Z2018,Z5368,Z2018,Z2018⟩,⟨(R Z2759 u62 62),Z6356,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4011 u8 8) u72 72),Z7246,(R u43 Z530 43)⟩,⟨Z1397,(R Z4917 u78 78),(R Z7733 u92 92),Z1397⟩,⟨(R u107 Z2226 107),(R (R Z5507 u86 86) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2921 113),Z6718,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4299,(R (R Z7353 u16 16) u92 92),(R (R Z824 u72 72) u78 78)⟩,⟨Z1533,(R Z5069 u78 78),Z1533,Z1533⟩,⟨(R u45 Z2334 45),Z5757,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3220 64),Z6869,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,Z6987,(R u1 Z41 1)⟩,⟨(R (R Z1090 u86 86) u87 87),(R (R (R (R Z4767 u8 8) u72 72) u78 78) u127 127),(R Z7491 u92 92),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1841,(R Z5223 u87 87),Z1841,Z1841⟩,⟨Z2651,Z6094,Z2651,Z2651⟩⟩,⟨⟨Z267,Z3811,Z7165,Z267⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R Z4856 u8 8) u72 72),(R Z7646 u92 92),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2052,Z5408,Z2052,Z2052⟩,⟨Z2810,Z6440,Z2810,Z2810⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4045 u8 8) u72 72) u127 127),Z7285,(R Z591 u16 16)⟩,⟨Z1422,(R Z4959 u86 86),(R Z7764 u92 92),Z1422⟩,⟨(R u43 Z2243 43),(R (R Z5561 u87 87) u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z2989 126),(R Z6765 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z906,Z4494,(R Z7379 u16 16),Z906⟩,⟨Z1584,(R (R Z5096 u78 78) u86 86),Z1584,Z1584⟩,⟨Z2479,(R Z5785 u127 127),Z2479,Z2479⟩,⟨Z3318,Z6905,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,Z7006,(R u1 Z92 1)⟩,⟨Z1108,(R (R Z4788 u8 8) u72 72),(R Z7568 u92 92),Z1108⟩,⟨Z1877,(R Z5267 u127 127),Z1877,Z1877⟩,⟨Z2672,Z6202,Z2672,Z2672⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3866,(R Z7192 u92 92),(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1310 26),(R (R (R Z4875 u8 8) u72 72) u127 127),Z7673,(R u26 Z1310 26)⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z5449 u86 86),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2846,Z6486,Z2846,Z2846⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4134 u78 78) u87 87),(R Z7307 u16 16),(R u45 Z628 45)⟩,⟨Z1471,Z5003,Z7791,Z1471⟩,⟨(R u107 Z2275 107),(R Z5664 u102 102),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3076,Z6797,Z3076,Z3076⟩⟩,⟨⟨(R Z985 u87 87),Z4596,Z7418,(R Z985 u87 87)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5128 u78 78),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2512 113),(R Z5832 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3437,(R Z6924 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z165,Z3683,(R Z7053 u16 16),Z165⟩,⟨Z1155,(R (R (R Z4806 u8 8) u72 72) u86 86),(R Z7588 u92 92),Z1155⟩,⟨(R Z1939 u102 102),Z5303,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2713 113),(R Z6310 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u26 Z475 26),(R (R (R Z3978 u8 8) u72 72) u78 78),Z7223,(R u26 Z475 26)⟩,⟨(R u26 Z1326 26),(R (R Z4894 u8 8) u72 72),(R Z7694 u92 92),(R u26 Z1326 26)⟩,⟨Z2179,(R (R Z5480 u86 86) u127 127),Z2179,Z2179⟩,⟨Z2869,(R Z6562 u92 92),Z2869,Z2869⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4188 u78 78) u127 127),(R Z7330 u16 16),(R Z746 u16 16)⟩,⟨Z1506,(R Z5033 u102 102),Z1506,Z1506⟩,⟨(R u109 Z2315 109),(R Z5728 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3151 109),Z6833,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1002,(R Z4708 u127 127),Z7438,Z1002⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5153 u78 78),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2528 49),Z5972,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3500,Z6942,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R Z6972 u92 92),(R u65 Z27 65)⟩,⟨Z1038,(R (R (R (R Z4753 u8 8) u72 72) u78 78) u86 86),Z7464,Z1038⟩,⟨Z1781,Z5197,Z1781,Z1781⟩,⟨(R u113 Z2605 113),(R Z6061 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R Z7132 u92 92),(R u65 Z225 65)⟩,⟨Z1206,(R (R (R Z4841 u8 8) u72 72) u102 102),Z7625,Z1206⟩,⟨Z2025,Z5376,Z2025,Z2025⟩,⟨(R (R Z2783 u86 86) u102 102),Z6404,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4020 u8 8) u72 72) u102 102),(R Z7253 u92 92),(R u107 Z548 107)⟩,⟨(R Z1407 u92 92),Z4926,(R Z7737 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2230 107),(R (R Z5531 u87 87) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2942,Z6725,Z2942,Z2942⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4324 u86 86),(R (R Z7357 u16 16) u92 92),(R (R Z829 u72 72) u78 78)⟩,⟨Z1572,(R Z5079 u78 78),Z1572,Z1572⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z5765 u102 102),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨(R u64 Z3271 64),(R Z6885 u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3610,(R Z6993 u92 92),(R u65 Z63 65)⟩,⟨Z1096,(R (R Z4772 u8 8) u72 72),Z7507,Z1096⟩,⟨Z1853,(R Z5230 u87 87),Z1853,Z1853⟩,⟨Z2659,(R Z6132 u92 92),Z2659,Z2659⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3820,(R Z7176 u16 16),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u26 Z1255 26),(R (R Z4861 u8 8) u72 72),(R Z7650 u92 92),(R u26 Z1255 26)⟩,⟨Z2060,(R Z5414 u127 127),Z2060,Z2060⟩,⟨Z2819,Z6452,Z2819,Z2819⟩⟩,⟨⟨Z604,(R Z4052 u78 78),(R Z7294 u16 16),Z604⟩,⟨(R u26 Z1426 26),(R Z4963 u86 86),Z7773,(R u26 Z1426 26)⟩,⟨(R u43 Z2247 43),(R Z5572 u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3009 43),(R Z6770 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z932 u86 86),Z4534,(R Z7393 u16 16),(R Z932 u86 86)⟩,⟨Z1588,(R (R (R Z5101 u78 78) u86 86) u127 127),Z1588,Z1588⟩,⟨(R Z2486 u128 128),(R Z5792 u102 102),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3327,Z6909,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3653,Z7012,(R u65 Z116 65)⟩,⟨Z1112,(R (R Z4792 u8 8) u72 72),Z7572,Z1112⟩,⟨Z1883,Z5278,Z1883,Z1883⟩,⟨Z2676,(R Z6236 u16 16),Z2676,Z2676⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3881,Z7198,(R (R Z351 u72 72) u87 87)⟩,⟨(R u26 Z1314 26),(R (R (R Z4879 u8 8) u72 72) u102 102),Z7678,(R u26 Z1314 26)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5459 u86 86),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2850,Z6504,Z2850,Z2850⟩⟩,⟨⟨(R u109 Z660 109),(R Z4146 u78 78),(R Z7311 u16 16),(R u109 Z660 109)⟩,⟨Z1489,(R Z5011 u127 127),Z7833,Z1489⟩,⟨(R u45 Z2297 45),Z5675,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6807,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z990,(R Z4628 u102 102),Z7423,Z990⟩,⟨Z1625,(R Z5133 u78 78),Z1625,Z1625⟩,⟨(R u113 Z2516 113),(R Z5846 u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3454,(R Z6929 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z176,Z3708,(R Z7059 u16 16),Z176⟩,⟨Z1159,(R (R (R Z4810 u8 8) u72 72) u86 86),(R Z7592 u92 92),Z1159⟩,⟨Z1956,(R Z5309 u127 127),Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z6318,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z3984 u8 8) u72 72),Z7229,(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1332 26),(R (R (R Z4900 u8 8) u72 72) u127 127),Z7701,(R u26 Z1332 26)⟩,⟨Z2204,(R (R (R Z5487 u86 86) u102 102) u127 127),Z2204,Z2204⟩,⟨Z2876,Z6588,Z2876,Z2876⟩⟩,⟨⟨Z752,Z4232,(R Z7336 u16 16),Z752⟩,⟨Z1514,Z5047,Z1514,Z1514⟩,⟨(R u109 Z2320 109),Z5740,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 Z3201 126),(R Z6843 u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z1006,(R (R Z4735 u8 8) u72 72),(R Z7444 u92 92),Z1006⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5164 u78 78) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),(R Z5992 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3517,Z6947,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,Z6976,(R u65 Z31 65)⟩,⟨Z1042,(R (R (R Z4758 u8 8) u72 72) u78 78),Z7476,Z1042⟩,⟨(R u107 Z1815 107),(R Z5210 u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),Z6066,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,Z7139,(R u65 Z232 65)⟩,⟨Z1216,(R (R Z4846 u8 8) u72 72),Z7634,Z1216⟩,⟨Z2043,(R Z5381 u127 127),Z2043,Z2043⟩,⟨Z2795,(R Z6412 u92 92),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4030 u8 8) u72 72),Z7260,(R u107 Z558 107)⟩,⟨(R Z1411 u92 92),(R Z4936 u127 127),(R Z7744 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2235 107),(R Z5539 u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u26 Z2966 26),Z6740,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4366 u86 86) u127 127),(R Z7364 u16 16),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1576,(R Z5084 u78 78),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5774,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u64 Z3281 64),Z6892,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R Z6997 u92 92),(R u65 Z67 65)⟩,⟨Z1100,(R (R (R Z4776 u8 8) u72 72) u102 102),(R Z7527 u92 92),Z1100⟩,⟨Z1861,Z5247,Z1861,Z1861⟩,⟨Z2663,Z6160,Z2663,Z2663⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),Z3830,(R Z7180 u16 16),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1293,(R (R Z4865 u8 8) u72 72),Z7655,Z1293⟩,⟨(R Z2072 u8 8),(R (R Z5425 u86 86) u87 87),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R (R Z2838 u87 87) u127 127),Z6460,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R Z614 u92 92),Z4076,(R Z7298 u16 16),(R Z614 u92 92)⟩,⟨Z1430,(R Z4974 u87 87),Z7778,Z1430⟩,⟨(R u43 Z2251 43),(R Z5578 u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3035 107),Z6779,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z958,Z4568,Z7402,Z958⟩,⟨Z1592,(R (R Z5106 u78 78) u87 87),Z1592,Z1592⟩,⟨(R u49 Z2496 49),Z5807,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3357,Z6914,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,Z7023,(R u65 Z128 65)⟩,⟨Z1117,(R (R Z4796 u8 8) u72 72),Z7576,Z1117⟩,⟨Z1887,(R Z5287 u102 102),Z1887,Z1887⟩,⟨Z2680,(R Z6280 u16 16),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R Z7205 u92 92),(R u65 Z434 65)⟩,⟨(R u26 Z1318 26),(R (R Z4884 u8 8) u72 72),Z7683,(R u26 Z1318 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5464 u86 86),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z2854 64),(R Z6534 u92 92),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z688,(R Z4168 u78 78),(R Z7318 u16 16),Z688⟩,⟨Z1494,Z5018,Z7844,Z1494⟩,⟨(R u45 Z2301 45),Z5688,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6812,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z994,(R (R Z4648 u102 102) u127 127),Z7429,Z994⟩,⟨(R u64 Z1634 64),(R (R Z5140 u78 78) u102 102),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2520 113),Z5853,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3460,Z6934,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3715,Z7078,(R Z188 u72 72)⟩,⟨Z1163,(R (R (R Z4816 u8 8) u72 72) u87 87),Z7598,Z1163⟩,⟨Z1965,(R Z5329 u87 87),Z1965,Z1965⟩,⟨Z2734,Z6334,Z2734,Z2734⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z3994 u8 8) u72 72) u87 87),Z7235,(R (R Z510 u78 78) u90 90)⟩,⟨Z1362,(R (R Z4906 u78 78) u86 86),Z7707,Z1362⟩,⟨(R u43 Z2212 43),(R Z5495 u86 86),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2885,Z6624,Z2885,Z2885⟩⟩,⟨⟨Z773,(R Z4250 u127 127),(R Z7341 u16 16),Z773⟩,⟨Z1518,(R Z5053 u127 127),Z1518,Z1518⟩,⟨(R u109 Z2324 109),(R Z5746 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u126 Z3205 126) u128 128),Z6849,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z1016,(R (R Z4740 u8 8) u72 72),(R Z7448 u92 92),Z1016⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5171 u78 78) u102 102) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2555 113),Z6032,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3524,Z6959,Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35535 ok35535)
