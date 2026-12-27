import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s40575 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473689) (lf 130853695766576) (lf 57349)) (node (lf 128654404575394) (lf 1135020368882270286) (lf 128654404575394) (lf 128654404575394)) (node (lf 99135754527527676485877768) (lf 8265060179407863906358) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642343) (lf 6567779557548658819084) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476770955) (lf 3490127) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567661928462) (lf 8855301933377975222302) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 114912858267791) (lf 8265069198701746569292) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823949) (lf 96766553096206) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12147925139) (lf 774708756708950046) (lf 12147925139) (lf 12147925139)) (node (lf 3691405351) (lf 9150485872852442087464) (lf 3691405351) (lf 3691405351)) (node (lf 581655) (lf 1071979316391034894) (lf 581655) (lf 581655)) (node (lf 1085498367650955440) (lf 792727003643379754) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88255274414894044026257412) (lf 1008905283517022260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823216672799) (lf 9150593961442522431532) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826975) (lf 936836692550746120) (lf 1826975) (lf 1826975)) (node (lf 8389615723) (lf 129753378816036) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1597587) (lf 3227941) (lf 936856487249707076) (lf 1597587)) (node (lf 11068532859376786292748) (lf 1144050657881211000) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8560262142083443753096) (lf 9372062982216054931510) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803301) (lf 846773496364531724) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112711552835717) (lf 3514795) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583834161) (lf 8855446048566051340318) (lf 7583834161) (lf 7583834161)) (node (lf 53331750412361) (lf 9298167932724164952142) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 1062937482922655764) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 188437) (lf 1144021518340046878) (lf 188437) (lf 188437)) (node (lf 450613) (lf 9371954888128416448552) (lf 450613) (lf 450613)) (node (lf 8120967257) (lf 14966620196) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028083) (lf 11946688562) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 100616656707719) (lf 918834390481076278) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115557105825) (lf 9371765743541136310324) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925349) (lf 846770197561163784) (lf 1925349) (lf 1925349)) (node (lf 14020088513050675347548) (lf 12617826342) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 9003074061943710777406) (lf 13221601413)) (node (lf 130304007577741) (lf 7084324430306089467934) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 8855365002464456196160) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 12617613324) (lf 7449976939) (lf 7449976939))) (node (node (lf 86871016292486) (lf 3162479) (lf 86871016292486) (lf 86871016292486)) (node (lf 1089971177462849698) (lf 8264916056523206393896) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 114912858317001) (lf 9372081028500401651824) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144046262788374758) (lf 6567833605142233874452) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1288081174635470862) (lf 878301994438541356) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4228276267) (lf 7379517379178834346028) (lf 4228276267) (lf 4228276267)) (node (lf 12765696389844770111562) (lf 14966718512) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9298276040563618513076) (lf 6567788577942053109796) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7046766631) (lf 927848738507571264) (lf 7046766631) (lf 7046766631)) (node (lf 11953940559313576148996) (lf 8855355988668131672116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 7674701293364533772296) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902398014) (lf 936852087995236394) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13356032135) (lf 3375433) (lf 13356032135) (lf 13356032135)) (node (lf 3288653839) (lf 9150395795362336374814) (lf 3288653839) (lf 3288653839)) (node (lf 130305886822541) (lf 9298077857433082495048) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930661) (lf 10738581518) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1225005487863463944) (lf 3375485) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 103915996995733) (lf 8264961092519480180776) (lf 103915996995733) (lf 103915996995733)) (node (lf 942163) (lf 1004393985764278284) (lf 942163) (lf 942163)) (node (lf 13577312605488242360368) (lf 130851816718356) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 123158188531870) (lf 1116987273641484332) (lf 123158188531870) (lf 123158188531870)) (node (lf 532543) (lf 8265042159511796252716) (lf 532543) (lf 532543)) (node (lf 8389369933) (lf 6493884492663606050824) (lf 8389369933) (lf 8389369933)) (node (lf 16577781943) (lf 96768029491236) (lf 16577781943) (lf 16577781943))) (node (node (lf 128104984289447) (lf 1117002671837872200) (lf 128104984289447) (lf 128104984289447)) (node (lf 6912794631) (lf 9372062981116543303732) (lf 6912794631) (lf 6912794631)) (node (lf 15369543845) (lf 6567707499954620760076) (lf 15369543845) (lf 15369543845)) (node (lf 3252619) (lf 936852088397889584) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 1098981675117740082) (lf 1138821)) (node (lf 1417261) (lf 1117015863829921888) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 9371864823832450269238) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 9002749775282748817420) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624270987) (lf 3473751) (lf 13624270987) (lf 13624270987)) (node (lf 401453) (lf 7600959365160463040542) (lf 401453) (lf 401453)) (node (lf 131405532717199) (lf 8855446073854818779212) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057627309) (lf 1062952875682791438) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 188435) (lf 878301993499017246) (lf 188435) (lf 188435)) (node (lf 105015642841255) (lf 8855355982071061905448) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777863) (lf 122607358967856) (lf 1777863) (lf 1777863)) (node (lf 16846332147) (lf 882798996190953514) (lf 16846332147) (lf 16846332147))) (node (node (lf 99517145063557) (lf 1080962874132160564) (lf 99517145063557) (lf 99517145063557)) (node (lf 140200686117023) (lf 9298239971626505338924) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348696) (lf 6125057697579801018376) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1040507) (lf 846770199574429734) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 1062963873886077008) (lf 4630585349)) (node (lf 130304007577771) (lf 6715371534432717832222) (lf 130304007577771) (lf 130304007577771)) (node (lf 99740291179273090748661770) (lf 8265042170506912530496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835899561) (lf 8707655913298387664908) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112161729912970) (lf 3228003) (lf 112161729912970) (lf 112161729912970)) (node (lf 132504104607913) (lf 9150666011339979096094) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510223439) (lf 9372026966613175435342) (lf 6510223439) (lf 6510223439)) (node (lf 8523735147) (lf 6493992585651732906004) (lf 8523735147) (lf 8523735147))) (node (node (lf 10671579283) (lf 819747502097350696) (lf 10671579283) (lf 10671579283)) (node (lf 450601) (lf 9298275998224501112872) (lf 450601) (lf 450601)) (node (lf 991321) (lf 1004407181648838694) (lf 991321) (lf 991321)) (node (lf 139104664576181) (lf 130854501482606) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1035920284480454790) (lf 1008913531129298998) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115624206496) (lf 8265006135112823734324) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925351) (lf 846773496096096264) (lf 1925351) (lf 1925351)) (node (lf 139105067180221) (lf 846773498377797674) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 129757942218856) (lf 7231862348606289805445)) (node (lf 130304812884109) (lf 8264916051025648255006) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939107644646129676) (lf 8855446067257749012544) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846266603) (lf 9002866868873060663308) (lf 16846266603) (lf 16846266603))) (node (node (lf 113260302033030) (lf 3457393) (lf 113260302033030) (lf 113260302033030)) (node (lf 1482805) (lf 9371720700947792756776) (lf 1482805) (lf 1482805)) (node (lf 132505178595529) (lf 1004380791356112904) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144045712696983758) (lf 9002803822876323872788) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 88521357582479) (lf 900827139401121836) (lf 88521357582479) (lf 88521357582479)) (node (lf 172631513251882) (lf 9150404810258172526636) (lf 172631513251882) (lf 172631513251882)) (node (lf 1810587) (lf 1827004) (lf 1810587) (lf 1810587)) (node (lf 8121147447) (lf 6567806592340562624548) (lf 8121147447) (lf 8121147447))) (node (node (lf 57727649128485) (lf 1080971125838446656) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713432342661) (lf 8855364995867386429492) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 130851011411976) (lf 7315693605) (lf 7315693605)) (node (lf 140204578889967) (lf 8707718980185845383210) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 335881) (lf 3490121) (lf 335881) (lf 335881)) (node (lf 7449485327) (lf 7379517371482252951582) (lf 7449485327) (lf 7449485327)) (node (lf 8707800064226900869260) (lf 9150512912042392404040) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792429645) (lf 846767998940528654) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1225023082331226120) (lf 3506557) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 134702322573461) (lf 9371765736944066543656) (lf 134702322573461) (lf 134702322573461)) (node (lf 120960776175764) (lf 882782498349154316) (lf 120960776175764) (lf 120960776175764)) (node (lf 132507192107185) (lf 792723705108496420) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 303139) (lf 1144021519279570988) (lf 303139) (lf 303139)) (node (lf 69823350956087) (lf 9371846803936382615596) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 76974940848136) (lf 15101305037) (lf 15101305037)) (node (lf 8121147497) (lf 9002812838871671652388) (lf 8121147497) (lf 8121147497))) (node (node (lf 128104447385737) (lf 927853686511222860) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503843527) (lf 7600923349557583544374) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 81373255860236) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 7674701315354766327856) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 104465550524466) (lf 1138823)) (node (lf 24741897609229) (lf 1135030264486920288) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 8855446061760190873654) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751456828358694338600) (lf 6494019602851450667020) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1155085) (lf 3490139) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 9298059819944828796958) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 9150666036628746534988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127393965) (lf 8781713106670514438158) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3691241495) (lf 918841536971112478) (lf 3691241495) (lf 3691241495)) (node (lf 855784546461073558) (lf 8265069178910537269288) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023647) (lf 1310803) (lf 2023647) (lf 2023647)) (node (lf 16846315699) (lf 11409817642) (lf 16846315699) (lf 16846315699))) (node (node (lf 6641602578041397330052) (lf 1135006073083625524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139650863194270) (lf 9372080991117006307372) (lf 139650863194270) (lf 139650863194270)) (node (lf 1013431976714764496) (lf 90169080578056) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 16980599019) (lf 8560081975002093977638) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630683653) (lf 3506477) (lf 1071984267280367720) (lf 4630683653)) (node (lf 103915460059277) (lf 7600815249972386922526) (lf 103915460059277) (lf 103915460059277)) (node (lf 15772278987) (lf 9371846814931498893376) (lf 15772278987) (lf 15772278987)) (node (lf 136904835670185) (lf 846774595876175884) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5301723147) (lf 3211625) (lf 5301723147) (lf 5301723147)) (node (lf 131954281685164) (lf 9372062969021915398174) (lf 131954281685164) (lf 131954281685164)) (node (lf 5436448841) (lf 9150666047623862812768) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735787) (lf 90169885884436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 156136825323532) (lf 918841537642201128) (lf 156136825323532) (lf 156136825323532)) (node (lf 8120705077) (lf 7084360466799689891884) (lf 8120705077) (lf 8120705077)) (node (lf 15101272265) (lf 1004407181917274154) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028021) (lf 13154648132) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 26940786663461) (lf 1080971125167358006) (lf 26940786663461) (lf 26940786663461)) (node (lf 614467) (lf 9371810779537410097204) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 96766150443016) (lf 1990891) (lf 1990891)) (node (lf 1139548161054703836) (lf 96768432144426) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488486540) (lf 9371720695450234617886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871749) (lf 9150666030031676768320) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 127552744914956) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435940877) (lf 3277173) (lf 5435940877) (lf 5435940877)) (node (lf 29140480991253) (lf 7527082322370501181480) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353741) (lf 122608164077576) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946225) (lf 97866467393556) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8191075032088930599054) (lf 918841537910636588) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139101174472877) (lf 7527136367765052981292) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056395) (lf 14966833214) (lf 2056395) (lf 2056395)) (node (lf 16712130803) (lf 9002776810074652622884) (lf 16712130803) (lf 16712130803))) (node (node (lf 3288670217) (lf 1135014321366990912) (lf 3288670217) (lf 3288670217)) (node (lf 13758931077) (lf 8855446060660679245876) (lf 13758931077) (lf 13758931077)) (node (lf 16443580645) (lf 846754804666581004) (lf 16443580645) (lf 16443580645)) (node (lf 1148555360443678942) (lf 127554758180906) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 110512261111941) (lf 3391821) (lf 110512261111941) (lf 110512261111941)) (node (lf 4228210703) (lf 8855256897381701435422) (lf 4228210703) (lf 4228210703)) (node (lf 1695823) (lf 9298167929425630068808) (lf 1695823) (lf 1695823)) (node (lf 110016824868412175078228012) (lf 6494019603950962294798) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 8265006128515753967656) (lf 134702322458773) (lf 134702322458773)) (node (lf 729171) (lf 14966423564) (lf 729171) (lf 729171)) (node (lf 132507057856721) (lf 1098968479770247204) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1351843) (lf 878307492533633076) (lf 1351843) (lf 1351843)) (node (lf 516151) (lf 9150503889449974857772) (lf 516151) (lf 516151)) (node (lf 16980353229) (lf 846754804398145544) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933528) (lf 1071960076413943844) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8560081976655523119240) (lf 1117004865827602499) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259986953) (lf 9298023804341949300790) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 103364831576076) (lf 15638257863) (lf 15638257863)) (node (lf 3408145) (lf 104465416306736) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 129754318340146) (lf 1204363)) (node (lf 59926672416805) (lf 1135039060579942512) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 9150666024534118629430) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404873) (lf 8707628891700623392780) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 630797) (lf 3408225) (lf 630797) (lf 630797)) (node (lf 3288703017) (lf 9298077834343338311710) (lf 3288703017) (lf 3288703017)) (node (lf 44535523156041) (lf 9372062994310682837068) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368015970476) (lf 765699907515662356) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671546503) (lf 1116982328389730334) (lf 10671546503) (lf 10671546503)) (node (lf 1107989974220062870) (lf 9371873823335123632168) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023575) (lf 1004399484933111844) (lf 2023575) (lf 2023575)) (node (lf 68727329415221) (lf 1098975076840013872) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 8412526040113556504708) (lf 864791194952532022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028272) (lf 8264961099116549947444) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976446263456) (lf 7674593206973476683784) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2072701) (lf 846774597621006374) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 15973449838) (lf 11074084997)) (node (lf 97318390243469) (lf 9297915704756752678942) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 9150503900445091135552) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150634525732254580904) (lf 855787292689154060) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 647183) (lf 3178861) (lf 647183) (lf 647183)) (node (lf 3691421747) (lf 7084324435803647606824) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 9372063005305799114848) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 7010528441314304147476) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 156136825323532) (lf 1135014319756378152) (lf 156136825323532) (lf 156136825323532)) (node (lf 532521) (lf 9150395803058917769260) (lf 532521) (lf 532521)) (node (lf 761931) (lf 122608164405296) (lf 761931) (lf 761931)) (node (lf 16980549861) (lf 15839002732) (lf 16980549861) (lf 16980549861))) (node (node (lf 3288670247) (lf 900825489529700416) (lf 3288670247) (lf 3288670247)) (node (lf 1613893) (lf 9150485879449511854132) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 936852085713534984) (lf 1990819) (lf 1990819)) (node (lf 9335178535360133824700) (lf 8707664936990316838954) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (node (lf 4228259883) (lf 7527082316872943042590) (lf 4228259883) (lf 4228259883)) (node (lf 130306155323589) (lf 9372062987713613070400) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 765699907113009166) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288440841) (lf 3449251) (lf 3288440841) (lf 3288440841)) (node (lf 7852171301) (lf 9150395800859894513704) (lf 7852171301) (lf 7852171301)) (node (lf 1080987069898670284) (lf 1004380791624548364) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129722695729) (lf 104463537258516) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8191210140077751713934) (lf 1008900880973979692) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138551351550124) (lf 9150449846254446313516) (lf 138551351550124) (lf 138551351550124)) (node (lf 1810525) (lf 15838576723) (lf 1810525) (lf 1810525)) (node (lf 17114783987) (lf 7010555471708161441828) (lf 17114783987) (lf 17114783987))) (node (node (lf 97318121824421) (lf 1008916278633300040) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 9150666023434607001652) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 720657313635139596) (lf 15906676933) (lf 15906676933)) (node (lf 9408965512754617893054) (lf 7010564485504485965872) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 109962438189190) (lf 3359055) (lf 109962438189190) (lf 109962438189190)) (node (lf 7449600039) (lf 7379562407478526738462) (lf 7449600039) (lf 7449600039)) (node (lf 100949364644900102929465358) (lf 9372026963314640552008) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639757) (lf 7010555459613533536270) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 9371810772940340330536) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 680007) (lf 1004396184921784334) (lf 680007) (lf 680007)) (node (lf 1085498367919587536) (lf 103365234393126) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1351717) (lf 918833290969448500) (lf 1351717) (lf 1351717)) (node (lf 1040447) (lf 9150512896649229615148) (lf 1040447) (lf 1040447)) (node (lf 778271) (lf 846758102933078024) (lf 778271) (lf 778271)) (node (lf 136905708339416) (lf 104464611000356) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1400875) (lf 1144026468625399884) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 8855337975369133785142) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1062937482385784844) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 127555160834096) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155655) (lf 3490073) (lf 134152230699056) (lf 155655)) (node (lf 1053936882281627786) (lf 1144027568137027662) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485861384) (lf 8855355989767643299894) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642341) (lf 846766899294666764) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624254603) (lf 3539279) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 9150449838557864919070) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 8855365009061525962828) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 8781451897892126474254) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12147925125) (lf 878296495940796446) (lf 12147925125) (lf 12147925125)) (node (lf 4228309031) (lf 9298059825442386935848) (lf 4228309031) (lf 4228309031)) (node (lf 974871) (lf 14966439950) (lf 974871) (lf 974871)) (node (lf 1085497268139327664) (lf 801734202898137130) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 99517413531813) (lf 1008905279020490804) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 9298167914032467279916) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 1062937482117349384) (lf 1843297) (lf 1843297)) (node (lf 1024123) (lf 134151425392676) (lf 1024123) (lf 1024123)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 1044942878306795588) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 1144052856904466556) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 9372080996614564446262) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 7010555458514021908492) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 94567463469188) (lf 3539297) (lf 94567463469188) (lf 94567463469188)) (node (lf 106114751766697) (lf 9150593953745941037086) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843434569) (lf 9371954909019137376334) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523751535) (lf 1098966279941685268) (lf 8523751535) (lf 8523751535))) (node (node (lf 188425) (lf 774711505823563816) (lf 188425) (lf 188425)) (node (lf 8120623157) (lf 9150666016837537234984) (lf 8120623157) (lf 8120623157)) (node (lf 794713) (lf 1004396186532397094) (lf 794713) (lf 794713)) (node (lf 16712114419) (lf 104466222415934) (lf 16712114419) (lf 16712114419))) (node (node (lf 127005875314855) (lf 927841589735833654) (lf 127005875314855) (lf 127005875314855)) (node (lf 869299194305052832) (lf 7379562419573154644020) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990885) (lf 7010528434717234380808) (lf 1990885) (lf 1990885)) (node (lf 1711436585663037532) (lf 104464745218086) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 129755123646526) (lf 11074183301)) (node (lf 103915460010125) (lf 7379472335485979164702) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 9150512907644345892928) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742795) (lf 7674701295563557027852) (lf 7315742795) (lf 7315742795))) (node (node (lf 927828394254614662) (lf 3285391) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8929043885775664726162) (lf 8855211866882985787432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085573325) (lf 9372081032898448162936) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080995317913796814) (lf 846773496901402644) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10551960982613777367054) (lf 864785697394393132) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 172627486720042) (lf 7527091331768779194412) (lf 172627486720042) (lf 172627486720042)) (node (lf 1827037) (lf 1062972119552196658) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 8560036937906308562980) (lf 2023543) (lf 2023543))) (node (node (lf 57727112241161) (lf 1008911880586788928) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940561512599404548) (lf 9150503893848021368884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258149) (lf 104462731952136) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544365527102) (lf 1062952877561839658) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (node (lf 7449485351) (lf 9297969747952281223198) (lf 7449485351) (lf 7449485351)) (node (lf 130306960629901) (lf 9371864833728054919240) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930637) (lf 846766899428884494) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1225023080049508360) (lf 3391869) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 134702859460787) (lf 8855256902879259574312) (lf 134702859460787) (lf 134702859460787)) (node (lf 679955) (lf 1004396184787566604) (lf 679955) (lf 679955)) (node (lf 13577312604388730732592) (lf 134150351650836) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 123158188531870) (lf 1116999921515298860) (lf 123158188531870) (lf 123158188531870)) (node (lf 4362592287) (lf 8855337969871575646252) (lf 4362592287) (lf 4362592287)) (node (lf 761933) (lf 846753704886501384) (lf 761933) (lf 761933)) (node (lf 9372063017957968363702) (lf 846774597486788644) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 128104447402121) (lf 1135017068199903304) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893181639) (lf 9372080995515052818484) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 7010429357724455305228) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3285391) (lf 1062952877964492848) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 12617924658) (lf 1204357)) (node (lf 26941055131685) (lf 1117015860944044099) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 8855364996966898057270) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 90169349013516) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476885643) (lf 3490135) (lf 11476885643) (lf 11476885643)) (node (lf 7583703085) (lf 8265042151815214858270) (lf 7583703085) (lf 7583703085)) (node (lf 131405532684431) (lf 9150593979034708475980) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590605) (lf 1071960074937548814) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 253975) (lf 864780749256523806) (lf 253975) (lf 253975)) (node (lf 100617327796375) (lf 9150503887250951602216) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023641) (lf 122608298491966) (lf 2023641) (lf 2023641)) (node (lf 16443662515) (lf 1044928582776586282) (lf 16443662515) (lf 16443662515))) (node (node (lf 125906229469349) (lf 1080971125033140276) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200551833759) (lf 9372026947921477763116) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457315920) (lf 6493992579054663139336) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1007723) (lf 93469628776486) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 1071971073140834384) (lf 2483134469)) (node (lf 103915460059301) (lf 7084306415907579953182) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893214411) (lf 8855337980866691924032) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803273) (lf 8781442889593360089100) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828891447050372) (lf 3309923) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105564995944616) (lf 9298239963929923944478) (lf 105564995944616) (lf 105564995944616)) (node (lf 7583965263) (lf 9298276019115222040654) (lf 7583965263) (lf 7583965263)) (node (lf 69826438291535) (lf 6567779561946705330196) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671579275) (lf 864783498371137576) (lf 10671579275) (lf 10671579275)) (node (lf 8120623145) (lf 9372062974519473537064) (lf 8120623145) (lf 8120623145)) (node (lf 1843417) (lf 1062972118746890278) (lf 1843417) (lf 1843417)) (node (lf 16443662517) (lf 1540256) (lf 16443662517) (lf 16443662517))) (node (node (lf 8486322021408760414342) (lf 1080963973643681827) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115489988768) (lf 8855301945472603127860) (lf 106115489988768) (lf 106115489988768)) (node (lf 1990887) (lf 7010555456314998652936) (lf 1990887) (lf 1990887)) (node (lf 139104664527037) (lf 7010555475006696325162) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1105927) (lf 3440961) (lf 130857453863016) (lf 1105927)) (node (lf 6936768500368374268044) (lf 8855211861385427648542) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 9150593972437638709312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 104463000387596) (lf 15906726091) (lf 15906726091))) (node (node (lf 927828394254614662) (lf 3482023) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3557187621) (lf 6715425583125804515368) (lf 3557187621) (lf 3557187621)) (node (lf 132506252353743) (lf 1004392885984198664) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 96766955749396) (lf 1974385) (lf 1974385))) (node (node (lf 105014166282391) (lf 918828887084204067) (lf 105014166282391) (lf 105014166282391)) (node (lf 1414197357364789290) (lf 9297978762848117375020) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1827019) (lf 1044957721847988286) (lf 1827019) (lf 1827019)) (node (lf 8523800691) (lf 846770199440212004) (lf 8523800691) (lf 8523800691))) (node (node (lf 2751766537) (lf 1116998271643877440) (lf 2751766537) (lf 2751766537)) (node (lf 15369576645) (lf 9150512901047276126260) (lf 15369576645) (lf 15369576645)) (node (lf 7852564549) (lf 720654015100207116) (lf 7852564549) (lf 7852564549)) (node (lf 140204578889919) (lf 9002866885365735079978) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 598025) (lf 3162443) (lf 598025) (lf 598025)) (node (lf 4228210727) (lf 7527091324072197799966) (lf 4228210727) (lf 4228210727)) (node (lf 8707854109071898132620) (lf 9298086864632337252424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 8707610878401625505806) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225023082331209736) (lf 3539325) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 103915996881045) (lf 7379562412976084877352) (lf 103915996881045) (lf 103915996881045)) (node (lf 134155184308372) (lf 1071933684510777356) (lf 134155184308372) (lf 134155184308372)) (node (lf 132507192074449) (lf 801730904363253796) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 319523) (lf 819754099167117364) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 7600977387255553949740) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 720654014831771656) (lf 16980386013) (lf 16980386013)) (node (lf 8121131113) (lf 97867541135396) (lf 8121131113) (lf 8121131113))) (node (node (lf 128104984289417) (lf 1008918479804039244) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893165191) (lf 8265006136212335362102) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 738678309214519308) (lf 7449927719) (lf 7449927719)) (node (lf 3514795) (lf 8707718983484380266544) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 114361155321906) (lf 1204359)) (node (lf 59926403964965) (lf 1144037461594194016) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668971721) (lf 9150593966940080570422) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205487591464) (lf 6567806579146423091212) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 106507) (lf 3539291) (lf 106507) (lf 106507)) (node (lf 532529) (lf 7600977379558972555294) (lf 532529) (lf 532529)) (node (lf 8781650092566125265038) (lf 9298239989218691383372) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368016167116) (lf 129751902421006) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3691175943) (lf 927848736225869854) (lf 3691175943) (lf 3691175943)) (node (lf 1107989974220161190) (lf 8855364989270316662824) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826967) (lf 1826976) (lf 1826967) (lf 1826967)) (node (lf 1126035163149394098) (lf 801737501433020464) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 8412526040113757855906) (lf 1135014320561684532) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139650796011678) (lf 7084369478396991160372) (lf 139650796011678) (lf 139650796011678)) (node (lf 8302034753247350751392) (lf 6272640657369000624136) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 17114816755) (lf 8707655927592038826022) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 15570796648) (lf 4630814725)) (node (lf 130304812884139) (lf 8264898036627138740254) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893197963) (lf 7600977398250670227520) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063176) (lf 7010564465713276665868) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301723143) (lf 3228009) (lf 5301723143) (lf 5301723143)) (node (lf 131954281685160) (lf 9372080983420424912926) (lf 131954281685160) (lf 131954281685160)) (node (lf 62128917192781) (lf 9298240000213807661152) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 6567788569145960087572) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 19059671060) (lf 927848736896958504) (lf 19059671060) (lf 19059671060)) (node (lf 434217) (lf 7527082324569524437036) (lf 434217) (lf 434217)) (node (lf 16711950553) (lf 1071979318270083114) (lf 16711950553) (lf 16711950553)) (node (lf 16712114405) (lf 1044949473497514064) (lf 16712114405) (lf 16712114405))) (node (node (lf 2751782949) (lf 1116999922186387510) (lf 2751782949) (lf 2751782949)) (node (lf 1614019) (lf 7527172400960118521908) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 846774595607740424) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703804) (lf 846774597889441834) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 6715425577628246376478) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 9298239982621621616704) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 129751768203276) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288457225) (lf 3252619) (lf 3288457225) (lf 3288457225)) (node (lf 64324987412517) (lf 7600869298665473605672) (lf 64324987412517) (lf 64324987412517)) (node (lf 132506252353737) (lf 1004407179635572744) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 1098981673104474132) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8191210140627843104918) (lf 927848737165393964) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905971885) (lf 7600923344060025405484) (lf 139100905971885) (lf 139100905971885)) (node (lf 1663131) (lf 13154017348) (lf 1663131) (lf 1663131)) (node (lf 17114800375) (lf 93469494558756) (lf 17114800375) (lf 17114800375))) (node (node (lf 7046832169) (lf 1144021520621748288) (lf 7046832169) (lf 7046832169)) (node (lf 125907840311429) (lf 9150593965840568942644) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 7674485122781442850828) (lf 15638241477) (lf 15638241477)) (node (lf 1148555360443547838) (lf 9003074050948594499626) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 92368171745412) (lf 3457357) (lf 92368171745412) (lf 92368171745412)) (node (lf 7449600043) (lf 9150404802561591132190) (lf 7449600043) (lf 7449600043)) (node (lf 61028197556239) (lf 9371954905720602493000) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104396091627) (lf 846770197963816974) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 846776247694688404) (lf 8855301938875533361192) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 729159) (lf 122606285078542) (lf 729159) (lf 729159)) (node (lf 132507057856689) (lf 11007164452) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1368227) (lf 900818886352863267) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 9298077842039919706156) (lf 4228309023) (lf 4228309023)) (node (lf 794719) (lf 7010402333927667777544) (lf 794719) (lf 794719)) (node (lf 136905708437736) (lf 1098981674178215972) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1044928033423917192) (lf 1117004870861127756) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874309) (lf 9371810780636921724982) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 855771899526365196) (lf 15638257831) (lf 15638257831)) (node (lf 3440913) (lf 8560226095687728234544) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 134152364916786) (lf 1335435)) (node (lf 59926672416781) (lf 1144046257687216240) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560226109437932765320) (lf 9298239977124063477814) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404841) (lf 9002776796880513089548) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5167751181) (lf 3440993) (lf 5167751181) (lf 5167751181)) (node (lf 4362477613) (lf 8855364983772758523934) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412365) (lf 9372081008709192351820) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298226494919463764140) (lf 792721505279934484) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12282224791) (lf 1116999920575774750) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 8855446054063609479208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568620961942) (lf 1004407181514620964) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 68727597867109) (lf 11812470832) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1368103) (lf 878307492667850806) (lf 1368103) (lf 1368103)) (node (lf 106115691421873) (lf 8855256909476329340980) (lf 106115691421873) (lf 106115691421873)) (node (lf 843877) (lf 8560036922513145774088) (lf 843877) (lf 843877)) (node (lf 1711436586065756268) (lf 8560090982201348735014) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 16376103028) (lf 13221568645)) (node (lf 130304007577765) (lf 9371702681051725103134) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710733) (lf 9298077853035035983936) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052579047833768) (lf 936852085981970444) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5301854223) (lf 3195245) (lf 5301854223) (lf 5301854223)) (node (lf 92487031301390908245950482) (lf 7379472340983537303592) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510223433) (lf 9372081019704308629600) (lf 6510223433) (lf 6510223433)) (node (lf 140203773485263) (lf 8707628896098669903892) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1302559) (lf 1144021519011135528) (lf 1302559) (lf 1302559)) (node (lf 991297) (lf 9297969755648862617644) (lf 991297) (lf 991297)) (node (lf 1007709) (lf 1004407182319927344) (lf 1007709) (lf 1007709)) (node (lf 139104664461493) (lf 15973220462) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 26940786663433) (lf 900827140743299136) (lf 26940786663433) (lf 26940786663433)) (node (lf 55530505183301) (lf 9298059832039456702516) (lf 55530505183301) (lf 55530505183301)) (node (lf 8929278100447367282850) (lf 1044938476770623496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139544861982818492) (lf 9002812842170206535722) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 3288686607) (lf 7600869293167915466782) (lf 3288686607) (lf 3288686607)) (node (lf 114912724033677) (lf 9372081002112122585152) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 792721504877281294) (lf 1941613) (lf 1941613))) (node (node (lf 5435924489) (lf 3506553) (lf 5435924489) (lf 5435924489)) (node (lf 7852171285) (lf 9297969753449839362088) (lf 7852171285) (lf 7852171285)) (node (lf 1080987069898670280) (lf 666609716234977292) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722499121) (lf 107762072190996) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 123708011454623) (lf 1008913530458210348) (lf 123708011454623) (lf 123708011454623)) (node (lf 138551150149804) (lf 9298023798844391161900) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510321741) (lf 16376389748) (lf 6510321741) (lf 6510321741)) (node (lf 16577880247) (lf 8560081973902582349860) (lf 16577880247) (lf 16577880247))) (node (node (lf 92919941079177) (lf 1008916280780783688) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302198343) (lf 9298239976024551850036) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 6051198665889813790732) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 8707664940288851722288) (lf 3162371) (lf 3162371)))) (node (node (node (lf 109962438189188) (lf 3408207) (lf 109962438189188) (lf 109962438189188)) (node (lf 7449403407) (lf 7527136360068471586846) (lf 7449403407) (lf 7449403407)) (node (lf 100949364644900102929432590) (lf 9298276015816687157320) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639725) (lf 7674638246268285353998) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 172051) (lf 107212987195422) (lf 172051) (lf 172051)) (node (lf 1098981675319459988) (lf 7527172394363048755240) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 974931) (lf 1004399483456716814) (lf 974931) (lf 974931)) (node (lf 1085498367919587504) (lf 855775199403425830) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 29140078370853) (lf 918841538447507508) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 9298086849239174463532) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 765699906710355976) (lf 1843423) (lf 1843423)) (node (lf 136905574121688) (lf 107763145932836) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 368683) (lf 1008919579315667022) (lf 368683) (lf 368683)) (node (lf 57730333745161) (lf 9150485880549023481910) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 10738565132) (lf 15503777959) (lf 15503777959)) (node (lf 3375385) (lf 8781713125362212110384) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 855787295239290930) (lf 77978150488493595035746308)) (node (lf 1053936882281627786) (lf 1080987068958376032) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614661) (lf 9150503894947532996662) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 7010501415318493364236) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403045515) (lf 3359063) (lf 10403045515) (lf 10403045515)) (node (lf 3288703017) (lf 9298023791147809767454) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717255) (lf 9150512914241415659596) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091597) (lf 855787292823371790) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 98966046916740) (lf 810737553727979550) (lf 98966046916740) (lf 98966046916740)) (node (lf 3691307031) (lf 9371846801737359360040) (lf 3691307031) (lf 3691307031)) (node (lf 103367511432038938879508502) (lf 122606553661476) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679219) (lf 103365502828586) (lf 7852679219) (lf 7852679219))) (node (node (lf 95119098552453) (lf 1008913530995081268) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691372703) (lf 9371954890327439704108) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944728738600517712) (lf 1098966279136378888) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523833459) (lf 6494019617145101828134) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 872488965) (lf 3309861) (lf 13154877508) (lf 872488965)) (node (lf 103915728511147) (lf 6346436652957855711262) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302231115) (lf 7527172407557188288576) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 7674638245168773726220) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112159649513604) (lf 3162467) (lf 112159649513604) (lf 112159649513604)) (node (lf 132503030833321) (lf 9298167906335885885470) (lf 132503030833321) (lf 132503030833321)) (node (lf 5436465225) (lf 9150666037728258162766) (lf 5436465225) (lf 5436465225)) (node (lf 7584211023) (lf 10738630676) (lf 7584211023) (lf 7584211023))) (node (node (lf 172041) (lf 878296496611885096) (lf 172041) (lf 172041)) (node (lf 532535) (lf 9298239969427482083368) (lf 532535) (lf 532535)) (node (lf 8120901705) (lf 1004399485067329574) (lf 8120901705) (lf 8120901705)) (node (lf 136905641320629) (lf 107764757299268) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 819747502366670982) (lf 927848737836482614) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115624304816) (lf 7527136372163099492404) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876163) (lf 7674611221371986198536) (lf 1876163) (lf 1876163)) (node (lf 139105067245805) (lf 8781713119864653971494) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 130854635290686) (lf 13221666949)) (node (lf 130304812884133) (lf 7527046288075924013086) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827885064449117683724) (lf 9298086860234290741312) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742763) (lf 8560145011103226118156) (lf 7315742763) (lf 7315742763))) (node (node (lf 113259295359110) (lf 3375473) (lf 113259295359110) (lf 113259295359110)) (node (lf 1089970077883973778) (lf 9150359772062875484200) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 132505178595533) (lf 630578720192692232) (lf 132505178595533) (lf 132505178595533)) (node (lf 1144046262788374734) (lf 7010555462912068419604) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 88521357615247) (lf 878307491996762156) (lf 88521357615247) (lf 88521357615247)) (node (lf 172631513350194) (lf 8264961094718503436332) (lf 172631513350194) (lf 172631513350194)) (node (lf 1810635) (lf 130856850522222) (lf 1810635) (lf 1810635)) (node (lf 8523817079) (lf 91270471270436) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288670245) (lf 1008913531800387648) (lf 3288670245) (lf 3288670245)) (node (lf 13758963909) (lf 9298077846437966217268) (lf 13758963909) (lf 13758963909)) (node (lf 7852630117) (lf 114358336749576) (lf 7852630117) (lf 7852630117)) (node (lf 14093884494345342271550) (lf 1071960076816597034) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 73735) (lf 3424585) (lf 73735) (lf 73735)) (node (lf 4228259855) (lf 9371756724247253647390) (lf 4228259855) (lf 4228259855)) (node (lf 8707854109071898132676) (lf 8265069196502723313736) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930605) (lf 90169483231246) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035389090457404407816) (lf 3416479) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 99517816152213) (lf 9150404808059149271080) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443285653) (lf 1004399483322499084) (lf 16443285653) (lf 16443285653)) (node (lf 132507192107241) (lf 747687708834709540) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 123158188531870) (lf 1135001675037114412) (lf 123158188531870) (lf 123158188531870)) (node (lf 8523358271) (lf 9150485875051465343020) (lf 8523358271) (lf 8523358271)) (node (lf 1024093) (lf 7674476113383164837896) (lf 1024093) (lf 1024093)) (node (lf 2039929) (lf 7010564478907416199204) (lf 2039929) (lf 2039929))) (node (node (lf 97318121808009) (lf 1135017070347386952) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503794375) (lf 7379562420672666271798) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 8707529812508821061644) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 1071960077219250224) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 8560145031993947045938) (lf 1335429)) (node (lf 26941055131661) (lf 1117015865977405536) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 9150512902146787754038) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487820840) (lf 8781397853597086302220) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624500363) (lf 3359067) (lf 13624500363) (lf 13624500363)) (node (lf 4362477609) (lf 8855337962174994251806) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092566125297862) (lf 9298167931624653324364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590573) (lf 12617629710) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 188423) (lf 878307491057238046) (lf 188423) (lf 188423)) (node (lf 105015642742935) (lf 9298077839840896450600) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777815) (lf 129757338665068) (lf 1777815) (lf 1777815)) (node (lf 16846348531) (lf 1062942981286101034) (lf 16846348531) (lf 16846348531))) (node (node (lf 99517413499013) (lf 1116991674574110772) (lf 99517413499013) (lf 99517413499013)) (node (lf 105565935550622) (lf 9298276000423524368428) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709890896033) (lf 846766899026231304) (lf 123709890896033) (lf 123709890896033)) (node (lf 17114833147) (lf 846773498109362214) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 13960183888) (lf 4630618117)) (node (lf 95119232770189) (lf 7379454321087469649950) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 9150485886046581620800) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803241) (lf 9002803818478277361676) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112161729912964) (lf 3342691) (lf 112161729912964) (lf 112161729912964)) (node (lf 1080969475564863656) (lf 9372026940224896368670) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53331750395977) (lf 9372062995410194464846) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735119) (lf 846766899831537684) (lf 8523735119) (lf 8523735119))) (node (node (lf 86871821664394) (lf 878307491728326696) (lf 86871821664394) (lf 86871821664394)) (node (lf 991287) (lf 9372080988917983051816) (lf 991287) (lf 991287)) (node (lf 1777865) (lf 792726998475997226) (lf 1777865) (lf 1777865)) (node (lf 139104933028069) (lf 1062953976402378814) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1035927981061849222) (lf 1080963977066709046) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1597507) (lf 9150449850652492824628) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 7674638242969750470664) (lf 1892547) (lf 1892547)) (node (lf 139104664395965) (lf 8707655929791062081578) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 130857722298476) (lf 2617319431)) (node (lf 8707709976289488486564) (lf 9150359766565317345310) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 9298167925027583557696) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 114358605185036) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739465) (lf 3506545) (lf 1006739465) (lf 1006739465)) (node (lf 3557187605) (lf 7084360464600666636328) (lf 3557187605) (lf 3557187605)) (node (lf 123709085556937) (lf 1004399483054063624) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 8707664924895688933396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 105014166282383) (lf 918828892922937388) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138605) (lf 9371765739143089799212) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056415) (lf 1062972120357503038) (lf 2056415) (lf 2056415)) (node (lf 8523800679) (lf 7010528450110397169700) (lf 8523800679) (lf 8523800679))) (node (node (lf 7046766629) (lf 1116999922857476160) (lf 7046766629) (lf 7046766629)) (node (lf 13490495621) (lf 9298086853637220974644) (lf 13490495621) (lf 13490495621)) (node (lf 6778560549) (lf 6124958620587021942796) (lf 6778560549) (lf 6778560549)) (node (lf 140204578824383) (lf 104465013653546) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4899282953) (lf 3342667) (lf 4899282953) (lf 4899282953)) (node (lf 2886000655) (lf 7600878300367170224158) (lf 2886000655) (lf 2886000655)) (node (lf 8707854107422429315212) (lf 9371873840927309676616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630630956) (lf 8781397854696597929998) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3422724115) (lf 3359103) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460773) (lf 7527136365566029725736) (lf 134702859460773) (lf 134702859460773)) (node (lf 134154915709076) (lf 1071979316256817164) (lf 134154915709076) (lf 134154915709076)) (node (lf 132507192074417) (lf 855774099891798052) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 352291) (lf 878301994975412276) (lf 352291) (lf 352291)) (node (lf 8523358271) (lf 8265060173910305767468) (lf 8523358271) (lf 8523358271)) (node (lf 1810637) (lf 6272532570977943535624) (lf 1810637) (lf 1810637)) (node (lf 13872496543863466164312) (lf 936852087592583204) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 792726454291169416) (lf 1080976073842098252) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8486430125394151096454) (lf 8855301946572114755638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 765699906978791436) (lf 16040927463) (lf 16040927463)) (node (lf 3358983) (lf 8781505959779352690736) (lf 3358983) (lf 3358983))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 127555295051826) (lf 1335431)) (node (lf 59926403964941) (lf 1144037463741677664) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035209) (lf 9298167919530025418806) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205353373736) (lf 846770197829599244) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 106501) (lf 3318163) (lf 106501) (lf 106501)) (node (lf 7583834161) (lf 8855355976573503766558) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092016033906830) (lf 9372026965513663807564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167084) (lf 130851414065166) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671546515) (lf 1008913529518686238) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220161174) (lf 9150512894450206359592) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023623) (lf 1004393987374891044) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 103365905481776) (lf 2007157) (lf 2007157))) (node (node (lf 8412490009117514285188) (lf 1144013272338382900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 7527091336166825705524) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764448) (lf 6494001586253917896712) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17114816747) (lf 8781442903887011250214) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 1071986466303623276) (lf 9463472261)) (node (lf 130303739125901) (lf 8855193846986918133790) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634004080183119200394) (lf 8265060184905422045248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063144) (lf 8707664920497642422284) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 253967) (lf 3309929) (lf 253967) (lf 253967)) (node (lf 1080969475564863656) (lf 6641602578033813061672) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510223437) (lf 9372026976508780085344) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735783) (lf 6494019607249497178132) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 19059671052) (lf 1008913530189774888) (lf 19059671052) (lf 19059671052)) (node (lf 8120606761) (lf 7600869300864496861228) (lf 8120606761) (lf 8120606761)) (node (lf 16711885001) (lf 14966669354) (lf 16711885001) (lf 16711885001)) (node (lf 136905641205941) (lf 13959954512) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 22542605918217) (lf 1135014320695902262) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 8265042163909842763828) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 97865662087176) (lf 1925283) (lf 1925283)) (node (lf 1139548161054572732) (lf 7010564482205951082538) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488437388) (lf 7084360459103108497438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 9372026958916594040896) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 130851279847436) (lf 16846250155) (lf 16846250155))) (node (node (lf 5435940873) (lf 3408249) (lf 5435940873) (lf 5435940873)) (node (lf 64324987412501) (lf 8264952085320225423400) (lf 64324987412501) (lf 64324987412501)) (node (lf 1008921229322191048) (lf 1044957718224109576) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856913457) (lf 12617678868) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8191210140627843104910) (lf 1008900880973791267) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105565801316524) (lf 8265006130714777223212) (lf 105565801316524) (lf 105565801316524)) (node (lf 2056347) (lf 1071984262045827155) (lf 2056347) (lf 2056347)) (node (lf 16712130791) (lf 6567833613938326896676) (lf 16712130791) (lf 16712130791))) (node (node (lf 57727649128457) (lf 918844288233209928) (lf 57727649128457) (lf 57727649128457)) (node (lf 15369543813) (lf 9298167918430513791028) (lf 15369543813) (lf 15369543813)) (node (lf 15638241445) (lf 8781289767206029213708) (lf 15638241445) (lf 15638241445)) (node (lf 1148555359906676926) (lf 129753781469226) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 109960357789828) (lf 3490125) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449436175) (lf 9297978755151535980574) (lf 7449436175) (lf 7449436175)) (node (lf 100949364644900102929465414) (lf 9150666034429723279432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873101) (lf 93468018163726) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574692) (lf 9150449844055423057960) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 974937) (lf 1004392886386851854) (lf 974937) (lf 974937)) (node (lf 132507057660081) (lf 765703206855852070) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1400995) (lf 900818892459933748) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 9371864818334892130348) (lf 8523341879) (lf 8523341879)) (node (lf 778319) (lf 7674485120582419595272) (lf 778319) (lf 778319)) (node (lf 136905708437720) (lf 12617809956) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1044931881915957384) (lf 1135019267223158860) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535120437257) (lf 7600959378354602573878) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 936836692819181580) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 8781587024572645507120) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597579) (lf 3178789) (lf 1062953978281427006) (lf 1597579)) (node (lf 59926403915789) (lf 1144046259834699888) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 9372026953419035902006) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 93467883945996) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5167751181) (lf 3473761) (lf 5167751181) (lf 5167751181)) (node (lf 7583703085) (lf 9150512888952648220702) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434573) (lf 8855446074954330406990) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007367613317292) (lf 801728704534691860) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12282159239) (lf 1134996726899245086) (lf 12282159239) (lf 12282159239)) (node (lf 4362526773) (lf 9150593959243499175976) (lf 4362526773) (lf 4362526773)) (node (lf 1777753) (lf 1044957720103157796) (lf 1777753) (lf 1777753)) (node (lf 68727597867061) (lf 103366039699506) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3691323431) (lf 900819991971561526) (lf 3691323431) (lf 3691323431)) (node (lf 106115691421857) (lf 9150404814656219037748) (lf 106115691421857) (lf 106115691421857)) (node (lf 106994141370981130044981282) (lf 91268592222216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1711436586065756252) (lf 855787294433984550) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 114361960628286) (lf 10000375941)) (node (lf 103915728511117) (lf 6641602572536254922782) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162629) (lf 9371864829330008408128) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052578913616040) (lf 1044938477039058956) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113810124955787) (lf 3244397) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602945179827) (lf 7527046293573482151976) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965257) (lf 9298276037806919712880) (lf 7583965257) (lf 7583965257)) (node (lf 140203773452495) (lf 9002776801278559600660) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1288081172555022350) (lf 810742501865848876) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 991273) (lf 9371756731943835041836) (lf 991273) (lf 991273)) (node (lf 680011) (lf 1044957720908464176) (lf 680011) (lf 680011)) (node (lf 16980549813) (lf 16375873652) (lf 16980549813) (lf 16980549813))) (node (node (lf 57727649128487) (lf 918841539252813888) (lf 57727649128487) (lf 57727649128487)) (node (lf 42336097181701) (lf 9371846808334429126708) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315726437) (lf 1098981672299167752) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 97867943788586) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 7449485355) (lf 8264952079822667284510) (lf 7449485355) (lf 7449485355)) (node (lf 130306155323533) (lf 8855355999663247949896) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930667) (lf 103364831592462) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5436219405) (lf 3187075) (lf 5436219405) (lf 5436219405)) (node (lf 64324987297813) (lf 9371756729744811786280) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080987069898653896) (lf 122606285062156) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 111225344864161882050265136) (lf 9003074038853966594068) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12886220958) (lf 1116987273641295907) (lf 12886220958) (lf 12886220958)) (node (lf 1135012671898681516) (lf 9371810775139363586092) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8389402717) (lf 5239505895649074839560) (lf 8389402717) (lf 8389402717)) (node (lf 17114783975) (lf 8707655926492527198244) (lf 17114783975) (lf 17114783975))) (node (node (lf 128104447402149) (lf 1080973874818842696) (lf 128104447402149) (lf 128104447402149)) (node (lf 4899528711) (lf 9372026952319524274228) (lf 4899528711) (lf 4899528711)) (node (lf 16443547845) (lf 6272559594774731063308) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 9002812845468741419056) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597722763) (lf 3440975) (lf 9597722763) (lf 9597722763)) (node (lf 7449600015) (lf 7600923336363444011038) (lf 7449600015) (lf 7449600015)) (node (lf 131405666967755) (lf 9372062992111659581512) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307900154029) (lf 8707655914397899292686) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 172037) (lf 107215269134371) (lf 172037) (lf 172037)) (node (lf 1499191) (lf 7600959370658021179432) (lf 1499191) (lf 1499191)) (node (lf 679959) (lf 122608164126734) (lf 679959) (lf 679959)) (node (lf 8892402629997261095088) (lf 1062940782262845478) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88255274414894044227608610) (lf 927848737702264884) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309023) (lf 9371873825534146887724) (lf 4228309023) (lf 4228309023)) (node (lf 1827023) (lf 792721504474628104) (lf 1827023) (lf 1827023)) (node (lf 2056315) (lf 114360215797796) (lf 2056315) (lf 2056315))) (node (node (lf 876587) (lf 1117005970372755534) (lf 876587) (lf 876587)) (node (lf 99135164195684672269221896) (lf 9298059833138968330294) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 6272631652368769122316) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408153) (lf 9003074054247129382960) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1106053) (lf 3391773) (lf 1062952878098710578) (lf 1106053)) (node (lf 128654337392778) (lf 1117015860944044067) (lf 128654337392778) (lf 128654337392778)) (node (lf 128106595147973) (lf 9298077847537477845046) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 8707601870102859120652) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3424599) (lf 11476787339) (lf 11476787339)) (node (lf 4362477613) (lf 9371810767442782191646) (lf 4362477613) (lf 4362477613)) (node (lf 113813078204559) (lf 9298086866831360507980) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091565) (lf 936852086116188174) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1237015) (lf 819744752982736926) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 8265060171711282511912) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827033) (lf 122606956314666) (lf 1827033) (lf 1827033)) (node (lf 16577896691) (lf 855777398426681386) (lf 16577896691) (lf 16577896691))) (node (node (lf 125905692598437) (lf 1080962877555081268) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200686117047) (lf 9150666019036560490540) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738600517712) (lf 10738532360) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523833451) (lf 6567806593440074252326) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 1044949475376562256) (lf 2483101701)) (node (lf 97318390292621) (lf 6641584558137745408030) (lf 97318390292621) (lf 97318390292621)) (node (lf 7181295691) (lf 7600959383852160712768) (lf 7181295691) (lf 7181295691)) (node (lf 136904835899593) (lf 8560081960708442816524) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828891447050372) (lf 3195235) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132504104607917) (lf 9371954882630858309662) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192783) (lf 9298239990318203011150) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438324303) (lf 6272631656766815633428) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1261056275651919880) (lf 810740302842593320) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8120705079) (lf 9372026945722454507560) (lf 8120705079) (lf 8120705079)) (node (lf 729161) (lf 122608164323366) (lf 729161) (lf 729161)) (node (lf 16980549875) (lf 129754989854828) (lf 16980549875) (lf 16980549875))) (node (node (lf 1035927981128999074) (lf 1008906383028650038) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115624304800) (lf 7600923348458071916596) (lf 106115624304800) (lf 106115624304800)) (node (lf 1876131) (lf 93467615510536) (lf 1876131) (lf 1876131)) (node (lf 139105067245757) (lf 6567833617236861780010) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 134153170223166) (lf 13221798021)) (node (lf 130303739076749) (lf 7600833264370896437278) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 9371873836529263165504) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 8707718963693170966540) (lf 16040960235) (lf 16040960235))) (node (node (lf 113260302033034) (lf 3441009) (lf 113260302033034) (lf 113260302033034)) (node (lf 1089971177395601554) (lf 9297933724652820332584) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573321) (lf 1004379691844468744) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144046262788341966) (lf 8707655917696434176020) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 105014166282395) (lf 900814494413422636) (lf 105014166282395) (lf 105014166282395)) (node (lf 172631513350186) (lf 8855256905078282829868) (lf 172631513350186) (lf 172631513350186)) (node (lf 2056413) (lf 1540179) (lf 2056413) (lf 2056413)) (node (lf 8121147495) (lf 6494019616045590200356) (lf 8121147495) (lf 8121147495))) (node (node (lf 26940786647049) (lf 1080969474624847936) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840344261) (lf 9371864822732938641460) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 129751499767816) (lf 7315693637) (lf 7315693637)) (node (lf 115457101795695841518534718) (lf 12617859114) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 73733) (lf 3457353) (lf 73733) (lf 73733)) (node (lf 7449600049) (lf 7084369466302363254814) (lf 7449600049) (lf 7449600049)) (node (lf 8117504253868195217548) (lf 8855365006862502707272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722466349) (lf 6494001589552452780046) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1225023082331226124) (lf 3441021) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 134702322573477) (lf 9297978760649094119464) (lf 134702322573477) (lf 134702322573477)) (node (lf 134155184308420) (lf 1004407179904008204) (lf 134155184308420) (lf 134155184308420)) (node (lf 132507192107217) (lf 765702107344224292) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15033958561) (lf 1135014320024813612) (lf 15033958561) (lf 15033958561)) (node (lf 35738356211743) (lf 9298059827641410191404) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843421) (lf 8707493781512778776584) (lf 1843421) (lf 1843421)) (node (lf 8121147509) (lf 8707664933691781955620) (lf 8121147509) (lf 8121147509))) (node (node (lf 128104984289445) (lf 1144024269602144328) (lf 128104984289445) (lf 128104984289445)) (node (lf 13490512007) (lf 7527136373262611120182) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 9002677717688710758412) (lf 7449944167) (lf 7449944167)) (node (lf 3326211) (lf 12617908272) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 8707718984583891894322) (lf 1597573)) (node (lf 59926672416811) (lf 1135030262339436640) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906181) (lf 9298086854736732602422) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807456308923179341512744) (lf 91268860657676) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 401449) (lf 9150485867354883948574) (lf 401449) (lf 401449)) (node (lf 8191291231262545068174) (lf 9371954907919625748556) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307497500845) (lf 8781587005880947834894) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 450583) (lf 900827138461597726) (lf 450583) (lf 450583)) (node (lf 135802505322663) (lf 9371864816135868874792) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827015) (lf 130856850292846) (lf 1827015) (lf 1827015)) (node (lf 16577880243) (lf 1098971778305130538) (lf 16577880243) (lf 16577880243))) (node (node (lf 125906229502117) (lf 1116999922052169780) (lf 125906229502117) (lf 125906229502117)) (node (lf 139650863194294) (lf 9372062976718496792620) (lf 139650863194294) (lf 139650863194294)) (node (lf 123709622460577) (lf 8560027915313891016712) (lf 123709622460577) (lf 123709622460577)) (node (lf 16980599027) (lf 7010555472807673069606) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2483200005) (lf 3457325) (lf 1062977068025610344) (lf 2483200005)) (node (lf 130303739125925) (lf 7527028273677414498334) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 9298059838636526469184) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 96766418878476) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 131953275011240) (lf 9298275992726942973982) (lf 131953275011240) (lf 131953275011240)) (node (lf 62127843418185) (lf 9372081009808703979598) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361578709332567834702) (lf 9002749779680795328532) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 19059081228) (lf 900827139132686376) (lf 19059081228) (lf 19059081228)) (node (lf 532533) (lf 6715425585324827770924) (lf 532533) (lf 532533)) (node (lf 2040025) (lf 1004399485335765034) (lf 2040025) (lf 2040025)) (node (lf 16980582645) (lf 12751994942) (lf 16980582645) (lf 16980582645))) (node (node (lf 1384489) (lf 1080963973643788342) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 9298023803242437673012) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 8560081958509419560968) (lf 1892515) (lf 1892515)) (node (lf 139104127525053) (lf 9002803834970951778346) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 79187223900077411688054791) (lf 3506497) (lf 134156257230956) (lf 79187223900077411688054791)) (node (lf 8707655931444491223180) (lf 9297933719155262193694) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 9371954901322555981888) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846282987) (lf 8707908114877520871436) (lf 16846282987) (lf 16846282987))) (node (node (lf 3288457229) (lf 3178869) (lf 3288457229) (lf 3288457229)) (node (lf 7852171315) (lf 7379508369780556333096) (lf 7852171315) (lf 7852171315)) (node (lf 132505178579145) (lf 103363220496392) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946257) (lf 9002812830075578630164) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 105014032031887) (lf 918828887084392492) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472885) (lf 7379562415175108132908) (lf 139101174472885) (lf 139101174472885)) (node (lf 1826971) (lf 1071979319612260414) (lf 1826971) (lf 1826971)) (node (lf 8523800631) (lf 8707628904894762926116) (lf 8523800631) (lf 8523800631))) (node (node (lf 57727112224777) (lf 1135012670153392192) (lf 57727112224777) (lf 57727112224777)) (node (lf 15369609413) (lf 9371873829932193398836) (lf 15369609413) (lf 15369609413)) (node (lf 15906709733) (lf 6493893502061884063756) (lf 15906709733) (lf 15906709733)) (node (lf 140204310388927) (lf 114360618450986) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 110512261111943) (lf 3375437) (lf 110512261111943) (lf 110512261111943)) (node (lf 7449436199) (lf 8264961087021922041886) (lf 7449436199) (lf 7449436199)) (node (lf 8707854109071898083468) (lf 9150593976835685220424) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016382146554406048989228) (lf 91268994875406) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 7600923341861002149928) (lf 134702859460757) (lf 134702859460757)) (node (lf 134155184144532) (lf 9395920908) (lf 134155184144532) (lf 134155184144532)) (node (lf 132507191877809) (lf 1062939682751217700) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 417827) (lf 864790095440904244) (lf 417827) (lf 417827)) (node (lf 69823350956063) (lf 8855355984270085161004) (lf 69823350956063) (lf 69823350956063)) (node (lf 2072797) (lf 6493893499862860808200) (lf 2072797) (lf 2072797)) (node (lf 136905775554793) (lf 1062952877159186468) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1044931881915957412) (lf 1117004865827602467) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1646665) (lf 9150449851752004452406) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 792721504743063564) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 9002866888664269963312) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 9003074055346641010738) (lf 1597575)) (node (lf 26941055082509) (lf 1117024662070427760) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769540) (lf 9371954895824997842998) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803303) (lf 7010528436916257636364) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 368653) (lf 3375457) (lf 368653) (lf 368653)) (node (lf 925745) (lf 9150503881753393463326) (lf 925745) (lf 925745)) (node (lf 1712209) (lf 9298276018015710412876) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 738678309751390228) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12282159251) (lf 1080971123556745246) (lf 12282159251) (lf 12282159251)) (node (lf 1107986125593821334) (lf 9298086847040151207976) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1630359) (lf 1004396186398179364) (lf 1630359) (lf 1630359)) (node (lf 68727597867123) (lf 1062946279820984368) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 8412526037914533249156) (lf 1144021519816441908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592305) (lf 7600878312461798129716) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714698912) (lf 7010510420318724866056) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1144052860663513322) (lf 96768163708966) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 15839232108) (lf 10000343173)) (node (lf 103915728511141) (lf 9150341752166807830558) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 8855355995265201438784) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 97865930522636) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5301854223) (lf 3342697) (lf 5301854223) (lf 5301854223)) (node (lf 1466419) (lf 6715389554328785485864) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 9298276029010826690656) (lf 7583965261) (lf 7583965261)) (node (lf 132507192058063) (lf 6567806583544469602324) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 156136825323532) (lf 1134999476013858856) (lf 156136825323532) (lf 156136825323532)) (node (lf 991285) (lf 8264952087519248678956) (lf 991285) (lf 991285)) (node (lf 761939) (lf 1004400585250062384) (lf 761939) (lf 761939)) (node (lf 16712114357) (lf 15570567272) (lf 16712114357) (lf 16712114357))) (node (node (lf 57727112241189) (lf 1144021519950659638) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 8855337974269622157364) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 882808890184990728) (lf 1990851) (lf 1990851)) (node (lf 1139548160517701820) (lf 8560090984400371990570) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 3288686631) (lf 7379508364282998194206) (lf 3288686631) (lf 3288686631)) (node (lf 121510062301381) (lf 9298276011418640646208) (lf 121510062301381) (lf 121510062301381)) (node (lf 15772246187) (lf 134149814779916) (lf 15772246187) (lf 15772246187))) (node (node (lf 5436219407) (lf 3424633) (lf 5436219407) (lf 5436219407)) (node (lf 3557072917) (lf 8855247895680004816936) (lf 3557072917) (lf 3557072917)) (node (lf 1080978823360118984) (lf 1071979315988381704) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129722695761) (lf 8707718968091217477652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8191210140627843072142) (lf 1008900885470511148) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 138551351550132) (lf 8855301941074556616748) (lf 138551351550132) (lf 138551351550132)) (node (lf 1126021967398912154) (lf 1071986468652433516) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 16712130743) (lf 846773497975144484) (lf 16712130743) (lf 16712130743))) (node (node (lf 7046766601) (lf 927851487487967304) (lf 7046766601) (lf 7046766601)) (node (lf 8412634141899923931268) (lf 9371954894725486215220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 78074720927756) (lf 16443613413) (lf 16443613413)) (node (lf 1148553160883421374) (lf 134151828045866) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 900812293645844612) (lf 3539277) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4228177935) (lf 9371765731446508404766) (lf 4228177935) (lf 4228177935)) (node (lf 100948774286038799349235726) (lf 9298239987019668127816) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 846773496498749454) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013756563) (lf 3506559) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675319574676) (lf 9298023796645367906344) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 729111) (lf 1004393985898496014) (lf 729111) (lf 729111)) (node (lf 132506789224625) (lf 792724804620124198) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1466531) (lf 900818886352986164) (lf 1466531) (lf 1466531)) (node (lf 516127) (lf 8855364991469339918380) (lf 516127) (lf 516127)) (node (lf 1040479) (lf 78074452492296) (lf 1040479) (lf 1040479)) (node (lf 1121531563521933528) (lf 8707718976887310499876) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1044931881915941000) (lf 1135019269370642508) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729259970569) (lf 8265042165009354391606) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1044923083876270092) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 114361021104176) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335443) (lf 3195173) (lf 12752224318) (lf 1335443)) (node (lf 11068262641749675245580) (lf 1135043458626453624) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8560262142083443769480) (lf 9298276005921082507318) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 6567833600744187363340) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112711552835723) (lf 3490145) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703081) (lf 9298086841542593069086) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 9150593980134220103758) (lf 5436465229) (lf 5436465229)) (node (lf 1957999) (lf 103364831641620) (lf 1957999) (lf 1957999))) (node (node (lf 819742003734659206) (lf 1135014319085289502) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691421737) (lf 9298167911833444024360) (lf 3691421737) (lf 3691421737)) (node (lf 6510288969) (lf 1062972118612672548) (lf 6510288969) (lf 6510288969)) (node (lf 13724918087124272316468) (lf 855781796473192498) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 88859811120682653817520134) (lf 900827140072210486) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691323553) (lf 9297978767246163886132) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892581) (lf 6494019600652427411464) (lf 1892581) (lf 1892581)) (node (lf 1711436586065690716) (lf 1071960076548161574) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 127556100358206) (lf 11074117765)) (node (lf 130304812916909) (lf 6715389548831227346974) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162573) (lf 8265069192104676802624) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 1062952875548573708) (lf 1925227) (lf 1925227))) (node (node (lf 113810124955783) (lf 3342701) (lf 113810124955783) (lf 113810124955783)) (node (lf 819754100241744018) (lf 7600833269868454576168) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 7584096337) (lf 9372063014101892137072) (lf 7584096337) (lf 7584096337)) (node (lf 9372026984762366017742) (lf 93468420816916) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1288081174635470870) (lf 819749701120606252) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 11511308769138041061416) (lf 7084369473998944649260) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1007691) (lf 1071979318672736304) (lf 1007691) (lf 1007691)) (node (lf 16443547829) (lf 6494001601647080685604) (lf 16443547829) (lf 16443547829))) (node (node (lf 2751782921) (lf 927847087293972544) (lf 2751782921) (lf 2751782921)) (node (lf 97926681079912863791333380) (lf 8265060178308352278580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 12617580552) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529118) (lf 855787294702420010) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 11208417415) (lf 11208417415)) (node (lf 4228259879) (lf 8855247890182446678046) (lf 4228259879) (lf 4228259879)) (node (lf 130306960629957) (lf 9150503904843137646664) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 936836692953399310) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5436219401) (lf 3219847) (lf 5436219401) (lf 5436219401)) (node (lf 103915996995749) (lf 7084369471799921393704) (lf 103915996995749) (lf 103915996995749)) (node (lf 680003) (lf 1004392886252634124) (lf 680003) (lf 680003)) (node (lf 13577312605488510795824) (lf 129752305074196) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 15033704606) (lf 1116987276527599660) (lf 15033704606) (lf 15033704606)) (node (lf 1564735) (lf 7600959372857044434988) (lf 1564735) (lf 1564735)) (node (lf 794717) (lf 720652915320127496) (lf 794717) (lf 794717)) (node (lf 17114783927) (lf 9002803831672416895012) (lf 17114783927) (lf 17114783927))) (node (node (lf 97318121824393) (lf 1117002669690388552) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302181895) (lf 9298276004821570879540) (lf 5302181895) (lf 5302181895)) (node (lf 16443547813) (lf 6493920523659648335884) (lf 16443547813) (lf 16443547813)) (node (lf 3227907) (lf 97868346441776) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10403029131) (lf 3457359) (lf 10403029131) (lf 10403029131)) (node (lf 11142328842870677880846) (lf 8265006123018195828766) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 131405666967751) (lf 9372081006510169096264) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091621) (lf 8781442890692871716878) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 434197) (lf 756694358199435294) (lf 434197) (lf 434197)) (node (lf 4228309043) (lf 8265042157312772997160) (lf 4228309043) (lf 4228309043)) (node (lf 974919) (lf 1004407180038225934) (lf 974919) (lf 974919)) (node (lf 1085498367919390896) (lf 11141382182) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88255274378863047984037892) (lf 1008905279020367907) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 8855446056262632734764) (lf 8523341879) (lf 8523341879)) (node (lf 2089183) (lf 103364831543304) (lf 2089183) (lf 2089183)) (node (lf 8523849851) (lf 9003074047650059616292) (lf 8523849851) (lf 8523849851))) (node (node (lf 94569476931722) (lf 1135020366734786638) (lf 94569476931722) (lf 94569476931722)) (node (lf 99135754527523827993837576) (lf 9371846809433940754486) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1908841) (lf 6493992581253686394892) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 129754184122416) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p40575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xae480251c1a32e3caa8dfc7d1237b1ac435a85baa36b15dc8da51bb91de225a8b6c57722d946e62c08385236f046c0a951b58b12225c477916d902223b48b6518d8aee46328ccc7150e5e2b1c39b9199156946ce3978ac6a36315ec8c951af913e228442751ad902204fa8d5c5350c561de28d4c897234f23bc47651a58c561c0a8d1c5710d0a1eda8d0c5770e9e0da43e0519f8aee1d3c1c087c0a33b0e0c09f519b8aba1e7447188e5113246528ccc5650efe03fc8bdc13322f620328cbc72f0e6e0d6a8cac5230b11464e29791918ace16528c7c6a30f8546362ae914b22e6238c27a88e5113216228c5c7570e4614bc1c387790fa61f5c2f6855522c546263c191878af2044415c8373068a20f44728813027d45ae2bd916aa30b0a541cc518387c6107a8c0d08b0f3945fe47288e2a2fb15e41b1813ea2f72284474879ca2f302640358d5ea2ef02643318df8a2eb239443151738aee1dfc8a587c122e3238c8b7c8e511e145b609f85030f8145ae2999154a2d317b43e851678f3a1624845d08b11c545963a9857f0c2e16ec3ca86b10fa1458e39986130b75458638a879ca2bf1c8439685baa2bb228440c515b8eae1dd28acd08d0265455e4728806a2ab15ac2ca51538a321dd28a8c06301d1236e44f88a111b5453e4778846a29b15fc3a987d2a2971dfc3ce514986ce451e09991459022450e47788048d3b15ec34e51418ea644fe39b913d8a5e1dd289dc3db07f944e6095815282ff00cc0bf51378ada0f142745135886641fa899c081216144c62fd85f90a3544be32986c0a25b1d7c3e9512b8b6a16a402a81a8a25300f405548039142200a893c081014544962e78634a247174c2078638a243173c34b420582ea02041188204a23f19340408235040943a62f990e8a23b1eac2eb869aa23743fc12551198bee1b02056c08b0aad02a605480090159445e29a851aa18317dc32990c1035944563268200a21b05dc88651138bba1d02888c5f303c2436202cc0c100b2146a433c5090a16219a887c5ed0d81443607982e92165442e2b384eaa2131d5c883c5350c621dda882c0870405440e1d784410785217644a885ca20320a440e50ff88aa118c2ab50fd87ca107a87dc0f321f300f408250f7844e02040ff50f58c8a19c2879c22704090f061d783c0a1e305dc2d485b1035a004c16350ef82ee004400c81ad0b560b1a876c52d0a351dee2e886368ee71dcc285877a9167234c45950eb8c8e1a52874c05b0359439e2b887b4a1cb0e1c36050e38b621b023edc7db0009438632a8556a1bf234c45e50dd8f5e1ea482b45cb875e172c1e150db82e2010c175819888bf117c2288556906f237441b48d18aa211aa3ddc59d1172237445247b38f66151c3dd485b80c2146a3f1c5ed0c6d1f762f6863481db03b4382816f10aa216c3ee87e3106e234415d832d0e3d436602d81a8a15f06940d380110b52081a6bac1711ae922fe0b890ae8fd31fa445f482991ba20a286bc171008e17840cb50d5917219ba456c59d0fd222b2245c3b500ba122c2fa83eca1a71a4c868c6490c96155a867c11d063143360b885df0e16066400582c2a18707640b890cd032a167c2d090c2a19b001c00481a90b52080a865c64d040543261d980470bc20f5a863c52f09d943163268696800705bc0e08301000510862b684648007108400182baa18706a4860c011040511be286831888d311bc2a28468a17f10bc23550bd91a6216285dc171008e17840ca50b9917a20864698820a16f17240178180a16b195c0468204a1671c2c1624d758bbe1c2c162800b033122a61368d748fc31f84454859ca163194c10150af857e0b0400585a303311a762b3852b0b25092612486998d32168434e50ad8fde42ae47788109b47174c31940c98bb21ec2063c0c7002203226cbc06b1771364e6cb8d931b3e097c6d14d97a156365c12c8d94a15709ac12b8daaa15307d40f685d50c65429e04685569adb429c6b68da304b635ca6b6c26504b235b2853cdab1ade09c46cf50a5810e193410350a38bee191c36448678af6163c3e88551091918f646588668c7718f42cf863aa1430a5c1448b56a13f15ec295851a9b1f06f40d88d8ea13b15ec2998594a13715ec261842b091d124e2be8492a133020411380a2881f103c203851aa12f194c361509599ce146a849c65504051d8e30986be8e1b146c2ab870d0b761e543b15091a0d6056430ac12b004510862f4819e88371084284841a8c27194432785568b3718542cd8612a11f157c0988587211b201c845c8e5113142262128442a10f1d543a887910b7542160b8817303e522062bf851b0f96155a3f5c7eb1101420e298857b098e41fc2a28590a10315f41f1842b0982123a249c3e3092541fe1f1907d8af6131c247507b8af613342b48590a0f310ac23250778e220b12363c653040d1b1636385a90d8941d63af8390a0e715e43c4814120e31f04837c819114223da836c08b040941ae08a812902b141a62e88632a0cf19e4832c68b0b750d9e2bc8366a0c719ec34685baa0c3263c4c685baa05f1cf439c896d12d616ea1b3c36720b91b3e36986cf205d417e82f8bef06422eb282fc32f064a2e7282ec111027d416e2b984bf0a46162a82cc55b0ae612d42918584a0af01fc0418556a0ab03cc161505382d205fa828c03d0149) (q (ReplayFast.packedGroup 6 0x481e2bc9206a16305d4858526781322dd2932c0991685498e91d84eaa0bb15e41c0905ca4c32d440548099096a37d290fc497095212d45a9921f16a1497e9118b50a4bb024409852218af248828fbc3e323ed496e2b1809901d604e492cd1570fe1200631e8800a4af026471747f990a61fe2929c2ad00f201a46d8487991de21e2920c03700e5483e82b91e3806a028a8c8c5770e8a4642865c1752195464635186e10f8a454e8d388c4a0e303e47cac53b02653e16254855f0ae6109473387ef0fea23bc4658879113a11dc27985869ccf026424f80e69593182c292806d07b612942004ac78082028a464c8cb11912b162869152958715c434287b095831d5430b877095733e1473382751f292ade2b887b0944b0f2c27349258e5e483a249c4c9092520d647a88cb1069238e3c188118e8a2492156c8e323222adc1568ac91572056c1c39213144a2b1c08585650a56472c40888ef100a23849204abf86c615e414980b523c60e6255ed17f10910ab64719191055a2b143a28ab902b6289455dc10b156b1e24492c37b124715dc83848e3a3222adc1568ac51246249456085730a422ae455a839d24a62b242bf875f24261f5c3e98ac70d3e151c3be855d22ce162438a8897113223bc4728879111a201c47192410f3e14342968133026a0c6455d80f90bee13bc8f883cf157a198c21d84ad1586150435c84f908ea2afa915c589112e23bc476924e956b2adc55c82ad158a2b049298ac9070e484c563855d0a4215cc2c4889911ca238c9218ab50f06201c3af857f0266459c07c871505f642ec91584eea4ab040c0808022a4a72b041568ac524a314842b9855f0b12225c47788ed0e8a1e24927c3790f8149363028400a49715bc3dc5249813204c2923c42b0aad486639385baa38715cc2ae877f243146468e183138af614ac8c84311862214641895245901a228447452438f061c743ce5193a3261db2838d071027d484e3af9228a3872b041568ac50a4215cc2af8589112e23bc4089213144a042c8e15241956e1d7c1c39229158e1e0c3ce813301f21c542bf84eb2457151c3e952298afe48aa909cab9055a2b1429085730abe162444c88e511c6201c55b8923124a160408d838502ae46dc9148ac70f061e7409981350e2a03e427584ef0a160c6402d921307a2026455e5229956e2ae48dc8555055a2b1429085730abe162444c88e5100e48a4099523f8906031a91ed14f073148ee07c813295732ae4156833b158946de2a48543236d48e64729237900e04ca8b9c74522e5459e2b985210aba459a91ac8e51079221647788850a0948ce3ac875d0b7548c62bd84d30a621642428c85310a148be47a887f919621fa55bcab7055a0cb4562522d813204d2915c78d0fa548a607f8ab5244f0d3c912c73d0ade1ed2911c0a9013237ea8fcc579070247e2910c37d20b9487e35c83e30856123290ec5210abe162290dc5730e921e241ba92198f8246a42c4521586e23cba902c2b9068947ae2bb8383231d161628f84b90b09477e2f986369a1f1b14687519389fe100240cc56909a21642156d1df159215dc8c982ad240a47ac56085330eea1d5c55b815b144a0e0482e8819114223dc3c4919ea33b188490a85baa32b03fc0995193a32646c45605193a326289408591df159215dc2af9195112e23bc408919ca42f01ac09351938b0247ac8c952018aee1d3c90051eb8abe477c5648577232a225c47788ed23d6477c56485770e861d5c55b87892401485633987910f6145b62ea8192a2871dfc1bd8133228645b2909c581070a46e489c8129004547e63bf91f920b9484628f84bb0b0d483e2b784eaa41b157c8ca520b8f12227a904c6a30dc1227e1b28577113d481e8ca810b114604fc40dc8531035227e44b889f11de228441d88ed109e0d1c3e1825d0731481655c9205064a2ada902c2ad24071d5c89e520186fe1f028ffc5550f69464e8c98ac0a3fb226c3ffc8d90ffd47ee3aa87510b7547e6837919ea29f453c47651f78d7212328fac57f0712054c2aa87d2a35b15cc2c3889711de042c1bb91aca37746ec40851f389061b0a8f8c7950f2616ea8f7c03d020a006405551ed8f261c4a8f5c2ad227947a613a8fe4a3cf15b427551e5878a139a8f1c84f22ba05028f0c8a1113d477e15691dd8ea644f28edc3551fcd476632386e52241475e07982bea3ab15fc3e987d70a8e1e543c985ed09ce174c2dd517d8266455c3fe51478216451c09f407b821645f203cc079000e01ea8e9c56b0f6947461498398a2cb18848b251cf902223bc4238398a39b15e405a8142a36702a48ccc0991c81465e2ff8778a3170ae480542ada3162ae48cc8ac90afe465c491892523662b04299872f0e461ccc2b38591239a2b0c15682951fcd47363a9857f237a459426887d10f2a1a6c15586faa38301ac1fe51b3a38215748d951c18a4615cc2c4889911ca238c8d98715238946fe39287350b75466e3a9857f0e421cb43c691bea317466456491c10ea615fc38a918b144a056c1c48ac10fa615cc3be878d23362b1a8e5c57923870ddc09f518b8e6e1cbc563919915921e0c3a9857f232e248c4928ab523961f4c2a387092386462c55b51c385fa0dcc8e151cb8af20d7c1c38ab720ba0ae48e4c819068a228442051c79132239447191c58f061e728e1c2c90582) (ReplayFast.packedGroup 6 0xf6c44d8865216e0ff215ac06909a618ac2678b5516a202a497b8099114637dc3fc81d301d50a7e85782ad00d249fc5ab82b5257e0a7c6be90c100f1360685782ad00d249fc34e8d8116aa01e48609260a15f49fc297816722c6125c857516382ce159c156806925222d6c2b2927f22c6495c5a78527235a13442658b5116a602648ba90b7877242da8d6d25724a5458e93f852f215d04e68ab8138a16f14bc85b84e6a28f1cdc5985143806e00ec2745115823a015c28d51038ada1642879c3cf09cd43068f290b78e6e4a3a857c5670b21428608b8022a1231c8c8b1413d8aea04f2847c565228541ce2bc914681db0b3c076502f8b0242426c7c573211d23be393902e91cb148c8d648df8a42486a46ec565232923661bd907291af13248fb48d38ae648420bfc5cd02fd232e2b2914a918715cc90e48c182e6445245dc175215d22de0ba9114915705d487948a78b8e440a452c175218106ee0dd8d8e91430a4c850458b82d242da0a0c57902810efe2b9858a857705bc15d43af875e0efa1e1c3af078505f60b4817c830305a40c044778aea11da3e0c5770f81214e2bc813c828715e40a147c38aee1f0a3dfc5770f7d1f1e2bb87c688f715d423d44758aea11d223cc57508f1210e42988429113228444447ed91421fb23fbc8a10fed2036450880c90d3228443447df91a61f7a445c8df1115215e46f8856903f237c40f489391be22ea439c8cb10e520be465882e8feb232c3fa486b91b221aa443c8d911ad21b6472886c90e32394438484591de221a027c8ef009d20ee477883a906723bc41947e7908a1f9a448c845116d217e422885e9073230c41c459d91ba1672214c8dd08511f6e46e87da911f2374460459d914a1672446c8ab0b39222e453859c8a83224c2a0488991221502443c88d0a8121b644785408a0b2224282486b910e14123f6c88b0a0910a643584288fcf21b4214404f8fda013a002c7e700091f7e3ef8004956b1d1455a419f8bd205ae0b5819e8b0b15cc2c252f98222473297bc5230b0f15cc2c352f5840216c40ff801905894796296856d23c91f162bb87c4a5cb15bc97251698afe45a289cc5812271475e0bb91d6a2ab15fc8aa45cb8062172a874c17321d144160ba9104a1b305cc86c513382ea44ca852c175214942ce0bb90b29aeb0b9c6ba50cd85ce4332849c175212541de0bb90768d8f05d4363419982e206620cbc171032d41b60ba906c832705c40c9419582e206520c8c171032106ae0b981aa835b05cc0d641ff82ea07fa2cbc57b0b2d16562bd85948b2715ec2c945918af616420d4c1730351069e0b981a6834b05cc0d24435876e10d21ebc3b307ad123e2be848e8b3315ec2cc43ed876a0fb2103c175040d08060ba8200840705d410144918afa1242246c57d091912562be84948fb315fc3ec47d18afe1f423eac57f0fa90b160bb82c4858f05dc16342c382ee0b0a15fc177057d0b060bb82c0a0ab05dc82a41578b02055a0a8c58102a1054e2c0815282ab16040aa47d38afe1f4a3ebc57f0fad4b4629892d0a5e71e348a65213870e484a8f6c75923d9447e0ba911ea22305cc88850b582ea42d2861c223218541ee298907aa0d7160483552f18bfe1dca8cec7750ee62b043a8919ca5df148c1c591ad148105662c08158a43f15fc90f52ed87ca146a975c42b08d54ba63158770a5cf00d403952e58e7228928b4c75d22d14b8e39c872723794b863a2874916ba2cfc96fc78d22594b763399232a4af159c93f852f24ad4b6e2be83e30a354b662ff8402a5af0dfc8e152d5a46a204a969c423012211aa95fcb57254e4afc15652d18af615a42668592a59f15948e245898aca15cc9668588a1bf0a7c37048598cde437c42c52cd9132201e472880725971594099525396ae0ab415a829f24a54b2643187fd024e140425e840090eb228443a48198af620628bac3db21120ff48ba8870a58f175431b52c58eea1de43929164a41b15cc90652c3867a0ab295fc2b5053e4afa960c56724614afe5ab8b5b16a21a640548663013238a295ec5730b114aee3c1916691c7042c47152b986f2470a95bc5690986119246ac8d50ed904fe2bc810b027d4ad6250926ea2db05c48b652b386c20e62958c0f909d54abe3c8878f0b75219646c8864a55b15bc3d852ab8b76457c3a88770a46f239407c9236a55303e417c480f90a6203a953d29106720ab244fc523113d4a962b59230a5471ca439d91bc91db23bc2bb88ed0f814a862bd9154913f157c2b98789113e162294fc8ef11da45ba94ec0991ad14a46156929124fd4a6e2b9920d2533225c94bc8ef11da4a563c4918ea5230ca459f852f25214a4e34287b2a5234a34947c33316614a363ab928b8e621dd2941c8ef11da463e1bc8577231d45be3c49200907b1d3c941924f22de20f2944c55f250f1e24942c37b236b46d427b84f512454a0e3c48375240937d604c8df4a50304a430a527f855a0cf45ac527d8af614ac2c8527b8a421e241bd91b4a4f322644728807026944b62c0838b2259493e3c48577249d49de04c8b50a4571e242bb922aa4eb139c8f283cb0d2d49ce8ab8848a4e315ec0ae8594a4df0f6c200526d90f21fba92bc2ad246241ec5ab82b516a202a414f9256a493158c924526b81f224962978924912b1d4c3ba47e5800a22543f252698abe))) (q (ReplayFast.packedGroup 6 0x49da92fcb5516b62d5c291921f06ba4ed492f50af96aa2d5c291921f23ee22648ab92cb06ba4ca492f4b5796aa148c5ab84bf23ee226c44388650ffe4b642b790af16b24afc1ae925f215e2d6496c92e123c942be96c856f16aa2d5c25f91f711362264291872f215e04e45a891e5169e01ac9d34139813204e296ccb5516ae12fc8fb889b10ca221c2918b5b271615b49da8b4f00d64b645ac8605080213fc9d492cca5b32d545ab84bf16b64e2c9da8b4f00d615b48fb88990abe148c29793b125b20ee427353b596aa47dc44c917f23ca4ece38a92cea7631c548bf915716aa157c994931aa5df1e343af92ef0fa54ebe1c58152a75b03346c74b53853e125c25d84b509522d3c5a88b530c5e0f1415a53ab8bda1b0a95fcb4f00d64afa9d4c76d01f24e329d3c8650ffe4d4a9d2c37b027d4e8e02083d68fdb15dc087874f0fda23dc3df5365a6ca23d290fc4970aba12ec25a84a9169e2d445a9921f07c610ac5ae848d0efe1a7c95e8897234e0de43e153a188ea48bc3df539fa28607da9cec10b016e049c3ff9354a5b32d542c3889b0ee6219496c539b90ca100a9ccc51902a54e563168772a6eb0f6c05b937526a94e061af87c0a6eb2194200535f90ca0ff2450c0b501c50d769af849711424dd45a7806b0a4e0d740b3858d0b1e13442658b5116a602642b191750772139c397873d27022d629c7c11b0ebe0e2c18a435da6be2d6c0b3858d0aca4dd45a7806b092e149c45084cb16a613445a8809922ea0ee42c784e7015213a41ae82ef1c810d765a7806b06ba4e546b1538d8a4e1c5427783b90ed6100a9bfc55108d94dd6450935f09a6059a9a6c03b00e92896296873314494b26048846c94831d7c1c587d8928702bc0ac48a1a6be125c5ab81670b1a163c450894316a229045ac85290ac6026444681311016455c439934d16a6131c5a7806b0c0a4b229a6d0890772139c970c73d27013a4e2238dc790e6202a520c94311424d7c0b3858f0b1a0a7c492872f09ce01143b989458c6218a41eb494391424d7c0b3858f0b1a2d5c24b84cd09862d3c5a9806b0a4e0f6c4a18b590c0a100443090ab234e4e2452092e1066e2cc439e84e708b24dfc3d8494391424d7c0b3858f0b1a250c4a2872f09ce11641e787b30f624abc1aa8755271d22869af81670b1e16345ab829f16b64e345a7806b26ea2d6430288a116a6130c5a886990cc641246e381eb269a3ffc72980cf22863a4c9cbc05100e922869c68b4f00d6149c9ba8b5916ae2d6c302832d167e4d7c0b3858f092e0f6c20088612156469c9c48a4102364dec5ae875f1142427a9bdc77f23ab1d149bd48a196ae2d3c5ac86051286251445087d706b217d4819906923a94e26085813d816e04f29bacb5b16ae4dd49c48b50a70f198c9c35375a71a2d3c0b3935f09862d4c1ed93290a4e01ac5ad858f0b1a2d5c24b93970e6e4e3c27387430ea60ee45ae83fd0efe1a849ba5397969e01ac1ae8dbf1daa4e568a1939380ea4e460098104a71f1cdc3ba48a1829a0ac445080b91d014e369af8167099a4e2e5a88b5b16ae4e26331869901524e1e04c8e52a70b21fc40b5383a55e155a9c0c33716614dfe3be878d26f62d729bec77f0f7d4dee35087bea6f300ec01a8468958f01f456353778ad616429bac7bf234e218209cc56302714dce2328469085e4dc601e80a2a6df10b42dd536d885a119215ec75b057a1c4a9b5c53f0f7d18f6855905c8a0b141431e8400a6d316ec21886b309194d9e32085bd0c1e19bc44988b0a6cb21fc23c53638efe4d863a287bea6bf49f40b3535d806e01d29adc01902094d6601a8466a6af21e423d50b1810e42c29aac81502794afe30292bea6a714bc492872f01f2139c9a8c12707724d3e28083fca69b00d4053801100e94afe20184010772140427f81270eda03e495f534b8f124d263a287c0a68f1ab43e252b18e2a4ac29a2c3e3091d4d0e56092af0f694d061ec847aa67f0f6c23b488b8c1a222c458533da28601d28c9c60523254cee14b80e8a673175c34a50a1823a428299bd15d02854cd62998590a667042c4295331a156225c95e532f8f52155a996c55f257a225c8558852a65746a495e53298ada42ba993c47b245e1f0a992c8990b0d1fae3f588cca647157c099524d87b64932990c11500454c7e3a2931d8efe1f0298dcf950f394c6633186dea47322642af9238a62f1cf427753158bba0f5a989c42b09194c46352847aa61f14cc2cc530d8f120dcc491530b884a11da984c5f703594c1e4109052a60b13bc86482faa6071e343ea488d81f203fc275873d16611f963f2888ca60304fc8ae88f70d461f1297fc75f0fa5472e85591caa5fb174c1eb52fb8c5e106a867c1a1219d4b8e04080aaa4fb159c93e52bf8e2a13ba948c0470bc20662947c529077d49fe35c92618f1a1f4292bd2e30fa1494e2128474a43b0b940ee8316a4371ff4908d15711b947de2af92f6a35b14bc3b984e709d618a48a3516389ce13ac08183d6a28f01141eb50c18d461efa85bc6a306fe1f12857c52f01f203fc8a384ea9b03042c8e5429fa4fe14bc857829f092e1a745aa84bb24c212fc2548b4f078a2d5c5a9862b056b0f8c20b429fa15e0ab4034929116b6159493f8d81053e0ad45a78079216e2d4405480991abd42de293856d09a213145aa8b5325ee) (q (ReplayFast.packedGroup 6 0x161a400c81710fe20542bc94f28807200420154f3816e0f6c435853d08ed53c609c8812a9df14fc23a54ed8bae1d02a75c52b0ace539e27394e709d51c3e16087110e1e1f4aa74c4eb09ce03cca73c04502094f961c093e520b9539695793b6a9c7001c05254e1813212c4071502f89b644dc26c4433a0d610cc0ac902f0aa60fac24744338a2e046424784330045537e2a98158a26f14b489b54dd8a5a107a96ec03d008213a292bc78d25ba495aa6dc203216a438230ad4c302ae055408c8614a9b348cc3eb546f807e51baa6bc07d0189535635c842b0e02123430d86250a2a4fb2a69c523257953468b78be2a99f183ca66c891104d532e2a88464a993021c36354c7913647daa62ca590936296a8e1c74f2385530e094811502a553069e983aea97f0b04388870b0f6952f600c8202a0cb191c83254bb8ae252e634887b6a96f085c10e8ec6a96b226490654b389061362a58c035014952be24d94ad884a11e2a55c2891fcd52a612694a784aa020410354a58abe237aa51c6870f6d528614b8ff0a45b158c916549f821e042c5295469821e51a2a4ec6d10f7d4c8608c9320a7334e642ca91f58a1614348fa53998a92151c1c4939929370e243e9549981fe3a92a4bc50b0fa551862b494608a0b15d41ed8504a92b198c3c1879ea92716c434b5491886a155aa47d4190285523638e92ba91132224474547da8fa38b41088faea91707fca3f54898cd61e7aa43c50d0b2952163438254a8ff51fca4394851f51521e10582171c2952161088e20a8ff3d5ca3f8f4aa907082c10c8fc2a903084c7f1547f841a380aa3ec20b042e386aa3dc0ef023d51e602194778bbe0662a3ac6a3208951ce1bc8f2ea8e31a1c126539d80d64e72209c8f322dd102620984090a3517c62f885ef0a35509e2e89426a89b51342c3546f8bb6091c0cc546d8b0215fc1c9546b8012080aa34c10b14e5519e2658596a7cf02049f35465816e3a32a31c2a304a951862688596a8bf14c42ca4e5ba53e23826e5c565026935ae6e58d6b01b2396aa2ec3e30992107a450c817013212c43fa88a0a887510c44c545b8e761ecaa2cc77f06f20d12a2bc49b11c951563429078a2fb45f4093545380d2049aa28c37720e5513e3ab91aaa89b23b444b544b901a2102a24c5710d0a1192a23c4b50132363aa22c32d147d510e8ab9194a883225ca1fd1a7249d50f629a862b082d50ee1e3868108c950e62f981aca6030e0c980543791d2203446e5435801201d2a19c76b1ca150c6299915aa85f2114402472d8ad614cc3965387a70e2912941c78925062012a16c03f014550ae0858ab4a4130a5c90454298e621dcaa13c5cf0f6522b64568065000950961bb9268a84745649065421a596507e846920ca83b0dcc839541ba44242ac44b920ca8334e1423d54178a8a1642a0ac34f0e620e94a09d40b0f6550460408202a81f18f444b540d898a1242973c05525cd502e3798772a8130edc2ab540785520e92a02c28f1b61500e45187f901d15006326869aa7ff0e0c8e653fd87b64fee05c847aa7f31ae424653f7a1564e929fac74511b14f9683787c4a61b042c3a7930c8e5b1e343a992f30fa20e7444a87790f6e1cb439085ed27c94fce14b80b501d14b5e3a792d6a31f1dfc8c753f18bda47c2900c77f24014fbe3e987d7112a1de43ca87930bda17442dd53eda3e21f4297cc373112e42ac97c53eb807e06629f4c745249d4f9e2d08202a7cb191c2dd53e38ebe1af49eb53e18c621de2860c77f21814f7e09d815ea7bb02dc07153db912e4f668558d80a7af0e1c8f887d2a7ab065400381a8a7a7217c41346bb8d7a1aec2dd53d18bb20f5a9e7c86911d14f361f6851aa7971e0c42253c990d623ca9e3c805215621e45a9cb5310a54f1642988170d4a21fc23d53c39cce1b4422353c18b561d02421c345108623aa9dfc0b51d014ef6217846ca777423495e53b9a3c24af29dbc7090e814ed603e80a2a7630f8c24653a9a55e1ec29d3c8992637455c8bf931aa71714fc223538191d24dce8f092f6a6531ae43e852dd8cfe4b72988c42510894bbe2a9846aa5c302dc0a052d987b6494a966c05b03594b1605c8476a0f3131483c50d58b3a4352321c64310894afe3a98778a4ef1d4c962525f8cb611b23ddc7bb0ce1487e3c690af8ea61f426c2c0f925952d7623d80d30dc12d6e3a7931c8fcf1f9c0024b598c5216ea5abc3db26212d5643f889c96a7140423b4b518d422d3e23d850110a52cfe1f184d886bb191c34b429f853e0d741894b3180aa07ba2ccc53109a61662446c56921390a7e5aa8b57053e12ec5a9852d169d0a7e8578b5916b615bc5aa855f0a460d7414f91f7112e226c8d388650ffe22345a88b4f00d60cb40938b3f0a02140c19b92ef07fa10045988b5d07721dac39e8d851d46139c01b87890a16487c03a4b51911a2d548fb889916b62d5c92f813916a1497e296856f0d0a133c89b83c526e522365aa91f71136219444b91a7215e2d645ad856f0abe148c1ae829f01f203fc4468b310a1614b439e8b4f09de01ac1dc832d271a0ff459f8d8509fe4bbc01d8b5d00ea1e2490fd381219d42be5ad8b57053e18b4397877296b72d5c5aa852316b6487c8fb92cd16b642bc5ac8b550a462d5c90f91f71136497c5a7806b10ca22648ab855f01f24aec9c681350ada) (ReplayFast.packedGroup 6 0x17240159579a17219baa67c5e70b86533c01551f38c8e17dc37391f2805700ac8295577a1920f5c01d81f6aaeb1ab43e155738a321f443e985f7061a06b2a89c0352a2555c62e885ed0ca641a439185baaadf0b5c1668f54aadb0b5c1668f66aad7191c34955699d4a0b5c77955678a5e15bc39784e6aabf1adc1f4848caaa715b421584c50d0254ee1e78464a70715c49c153dd893e4f72a79c5cf0bae1dc2a53c51f0942161a802c51f29e53e6e28f83be9eff161c8dd91cc9ecb38847ab821d1fc53d26a5382009e8318a43bb49298642304a477d2290eb23dfc494955f004223bc90982c7201524a64778f7f0f1a05dc0b881751e8224a47b2800d0036029c7cd84610f6d24a67a48f7f24521d7497982a3054e554c4944f4982ea3dfc0b8800d00363d227cdc00d003615c40554f998ade155a7b2ce31200a484c1b8893e9e930934125869101493d0600f800d1efe48a4285878d0ade489408284e89b2b003400d80a292533dfc477817502ee05c40b989291b2a3d247b2826b1e8124a6909892906e205dc47790109b2b36540b98177036e3e626cac17502ee05cc7cd4d8b8bb217743d94d899b1607240de81d51b11362e6c581cf036e3652806d00d1fcd362ea9d8d8aa01b3dd410b8e409f6f1ae426a87029f373edc7cd826b20193ece24786c29c633d8c7d982111c61555eaab8f74aacb3db41088e3aaac70bec07982c6a273558c89c8e150426380a89cc2152271558e71f8f6f04223f0aab0c1b702f9557e7bf878d0faa557c323856f0f6d557e91492330f1a48a428580c8aabb051404280c0aab7007400780aaaa63283430289daaa57176c0ca48ef91de3dfc3c69224a3330a8c1d25125940a276c25189fa91df15bc4774f6986823f1a722c7f9114525e604c80ea91df3dfc3c687d50f6e191c47781751ed248a2477cf7f24521e343ea87b70c8e3da4914878d0faa3dfc3db86470a164bcc064952b0f6a54c43ae9213003605c48cc88ef127a26343438691130e02944bc824b01320a8c89289270c0e0dc4722519980363dfc914878d0faa1edc323850b019254aca9892132ab61a4405282b923322682aadc2b9127d55662618590aaaf39041088fc6aaab177c0c95553a84e18d2a98c78d0faa0824a9f8f7f2a4944e610e8f4a9f0f00fc0c84f7fa5e60d3c1a88f7f2aae554c7c3828928393e1eaab8f7f06a20d3c9798f8720cb0c8459c4f87aaa6555c7bf91390742484c1a7870f06a248a43ae87590f1a1f54979857f2ab60c0caac953f1f0e54c4054857120ae419400680a29f0f1d743ac85191f0e05cc966815902564194709821704363d24aaa8fb8a0cb02a4051800f007e4194a94555b8f1a15fcaae955b22663ed2aaec20b041e3d94aaa900eaab30c84aac555b9c663ed410d95430f5e403aaacc37314c154c6107820d2a62555471a5557865a3dfaaaac6470bb654ac0cc4f698a161e342b780c91ed1554e909834f22720e847bf870f1fe20bfc7ef5533a0ae4dc27bfc34f06a2484c387913907423dfca9995359fbe0b3c16682cb20063b2ca3c8f60819315bc39c80c909cd54ce14b878d0faa48a43ac8351051254ca7b4d535003a3da2a99c78d2426250449f9533168d4c968ab9324aaa305c40ba8f529eff44e41d08351069e1e343ea92131efe2e6c59781fb051654fc7d84f7fa4260d3c4b5896d24521d643c695330fa93d467a88f7f041e3d7a704ce091efe086c7af554f9ec2382c10d8f80aa9b3d8412c8f52aa970d047885139a2720d443c687d52a7e55260fd8f10aa8f0b2c779554585963d4aaa1d0b50ca655068368556a0873f347f8820b041e08347bc904328de392aa9fc653040154d62b7878d24661ce4a9a87b0aa77070c79f5139a2720d4490992290a164a841a7832d168a546c5975533aa4646f2a8dc55f283e465289cd53306a20d3c979921322722d24a0ec2b9167144e6979834f242648a428c83512a665074a9d91390572546aa9dcb9d227207fc0fd82cb059e0b347738f0f28f23a62a0ed21325e60d3ca9992290a164a84a9c83510f1a54eca9f941d173a0b34a7fc55f20e55076a0e8301059a3beca7f80112a3554fe1bb953aaa7b07940c8541d8abe5072a9dca61057229caa9ccbd30572304aa97cfdf1ed6086480c5529aa5254bc7ed820b1ecd54be10782131ea954a67dc8fa704323d227b4c50b2a5654bc91980172a513b3e82b92dd01453aae7678f6905b63aaa767c2d905ae3b3aa9bd01b0ed64052a9ac50b29ce139c2ec952eaa6354c4700820b1c3d54ce909834f0e1e3c82a98c211041a3d52a97c01f004248caa96c5db032554ae006800f246504de2b1809d026d4b362fb92ccaa53041401183b309d1549e29092bca9f353e495e552583f63f1aa91c56f0cfe1ce43d8551b967207fc1b8951aaa4311e429c8586aa3f0a24780551d81f244daa8dc1fb1e0d54663ea87d70eba47c2a2ec62f28b9545e2ad8586aa2b0104a89c07d0149544603594e0aa1b0264906889922ae5432a87c081014954362af8134aa171c0c24186faaa130dc480f5507808613baa82c043008e13a2a81c5ad0b661b0aa80c5a7001a16e4082874109d553fe0d6875d0bee1f62a7ec745288153eea7c920ca9ab1314a6a54f9a53e225aa07d40f2579495e3db92570f6953de1af9268a9eb14f423a54f38aba)))) (q (q (ReplayFast.packedGroup 6 0x56761a683aaab3715a42ca55998f2e155a757ceab05963abaab2c6c1092954c600785a51b5f07940ca4d9b8aaa1eda6c4d531140906ee6c48daf03763d0c0e38d9a9f8355947e0559586f61f04ac9c50323995646154862d03e9563e007801d0145562e1bd92e0ab131314a24c3b3076e5122ac2c3b3076e15c4342846caa570edc1da93f8a8871a1c1a987b29b5f36246d78f5b036a3e42a1ec3b3076a50f29eac52f09d14c66a2191f6a50b046c18c51b584521a5a851c183054607da455c081115542560c182f48c9355ac34986490fa1355e25b93189aa3132415a4d4f8ace13a26a5c097013229126a2d47b01de001c0824b598c3e2d6269fc5ed0c9e16ea3d1c5330ea64fba3cdc79b0a761e8a69cd2f723760502699c81b11f24d1a697c53b240d34ae03180ea9a470ddc6914d2996f21ab45c74d278be607642ea93d49a4b0ddc1bc8a509a4715fc2c0837106f229da68ecc590d5a310a684c1ff040200246844d17816a02e454f4d1580aa01ca689d4cd0c1908d61ca857f0b020e4411a4d0d82ea080c2d9802282cb05946894d0b807e54aa684c5a10329340e6818d049a0f02040ff4d039a12082c6834d018baa33fe01f819499ab143c28885130a0e335484a4cfd8be6069a37ec69f0df933ee2ea81e919f300e40ca4ccb83c6332a670c5a90d2d335610e8d4c99a717dc0d54ccd882a01da665c5f300aa06aa065c0cb035e14442bf85130b0235241a6839119c2332c11b8ccd1a36334c18c4ccb8a22144c6658cd505be0c52669c1cd0396352c6718cd2999b06bc68d81b3039a072c6664cf79a1633862bf858119c133d62fb81a699e7016c0d24cf18c8219ba66ac1af1a7606e40e881d3199b33546944ccb999607140d981cb1999332e68e81af1a3206e40e88d1519c6332a666c1af1a3a34946718ccc99db01540d44cd5834e06942f9805519a9339602a81a499c7015466bc5f30351334669c8a3b06fa2ba2664c3791475150e05c80b51461032e0658d48846b0d846a840cb9a7e032c1a6854319ea08d41128d170afe16041c882711a3508d611a854385da0bac2a14b198f1215748da45438a86141c2754b1186c649a246cc5650f064a1211ac0cb069a33d468c857f0b0209941c88d1a819734fc11a80cb069a15ec2c08163019a33ca11ac0cb02f20d3404882350cb6334458888d9049e338c6648b1919a6099c3638cd6999315fc2c0808719920e441328cd299c7032c0488179046a196c1a68cd11622093c46c8ce3010e15ec2c080cf02c633ca671c57d0af6160406781632b1233ca46cc0cb069a08d46688b110af6160446c4b11844a2c446834cd18cb605e4048857f0b0207e4127839119a233861b08cd986ee0de45434cd199a634fc67f826d04ea34a46a78cc783be2c5602a8b138bee06a211ac34d046a3434588c57b0b02058a11ac235069a15ec2c0823f11b3058c6844235819605e41a6809105062364589824f046a355c2bf858107222c446a6825f1a5508d62bf858104ce08d2589c57f0b0208cc5898d3304ce0e446984b138afa15fc2c08391214634c412f8d2291b3032c46c8259012205e414181f9049e09742be857f1a9e095c8518d2891b30d3458c423587223532065c235069a143c288857f0a26160428380cb1626032c11a88d919ca089467182711a7e3362065c8d9046a0d342be8581047a08c46978b191a7609c41358cfb0196349246cc235069a236458a857d0afe16041c88cc704b2099412f8d02998f15f42c08d3104b6095c67f80cb1a512c5628785110afe144c2c0850719c60964589c3912129236611888d919e233b246cc57f0b022c441c88ce104be339a11acb15046a15f42c080d3162505ae026816a846b561458a828311b208d41268d3f0afa15fc66390a319a233e412b8cf699a3096cac54cc79a66096c6804235ab0a2c54668823519da331c2be857f0b02428c670826119b2021cac44cd1ab0a2c5414188d904aa02042be85811a8a33445888d2704c2562467e558d8afa15fc3625585962a09a467e8d3f8afa16040634d0f8bce183a681cd2319f2032e02d807d019533c6131826919c2561466c4b159a822c541138cf0962b350458a8d510afa15fc2c08b19054e0e7c0638d0f1a6a09d46814b198afe16041c84b1591b22c5458c8229044e0de42bf83770b0228ec1b09463150d2c6658a8b1919c934e61ba837b14512c6604086c71a7e09e4692958504fa33ea58acd3504e215f42c08b13818e340a33ec67d0b752c462be857f0ca6563246cc8d9045a33c257ec55f02612366678823911b2090c69c48d9ab22091c0c181710afa15342a5857b2b1e2c641bd87890282206c47c8afd126a2c4446c8745163a1f0c34f86a10cb22c6c28885070ef21dd430b91be95fb0dec0a090ab112e15f428888d909ea1d14ac98b15077e12fc25d8b1323562bf258cc57d0afe15ec5908b1909525654acbc89721564ccaacac57f0af647dc590559389ea12a41df558f9a6a16040c1857f14761e242bd8a330afa28c4254855f25ee225c12c825d2b1d564612d8d34ab1f469c3e1558d8bee1b22ac5c2611a45562602880c2ab0f17dc86c55858afa1604043805b019534f616b8f729a3b347469e81cd1a3134760e281d31a39560e17a84e505e556060139052aaff018402d848eaafb19341149104aaf7) (q (ReplayFast.packedGroup 6 0x5be62b2866b2dce5bde922879eaa97552c79056f58a524f6cb6756f38e2a13b2305c6050c162bcab78c373240d507ea0f8dcaaddf16a434a506d8c9a41b2b76c5b50d291cae39582bca40f157490356eba5aa0d1ab74c55d27b6534aab0c39924e604d2467d5612202067a2cec59d119d5b9e2b1809d02695b9615b8344a8cf519c0a056e3897603aab70c3cf09dd5b7e14d83988fd71a943f556dd812e04d2b6dc05b01810f3696e80a480930f348a192dd2a0a01228e7c295239e4732433c8670d72132c2a28547091a5b6628a87d0adaf198c2b28099096e04d4aecc80b101e21cc47595d8a5b3126496c4dc7884a371c22156d58a425b3a62ed6d518ba182c58456d58c0e181457d4abd8f062af43ce56d38986164ab68c3cf2b3d4d7e9af889aa76f15442a391e5078a4edc2eb8464ad9f157495e47eb8dc21fac23d56cd91d64b3a889c4e9222613aab65c36b02815b269228134ad8f0ee4b4c56c59e36361c0e38ef2a78f02dc21293c702695b0e4078882ad830e541ab8f2aad7f232440556bd81323a4c916530b89364c2ab5dc6070c0a2baab44c4252d115ae60c18254ad6f38bc6d880cd1d015ad63b092ecad671ba43e856b1871a1f4aa44c56129115abe39d87290b755ab6265927cad5745a431956a98122092ab53c531098e1642b52c65708695a8e24f9088ad13127c23b4449ad121122885c52b22155a8627f9252ad3f12c4075569d866e0cb45c955e1896e0a5caf044458cb61112b4dc4b123815a6607c8d4ead2f14ac96e9314ad034abcb4056959106206c42956938996311aa33d0ad01cd219e35c84cb28ce219c2c855db8af2576ab48c4f910d95a3e8de87d0ad1b1d7c3e855db884a02dc24f95db10a613e44368812ad1701ac6b4568987721c54acf56878b9e18cab00c5612c015a163c694a2ad0707e412556818f6e1ed43939062acff109443c884509f2494a2dcc5a70b721d02b3ec5a10d06081c127567b807e58529e0c59f2781210e42191c4acf316942db8740acef06b41f485f7092956662db85b3076e5662b3ac5a50b5a18cab39c5f10c6559c60f690e903ed55962d683b50b660edcab2566f86562e62b36c07d2cd70144060566986320c443ad82c4accf01ac6c3566580f2361ab31c337065a2e7ab30c043032d46d62eb91b482df05b40b7834aacbf010cb0c565d83060beaab1d56305e9596e03e80c0acb303cc16256578ec21d6c83156558b4e16d434b5653966201bc0fb51918c0a4642b28d4792c9f4324acf564d834a069c02f9130a62b14ac88593151a9d592e206914307ad5926333829d013638a2b23d1a7216d59160468206a927168ca495643a16a155a225c17102ea092a222c4450a72112a982c73d260959060fb81ed0be641a28c8c297232158fe0c19462a5fb102c97e464b8bb2192c349563d8c9a1a4ab1dc2a7075558e6285850d062958de2d085b10e8158d605b8476ac671c243cb85a1276d58c60288072ac5f0e1c97f4ea19d4204946c1562d86220c6408b82c4abdb07bcaf681f6a5c7089c971562b85963b32b14c75f0fad589e2838556ac4b1c2cafa56238bae176427756218b4616c4349561f8d5a52b605c94acac3b0f9c20f561b8936545ab0cc5db033134be3a283831a5d585e85591ccac2b177c0cb5613866e0cf456a561187d61252b07c78d0f6d583612687911e91582e2be83e321d958260fd8fb096632cc40fb560787ca17f2b02c2a70749580e1c383a4a89b0de4a2656018f06522233bc6770b7511be285846eabff428c0c18b31966201d27dbcfb70df557f61bd934aabf70e1c1d355f98cd6026c2234b3f883a2cfc20d55f7907607ec1a455f58bbe1d02af9c491092a0f8c26e55f180d64e32af7c33d066e2b5a982c4eb0a5a4c12af6c055035957ae25a9516abd305c417955e783f60d1a93ac52d24e934be69787c0abcb062c17d55e3865a0cdc5cd55e18d4a57743f586deabbf12dc35295dd0fd6355aaeec6a529592af655e8398a30714c42639182abb7109405b8853270a11daaecc79f271714ec9c555d78ec20fa484f471d8e3a198c3cd55d594a202dc5be55d38c3618948f855d18e921d145f9501d830607b2803d01d1f860d0480355cf840616840cc4ffd876a146a7a8cf511ffa08641058fd29ffb3ff41098faeab9b16842d486389bb737946ed82191bbd572e0bb8173062d5726028803500ed571ea5687eb0dc157163e295c3a45e52b2ae0c2fb05e61c2c163548782aa055c2a49486ab7f1d143c486a1274156f629884c70b2555ee10e957aab77157ca0754958ac252528dac64d236956e61a69198a16f1d3c85b55618b86558269ec2db1a795206105948088530ec421455b7869e5682adac77f23414b9e0ef92e6aab315a4aac557380be55caad9c05328f554f601c953cab63021c0ff53af8a66225246bc11b275d05fe2bf88d682d305a40bf48c18452230287bc17521ed229e11488b6805b00b44534d4f8a56353a9ccc15b273151e61789478ab5f15ac99a52e58a5a4b92ad6c7892b570d949a455a9a13e49f4240848b0bea134c36155a7856e0d240fc825105be093a396c72d22d5569635094ef0f8556561a28841246a45744789594ab471d743ac91f1237a1f52242d09f0bea1214361533b80d64ceaad0c7310f654ade1d983b7256d567e295856709cd) (ReplayFast.packedGroup 6 0x173e2e78772a623126ca8b9311112d60763a987d6ac47588c27784eb08c214b49d1581b8be64362c0cc43d07ea0ebac0bc20903fd605637b84090c75604e16882d51de1604679183411e09603e41b82ba830342e40c04639882218e2c06cc29094a30fac05c011001201da3b6c76d15b1602678d8e61019e37eac03c011001201ca76dc6d119e100be01780331db50aee38282baaa275454a898418b00b3cac797839b1e35600e08d97a9300315540ac46398ba618e2b32c06b2cc95ffe1c488eeaffb0144a6b57fb825205426e3c5632216567c07c83b91b8e04baaa5d54b1e5d5fe610990f4afef0b5c1658ed0afeb3a941688f20afdf5fbc59f84dcafe73dd476a82d120155fc66df83f7204941561749054afdf14d429984dc8edf17443b78740afdb10c424a57eb8026006406257e9a59a17dc06395030d8a1b0c89685a123e1413636a86d920995f9e078812cafcb1a84be457e38ac6159464657e1981a2f2c8c48caaafbf148499654a5a0b2458672280e691b7458488547498e8a1d245d0476d95ba2b54a528aca8b0b1484302858511b61db2beec0392fb717540cb57d983f62cda997c7af265d5f5e7fc876b20055f5638582c0a64b158404c93251b95548e2b7952324321ec2b30c2f12cc15f4e2de85e907f21b5c30757d1810e081abe7d25522153d96028807500120312701cf651c05100627b850108015f36293850102461002949c73d069e4a4a024c52d00914026475914a9ee740241658f72af97225c41d8345056e0c52be4c879234e4daab7fc56522ae45fc96596ff23895f1e40288e125964b3cb7fc0f92dfd5f161c283a6a7df0e1c3af852f27dd0a060ce8280af871ae490f56a1a34e21e435696a10f7d1246246849107d60302be0d3d50e815efe16f822b2f4a0b1400c95ceaf7b08ac0ff4f65af7a3d9410b8e3eaf7b087410c8e209c073dbc7018f64af7744c49e657b98f1a474abdbc3950676417abdac65504015ece07f9072a11b423497b57b186a656825a9c87921562d4a15ac4c105694c462ba855b26215ebe91e95ac9ccf109424f80b908f249b473357ad8ade1e343d84ee39dc60b5c7c157ab81e2041299dc4bd26755ca625d9728af531d7c3ec536b88f611e427f936aaf4f1d7c10386550fa14f0e212849f016e158c04c88532d2a204c40b88710fea4f0abd2c00b001208ac10185b10589009601285bd08825e8e1fb83aeaf4308bcb0c51058c9a44128ddd22123765b52bcfc55f25795e7607c812527195e6e08e8314af33466c56146278c4e18748f84b4f90f242ac5a75713902e5c4c43f84f308f55e5e2ae92f6ac8b22648bf90f2abbb005400d80c0a1e71574ba050f18e6614bc879464b893a5772228c4510c95195e32b9644a1df0c2487790f1040d4d4e2b7935296bb12ac5ae5501803e5402ab8c1752ae154d616495349003129440053d78ebe4f5a8bac49922e95e5630e8770af271c0422c86faaf2313fc3e34659885a1962bc7c55d238e5b3abc6c72f23c95e2e2979760af1318c420e57618e5e456a491c111124558d605b84a92ec20efc29c84f302824e14b1a56db810e5b6ab4ac0b72d2a11e2bbbc63d2eed3e6e25d8f9aaec312a497b9761112d5e1e1f28416af0b0cbc1908bf0af071a04381578180d63712bbfc62d0ef1564e85591a72b261f12bbec07503e9380e10d8e02aef71d543bc577981a24bdabbbc89725ed5dd630e8778a3fb47f409356e1a8ee5b840cc577380d62c12bb8c3b7076611b273dc77f0f3d374e6e980d91cf52c060358b00ab4b1f1427f95a4a66f55d447b80bb266d5dbe30986c0aedb1ab42549520ac2310acb08576ba2ba04fa491c74f12455da629791e6aecf18ac20d5373a6e623dabb2c3832ae95d8e00b801d076a03042475761a1564b82b50c49b2d415d7e05b8b96aeaf188cbab575da4862e92998c55b26623602badc28f01d15d662ae9242aeaf18642dd431b8ebe479c1e7850d063647c2baac6b9281934ae0488d2aaea712a46135751897612fc615574f8bea1b0aba6c46d08d210ac26d574b9ea63e0410a8e0aae9315748a557478d0a133c23255e982ee57a2ba2c42b09211ee634887b8ae87422c3cf57418f065cfe332879eae7b199481b42a185420a6c5a3573b897e12a460557398856131423557378c5e105aa06c42b2819491e2be9246ae6b0f442744b51816e2d42b99c85711615cc614b8d56969f02dc5a7519380d6464ab97c665053a1b8ab96c42b2e5713049d8572980d603a2b93c4a90ab6161c44b9723a15621e4b9157258ebe0e1c3eb5723884a2d4e05b8b52ae27205c855887f112e54829fcc42b098a4fe2a53c42b02fd4d7e250935f294d4eeeb8988f095fb157c9dd8afcae430fa428d571f808a10628f6d1ed23795c763c691a2a5471e3456192a30fa15c6e006801f02095c66a128c28ae2f03e4277565d86a65972b8ac4eb09de14b486455a3ab461f4ab89d235068d2b3619b833d15995c462e4817cae1f45a4b4390690f615c3610e8f16ae1312e4b84570b89720efab84c8971f354ee69dc884eae0f010c0c857059b0e3bcc0da8efe863705dc0b9831aae0721248ab8f94ae031cf488556ff8e2a442ab7ec0af2101492e39e924aa60b15bc9824ac38f1a2b0ab7dc5d90bae139a9e2c4a307b602ec9e247e585163ffa1dec3bd0fc9))) (q (ReplayFast.packedGroup 6 0x306e261927c800b217c0028c030a56306c402880f215623ac8e58d8114e1306e04c8563249246546e580f917365c0460d51cbb0fe4b3c60d513b8a4e41ec5fc507d8132159c295922d10121ffc09380f930425a5c6b14b4781325c8c3f793dc9363040c024485f9822157c42f93191735215604a80930fb621541e1485f936230448fb889910be300c8ab8b469b7b001439b873d1832459c60d4b478abe0014099813501f2024404b9137168e2fe41a6806b183a306495d8c1b0d221cf4b1f80791b79307639b976893630014608855f23ee22648bf9157135e2e6c4d68135012e2d1c1a991c5183526be2af9318935b059c795485fb11630422dfc03500ea110e00880a4800b0014538810b0b7e217c2218c110abe47dc44b88992156455c42980cd0269110e42f806b17f216fc0028a710e2a110c83d8c02888702642b1810b2b3e442c1dc80f902724924409880b2276214c4398c0b015e110c211907e90bf16fc0028a7102161c5442f8c030ac602644d6959f22160ee407c81392492204c43187fd101644ec429812710e6302c057852708865a6c5fc842320f926b642f8c030132158c2df8c11135749e48fb485f800a29c42df810b0e2a47945fc852710be049c07c910b135a304443294c690bf0014538810b23961fea30ac5690986119a2dfc715092e04242c9d27d1821001630a80af0e2a164c6088005021312ec25a9886800b148c8fb889b114621943ff87f9000a622c60140058e2a26bc4d5843723ca26b45fc80f900d6038c093809501261404084810d2f9a00141fe85bf10be0f0a4d6c71523ca15b4bb48bf9183201acc4645938e2a567c88580f9077218544d689b10b2604bc402913b234e302c05e80bf2f9e2e6cc4b815b273246c460e93e91831164e38a959f0772159c2958615135a26c404c8c0330e244ec60580bd017e130cbe785931736056cc4bc32f17d961c638a910b01f214ac9658c1b30fe2fb4c38988586763062c3fc15b2541185638a987f31263064acf910b008a185419d8bec8c2b14ac4d689b102b64e649508615183a306c1af9884b12b056c8d85893ab3e442c02283b90ace14acc38913b181655642c89891a5fa1dcac38d59f221603e42b389ad13624b2c9248c1b180656bcb6884590f624abc3aa9870ad370f641f18bf90a4e5a6a89dc80b10e62024432988f180647945fc852700d6129489d588f8ac60264b51588da71a03e4093876b2f99622e2af85230b0e2264c44d1572459621e60191e517f1495692a84eab0ff3044c3f855f0a46161c44d88651132455c38a8133245a03e460191e52ed215b45fc95f118311f064029157234e22643e084f52579621698f9883a34e5f1ac3fd87f09762fe2476c8050e8623b2c40d6c9229561fe25a973b2102300ac3ec789249e61ee1bc88f1246a579a9e3c099093e4f1ac3cd723100961de6c091451b9561d60fd8f04b0e7025c07556e380d65b8ac38c72f227961be3288434b0db14d496d534786f24d1ac35c45b2a2961a624186c499930ddc66456618bbe5982c33c17702e60c42bd1c5c12f4561962b683c508c9618e81c8fc704de3e821eac2e305be0b8427783cb0ba60f54598585f8efe48f49a45517870647ac83791cca4570d84b6f4901b0c62924c2f920d2456225c8d3834f244a1df43c68a51120228fcbc58a4d2a2e0e9ac31d847062628f4c328a3f2f160cdc526522bb0c62944c328a3f2f1629343a28529308e29242af922aaa8342d43269540b08f0d3c39e856f2e0249f4acf87b30f6a040c2ec84590f22611ac32d86312022942c23c3d724621a5a480c83d147a240c480916f11ee47849068a49308e0cb4526586391de484c3c6839d147e48941908a3cb0c31cc49ca585faa3628f2c2ec4d923ca136aba7c07f01495bbe1659016a907005400d80c48fd702e43f55481852e3142044c0890189445e6f780cd1af940c68188ee89e8f08547a350358b3e5bba818cf01042237ba814c51b0c265d3a124c45d04913dbebda953f0fa13d5e31b86350eae445a367cf570d9e409c36690289eaf40ac81886d720693d2e7a5948329023ea27a5cf571ede083c7a5585b8a5e15bc2f758599eea06cc7d05857815215c482b5855a0761dac8194f63859e0b647b1516d83ce45b2a2dc67f28b51ace35993b0a91f0f6c25280b7291d4406013816b2202414ac29c2372a7961462e4821d00554d9635680b926ca1efac27c525094a21943b4926eb09b21e48d3925309fe1efac25c75706295b4e2b496d2ae7f1594b9f584989664bda8b8d17129295a0e6e5834701225a0ac23c5330ad60d3cadb8731303e17bab00c3770aca1e0c09f881322ae48d48bf8dcb068e08543cf551786be4d22256c51f095a5804845d08b2a2d4ae62908745257156563c4837b2b29611607f9420b087478490658418aca5ecabb5c3772bce5dac420583f86a25812c1ec387203d60ee3c195e6b0731e0c1a253b98d0e5ec238fd3b9073116762ce871eb06f44b42aa816711ad5f2e1b097cab06b4b3c07c82b70e2a0be2c19c4c32e8960c694a982f91f22144c14582d80c206a2c15c1f9049d60a614a92b290871e0c421532b8a424cacad655938d46564a2f7c7b50ee61dd42f792aeb04f40dc7ba82131f8d60969199260b04745fc73d535f8a3e0f6c9af58218ace450c98a581f8e6a) (q (ReplayFast.packedGroup 6 0x14cc0ad85950ad2488c5b958c9872a29c2c63c0f901fe2cecb1ac737221556968d388790d4212acad24ef58216585c5b38897318e2e0c82d90592c6a2e2477a8b72b18f2d9c08592c124fa4f0e83d8b89098e4f0c5b958c5872a05725a3c49f168d5a4624e86630efe39ec350984d11c156fe4378446a6d71a849b5936091132224a4a536bab7e5a4447852e1a6d64b8291ed23d0f85630e3519362a7874f0c5bd481182162042c60d24916e537d62588df49203056c4808a4eb17f1f1c8d387eea8330f6c35080b7283204f2c5ec801027961e6c3c9248a42f149c90b58bb871658a2c4ed07b16e1050e08580b5313a050ac5cd50528ed62debd580092fcd4dd6293806b26e962d65258a4d0c0a290ac59c14d018d5eee42d97bab1631dcc08192fca8cf02d4a3358af801a5c6c98a58ad8042003c0829314b15749f4885959f0ba6011497e840b09a218dac54d323228a4732c53c1e319c551562b89454a5ab4b54c1c50558e16415230bc7550c2e1de2c52c2ed2aa9628e3fc94e08b9715bcab3872f124a1dcc89e83b30ba60114b8d85110eaa1d44bd585bb255e172a873c78f21ce524aa09c731282562862d58761313f0b1418a5393806e4e4ac4ed0ad26755ece1bd97b2b0e715bc297872f2339604685c8168af471a7c35c93fd16f55e0e31282acaa7b00a4bd15467852e0264a3355218e7a5eb2a04c3872c521ad49eb46238c465e0a1eac75f225a046c18a962906b6151c3c983d523794fc600b8021023e3ff29e3c38706314ec62978778a68701ac1ed80b9094a03a4936847a8c4f1d4c29a86270ef14ce6429889709ee161a92bc753303a4fc43e951df86ee61028b6c48b02b13c3e2bf964c9e17559c397856f1b164d0a784c1a719ea17e43eb4f0582ae055428c855529353c0e00e8021025a5022780c4c927613bd6a538b7a9203056c4804ee7aaaa4c840c84e998a4601a414784a9017203a43f787f510f22274a904e5989a249f26f6c43f2af537662b193c69b0715bc3c692569af71c8c8de48b58a8e42ba382c2930c231ab473345cba1a21ec22cdc6470dd24ce2248c6470dd21a5a1e0c491018d03b622d92fc805b00fc175935b0145000e0fd80031e12171c01683ef1bb23b9c10483c11e0a03b40c880430072172a1e0cf05035e000c78485c7005a0fbc6ec8ee70cb60824076859b1b0645b4c2981d91e1e3c2c6bd8ef50ed617a41e0459b9bb23b9c016865b04125cecb4d803f2f9e4794c3940ed81da0bac0188e98800700b41f78dd91dce08242f08047217606640d782c90b3635ec67d8daf03b63c2c7808ef50b7a1b642f4860f1e0a22bcbe782df105220dc7878f030e0a000a2cdd8111bb23b9c10485e10c2100b66ec8ee7041200b46bd859b1e121784c088611a1b63c122cdc59b1bb23b9c45a81e71e16076477a85e9005a16f40d7865b1e0a35ec1fb802901da360c787876b0783184445888571cb103b61758e9901da0f0245acdd91dce08246f6804303220bac78240ed85da3c3c16f80ed1e05166e0168d7b1bb23b9c32d82092e765a6c01f8f050b36064417598108b3708246ec8ee70cb65cecb4d803f1e023c14be78f0f0b8a00b46bd81af1bda436c2ea85e11e163c241fb86d91cb2217445a876b0b35396601483f7078137b601685cbb02235ea016cdd91dce196c104803919f63c2c2de802d2e763c04b4d8f050b96076c77a8261276a39622e5c20900725f3c78790bb03223c2416f82eb1e063a6407685cb086e61ca016cdd91dce082467d8f0b0b7a00e432d953d1b5e07942ef85e11e1e3c248ef8f271bda0b7c175802cb13701d4c4cc0110145477ec0580a29d4307848ef4dd984263c426c1c20928f2177ca3b93eb007237646c18ea1042a60426eccdd9024a357a793cf271be144863799120805b3a6478180ed0059360e6c182151af536be01c8daeb023049474c4f1db0223c72793cf27042a3c12c4bcf3d31271dac79b588bb11637b41058deab117085c1068ee6b10f62146fd8f1b041a3c42c42c209015161ce104973b01525a6ac38c2df20ed5f3e1769476ae775cec10d82151e015cee786820d1e2d5a6e6f78df9041e37b2427c84f305157e61b091d0aa0f42ec276484fb086213aa63d6ff109126ae2af809713554dae40d88f9102e21fc05b86a126d547ae9d2906f23d5505e29884c7282e4ec2a20c81302814f7629a875727c14f4e9e981689def3bdc77481b51af94c9e8888772915b016c062406780ce22b2990c0472a0d48e61a894a2a397235c2aa8a40a0e301ac25280e29b7b4c8428d4c1987b6129423d4c118d5a4c9a601c7890f852fe621295f8833b067449342bd8f1e0af25cdc28930e52b8ea20952686df0dbc9344593a4724832224c3792bcd105e405880f10e623ac3cf879b0a7e1122084c0f91839001620b8b9b000a472c6084005800a12ec25a920d17f2300c44c9157021244dc8388dbc882f03fc2c9812f0132300c0028497066e30641998ae32396304425d973b17f20f8c29a8631078a105a8e5c0052277125c93e4593800a125c8ab8899241a164a605c3b907f92fb629980f90ace217e39b84ea800b00145f6988510be00145f6832f17361cdcc494a7182ba0c4a002c85f000a44ec60d8c0b20f649f45fc806b0626056c2c78a71021604f440093750e8617fc3b487791831) (ReplayFast.packedGroup 6 0x5e4423d4a038ea65ac2403c80711e127ee1b289fa92fb14cc9384913922625f24fec533103127ee3c486a10f8525f64fe897d13f612b444f89b693f70eccab38a22936f0ecc501497d93f61604256897d0236631a4bec3b30aca0c944be89a9136e03e41b289c12319244e48989fd254e247c4fdc9fb11324834256891493fb0ecc1b189fd095a49a4501d567142128069d993ae93fb01ec40989fba2fe455c1d992cb259e03e44e0c715218d26961c592f292fb508c4d449138ea614bc2bf8ffd0766559c1ca800f00424504082835709d2151c795814b0fa512b61d9800f0042353cacf836f8e6e041211ac235095a27041d9832f067625f44fe87372b3d08d69d38a03095a27044fd823506de244a11ac4ad138208d49d38a032d3228044fd85232d9e225c8d395b5134a1dfc08d98c72b5627f2c63c52f0eae3ff2c60c52f2f455a669d38a0313f6483444b91a7095a27041d995ad2ace27f29d3d3a713fa12b419d89c0a8a314bc39b84eca74f27ec3a984ad13824e9c4898325134a14bcb7953a7895a2c444e04ae389a251224f4c4d10ad21a2423249d7a732254e3c68f02895b4e9c4fe84ad065a2692256d3a713fa51444fd855f095a28049098a0312671d1457144ada8a227ec2af98c112fa4e9c4fe83b30f065b5495d88990e2a455c8bf92cb1b961e7c07c80910cb613b4277852d0ada275c4f4833d095a24cc4a9963f869a58faa28d8c112fa0eccacf873d14021594b4c831302b6514448958c1a74e0cdc4fe589d8ade5f7608284ee9d5f3aac1668eaea84307a4bee53a78766559c2978a01274e1cdcacf84ed13f603e4a1057a38eae5bca9d3d7a313f60eccab38a010a5e4e9abd1c3b3001e00840828d4eade7160408d8ffca74f15744be83b3001e008408296f3274d5a661d99698a9e353c48e652b58a9a146a85cc51f256919b632085c90cda42e4ac04e179c2e085c1088faa9c2f388c1058e169b3715246cd57299c8a5ca2bbfc6a5188d5dbe11b98a4aec315bc273537582164dd233bc6830ced5c3e02182eb03215a862998770a74f483407f93a6ab0708ac16f95cea9df0e941d5814d2cd5538e1118daea90f033c7465439869a0bda9fdc4bf13552d765ae926e9abf033c6af53c380fa538ca6b53a981f2511a8d4c789269246a4a934f0b9e164a9e1d99566a47b22648ab8dcaa35b18b437d4f0b8a5e3c2a8d0c523238541be0e28f96971b07b4a1c81f6949f06b48544965a34e455c7ca91a0927f0a5491e49018f125a82150c2a1171a0c4c0ad8325053d0a8652787870ad624049538965169256bc29982a1127e250439791ad2ace1cbc878906f08b2187c9d4506faace1cbc87884590ee2421c3d842a1853e4a9483d82a124ca41ba480cb8d027624041894b8d949e1e1c1898b8d27862cbc9fd833716914f0e5c693c327f72e342e553c386420cb459c5223896e519a837c0a9056238ba527c787149e41bc909878d225a29c28edc78d2e1d41be8ed829f067641ba8edcfe914a249f408580b5092e214c409881722ae1fd48ed8b750132492409280e2a3b741ec2688b6926762e2a837d06f23b62e3c2999760a3b7484cc64829ea0df4b7c5c7916b0a664a340ad8b3d065e0a7a7f4c52b30fd3bd6299928c9a5344548a1807297230f6c25186a129de4d825c6d84702b90af639482bc956b41bc9d24a4f8f0e293c55a4b7b8d8a4002527ca4f31912ad63c3829f308e1e1c14f831312025e2c0858ab502162ce407f93f70ff6201490b9249313a2d92527ca4f16f52dce1a797c4949f293c1ca8b8d05620a4c5b98533251a476a5c6c33b05261e241b683950f7a4a9cafc923d108e469c92787430f765ab46944b898a662e0e3ab977e96e70cec5c34a4f949e2dccc18829e96e7056c1c2948696971e2491e4a4f8d461b2c08d87bd0ad615ec5a584972b5e293c14f836d052a0cec25e831316ca05340a2853105623fb4b5a976e96971a8c36587bd149e0a7c1b6829516960534158904530d23fa25a5c2b11e35293e2b5815b0b2e61a479d478796962e441ea8b830f0e2e343a28abb149e2dcc5bdd2c9053d2dce1ea8b830f0e0cec5c64b4b87aa2e0c3c38b8d06760f545c1922316960a7c9cc8a4f2e4a0ddc6c0881710fe49f477a849702862dca5b3c3771e5d0f561ea9425149d2cee004819887ab0f542af920d1132455c8ca8b3b24462d2c4b3c757227d0f569068897234e2e341ea93e917210f565c683d512cb0cec14f43d5a786488c5a5838b171a259c4b2958316ce2e24a0382a907a92d9e9118b4b07161d7c08d920d11461fe425f93fb0d3e1a94c018b7b015e582cb948b66a7f7488c5a5811b0b022274464889710f21b843028b672c1643b45bd83d927f5560e9e1828324462d2c1c5896712ca0a5c5c483d5280d4f0e9618b8ca447488c1908b3aa4470cb45c693c31706483444b91a70a5e1cdc44a9222a7871e1c1968b8ca593056c18952b38cb64b22911d16f1721487602292fc96e75e8c5c447bb8a665dfa3c3c78706262dcc0ae47878626056c527810b24fa631c3c38b6725824f0a3c3c527242e4e743fe8b7b22ae130cc6047858dbe1e143c387ba96e714cc911829f318e0c9419c832f16960ab459d875702360d6414983612566211c424883b22ae3e54916834516e61cdc60e82b72b3e1ddc90e9582a447))))) (q (q (q (ReplayFast.packedGroup 6 0x294212849f0ac648b404c8805101621cc223865b128211dc4f249418f0633bc4224477aa4262b220cc0b1035608d423b89db13c2230c44b90ab12821064487494193b627842af932b13ce230c193899f0ebe4b7c08d838b13ca1e0cbe54477846a02c423b84a10a3e0efc45188512bf124561068dfa92273f1c7f3820f206d10862b2878307660edc3cf865b084111de0d58a0d046a0f6c05884a5017257e4423884b107621e48d3886508ee3064ad68ac90a7e285449a869f0b6600742d68017040e03141b08293157e579c48a895b07760a940d68e7104de2ae247ec499084a0f6c96248558cb63a4a20cc0bb2d950eb603984188167133c3449864816306ac4e680b1138a148411a84a9016624b42af858711461fe44a040b18162138c4e8856b0f1a2b8c42a40b1846a274c1d6878909c6274495280b091ab1d143c4852128991a9e6a794792b3d0eee1c59802816702cc1d683bb0d4e15ac3c68855875a06ac4e6857f1e0644b4196899a8d4f2744271c783076615946a7959f01f2138638a917a877b1e748bf88d4877706ac4e689c5046a02cc4e484ab0abe21541d6c235139212ac0d589cd13a61e24350936111ee47841d6928f13890eb611a81ab139a27244e986a10f124d84479886511ea21fc46483ad137623c42d985ad0d7e15d4007801d20f626f405284250132158c675886c875b12ac292860507b62d72059c1ab046a244c4e689d30e8a1e2405989c5095214842af944c81671e246b680b193760f6c47e857507660eb4007801d1cb226f40528425093e02642b18d4f01f2492440288792cfe211423b86ab0d4e13842718ce9016202cc1dd83bc9adb0ecc1da8d8492270ecc1da8913138a39646b68d858a62134cb9b4d6d937a0264007801d014a0ecc00b89bb1a9e567cc56807505de01ac6b14ae395c626f495289bb0afe0edc3c6856b0aae08d4007801d002e5d3c04c8075018a01ac4e0c0b91ab9244e2af8235095206ac4e68855865a266c2c1801d002e0314472890d0716046c0b38156860f0e2c896811b300106ae11a800f0b66007400b891310aa1d4c95381ab09520c1c4e8855d25ee228c3fc89c1040e031405c88e5121a35cc07482831b0a4f741c580751ad9361697b88a30ff235cc0748297139216b400b81ad1b0935ce0358d730a6a26ea6c2c62d25ee228c3fc800f002e03a414191ab2ef935ce1d983b500c601acbc489ba938308d425492f711461fe4496894180d222a605c975a860f215418387530afe14bc7fe4307801e005c183807510aa08d40d584a90ea616cc00e85ad0b4a14344a08779138218dc3758207018a06a44978d9911523692497c06b00d224ba4e0c8550ea6250428687790b6616b431686c2935321e460c430790aa1d4c2bf85351ffa0c1c4a0c021002e5c943eb8389023d0c1e42a87532356540a163c53527c106ae42a8753095a244c11a800f0b6e008400b89c512820e24a4d855513820b1c6b9853503564f8403941ab8a6a26a41d983b50b5a005c20e8631126a06ac0348d9d1b860c1c6da4d73895a21543a98913138a08d44a08389293615544e089a9001e007400b807513b601ac06280b906e235ca4e0c01d002e046c062815892831d4c2bf800f0b5a005c48a89410d3e5c943eb89a927e20d7c29a81ad065201d44ed8143126a56445024941922a042c05b8853102e232443f89411832276c29a944f27ba1de450289350bfe12ac86f4941922a042c4d493f106e614d4a4789da92071e342bf85711e05240604b927890ab08d425694231cda12a429183bf112e469c8b793f710aa27046c28901076626ac4819567318226d2481c91f1222240c47dc6912b6d21566c28901046a39b425489c1095a508c3c483b3075a007400b855d250e2504061815f11f64bdc4d588991206455c8bf834d026a4b2c967879f1cba3c9407d85c5016621524a0ce6d0aba08d425694231382361425485b700424bdc9b9889922ae45fc74182c713564b2c967894101f21c54a1c4e839cda08d425484ad284636141c2811b30960adc2ae92f7112e20eca2c4d85846a39b42548913095a508c95389d10aba4a1c9b9890d13365e8c29a8d851375240673682350952156c97b8897095a2404a114e6d895a26dc2568235284639b4741518d8e6e4792736c4ad0a5e39b4bd189a89cdb12b411a94230d9316dc01082fd058e08d42d9801d0b5a005c05c86ad0d9203140d68e6c9d0712b411a800f003a005c0618915016e562c74189a9218e2814a278075231a276a863c0b70f12431a4e0c235095a508c4e09440a18f12ac86349c1801e00849d981052b5612a497b889922fe0ecc4e091c4ab57261441e88dd13522014855958b31822452a20c4ad136e08d425684a9254e264c9d99318a8472854254855f23ee4c6444c899722ae04cc1d980f928a13abe00780211d5e45040824eaf8ea615fc1d9852f09d2151c3e9949b070e4fc2755ceaf059e3aaa6c2c3b3094247dc98c95670a5e22644b889d122ae36127acc8972c353a0e9d29189102626148ab83b30a5e361639b8d8509d939b674183011cd93d36a7889509c2f385c7ac8f4d041a38129b9d37322dd13c62ad84250aea02dca20972709e221b29d9c55f0aca26da9d3c1d1037e3e5a979c56324e3042caed518d80d635da863c81b11f2205c43f86a106f6) (q (ReplayFast.packedGroup 6 0x45bc3df89f3015e0d7c4d984ff0ae2046c23a81590a724c644d58555131e258c1a7873d0f71048e09080b10356030c09b8a17046a0f54506855f094e4bdc9448897144242ac909812287ab2b2409041378242030c05881ab046a04dc1ea8a21274a42ac44b84e30a0f2b2450644e38a4647dcb0d8497289227ca1eac13b12060f5448789f3141a1564a2b4137818606ac48d80c3035602c409097ff14421e2411a8575001e16cc2db80210b5a169427189b3070a141c5b991b723720414830855501fe48e44b1958f2b0a27cc2128563026e02744028cdb1089141e1c2815b141a12a44d5983f12c5138e0d580c301620484bff86c914410eb6153959c824748844d941218356030c50f82350242138c50641218f060ecc291920d1132141c46a89f2818708d405880c30a42157c09184a70b0e225c44c91a722ae1d9c09091950abe0ecc09980f90ade243c277873d132d048611a80c301620eb4091855f0a42129c2c3889922fe160c0d585b30b5a1694444869312225d04bac949512a225ec1a6812105461b0c26c86350d9d2446444855f0a42129c2c3889922ae2782444c55f0a42129c2c3889922ae2224099855f0a42129c2c3889b10ca54744f28605024a42e2444c56d0f062222487c57f13a51d9e3c491d482470eb405882350186048c48b890f2ffe1d9c50e490f875a08d40618a190f06243c46a89ec921f14841d9961b0a0e226246ac56d1113483444488988247157c29083b3076e4a24bcf8a1d112e2264855915722fe4884002921314321e0c6e585070f3e02444e089ec8187030c0914885900a42ac9c440c38186138c058857b0042007400b856715925664096815b065a26d41c2811b018a055a061c4e3046a02c41d9800f0042007400b939907aa247c6a7959f020a0bbc06194648d7f353cacf842181f21c544c543d58ad615ec4eb41238b660eb450280b1035608d42d683d5110a1afc50a87890e8a1a848ea88f30832219429482350aea59d46c4912513b6355493783db024621aa1eac23501620eb41ea83b3076e28442b6842111d220346e592cb012203e48178466884315943c183ad0f3a108438a985c911315941d983b722ae45fc09a92b30f3d0f562d98a050b4a27ac212849d0ac60f5450a888514221a4c3318d5911110f562ba878926d50eb61d683d5016208d41d9800f076e007400b88d513d6243c0518689122228442b8974706a21ecc03a89db00d61cf40078021020a261407f8d789223243c04883b71b96202c05987f513b602e4838490f8766003c1db80170ada119cbb884cf0d1201d44ed895b00d6025c6b448d587aa0eb40588235001e007421b8099093e029446a890f08322842487c49f0132158c21285750f06372cb5e88050cb619acb3f895b0d3e0a9c37d833d0c5e24d246ac00f002e01d426a89db00d63592442c57f2ffe1e342b78f028ecf157c46a41218abe22648ab919522fe225c2908575076616cc00e89f712f61e0c95d8dcb25961c543cf809101f213b432d852d13aa0f6c19e8931121e080c4a8821b042a34b43b381211109243e1a696b88a0f45fc8ab855f0f06372c988879f0882354a1eac0b1046a243c2af85210952161c44c9157112e42ac1d989ab26324e2428383d525764c94965871501f213b4277850b0a8e15b44fc949b1221141e2b7850687ab288c48f899307aa0e241a682a72b72580c49c83291369141e4ee850712425ffc4b4899712a71cf4a21492192a624824e9d7ff12a527062b6925e921f157c11a88d5895223521d6c3ad001e005c03a8e59003a02944e980b1046a279c189815b0186243c03580991381279e48889d502b6599a4e9c0b102760eb472c89d3003a0084096857b07660edc1da80170a56353cacf8567315a2b241779599074a0e1c08f888093a702c41898e59001e007405283b30b66169415382a90742080c0ca810b1a9e2b2407c869b22720ddc7a643ad8766003c1da80170a6235b426983ac8163274c0584419801e14b41d9841893c348b44fb49dd8766003c20cc0210ade277427440b1816206ac1d98419141a353cacf80f90e2a2b2450f898b8aca4b2c40788eb2389106629683b3001e008420c80f9131615bc4eecab909cd262e2918589143d106629683b309d213b42ac856f0e2a48348e38a1e816306ac11a83b30832279c058856f1316274c50689e1094e147cb85889922ae157c98c813313d2263a4c5c56f0766277450b8a050a4a12841df889922ae157c98c8133131627a607c93168163279c20c80b1035627a40d5823507660edc19d8a0d13c2287c25390050f06157444c917f292a1e7c4f9865b0ada136c23249e7835602c44f3833b13f52b261d9800f00422b224fdc3b3001e00844fd8ac99a9e567c55cc73d020927ee50f832513661d7c19289b30a565bfcb79881300f6246a444c7830aea109444449e78356106405889e713d30cec50b49e7816206ac11a89d3144260bc4fd49d3867602c223bcf811ca608447ea4419816206ac11a841908ee15d4007801d002e3964052833b13e610942b189d3013248b450f88050f06211403a806b1989274e72c83b32b3e1cf4c56499fa98e57e24cdc4251283158cb5e4477883202c40d5823507660edc4f0847713ce0d94ad697af11e20a6c8ab8949245a27a44ea44778aea003c00e8e5913aa) (ReplayFast.packedGroup 6 0x3bea400c5150fad13c63c684f1177620045ea8adb8abe12ec47248018f1a13c45dd852700d6042c195899113262b6c5e680b727124d54400984f0f462f7a56dc78d09e22eec4338bdb0e030ddc0a1462786ee488a278c78d0efa151c278907b0a622f142c8856324e2131c5e644f18f1a2f542af832b0aa23604855889709e21a7c0908bcd02fe2f6c25f88e489e36074380432b8f1a26444c98397175e151c1af838914c60cac1ce8d81102642ac8ab8897245a2f142788bbb28be189c56d470191862f7a278cf9b17aa51840a18bda86571e349888bdb0712298c3e6835f1b0202d419590ab112e13c45dd8f9b17aa219c5e680c7094a4adc74344f18f1a26444c987930f2a15443be854724623c04bab8bd5179a1c0427884cf17894c463c6838914c60d7c4c889931b02488c8558bc5112e050c5dd862720f62b6e5ef88c317a90cae3c6835f0efa0e245318d81102648d4af387872156225c1c38b9f1322264c2a3839f05462b6c1958bdf213a189c5ea8f9b17754ade2688867178a37645e651af884a48b46a3942e872f0c9419792b706c246bc3c6839506ae2e641cb920ca35f0cec95b839520be4adc3c6839506ae151c84e98c50a8e4274299875306c246ba240c5470a66164484e87530f2a15fcc0e8e85029212028d7c57f203e4c440a5814d26e50e5e8d7839707314ade1b092b68903146c24093c489176074313848aa56f1e341ca8357203e4adc1ca936aa78b17d424592310d854dce9b9939da0723a3413d8fa0a6e744c46aa536b871605729a9c7530a664ebc99cc5d10ef135163a987930f2a151c2bf971b0a5e4c6489e87330b761de42f892570296351299bd2cb289660e2995c52b22254c96a1b92cea633008400783b3020a4f52792c4eb09ce3c941d985d32e36495a98bd2cd1f414ac62b2877d0a8e455c8bf813325621e72953d0d70bbe5f021cbc795072e4c4481c825d04d24a9c7e353118f9a407a7f2cf8d04f63f92970c10b27894b66ac39628a58b092ca3f8786a56f1e34b6052b39076211a953c207010e3a32951d7bb063106062e481810cdd162e2e495790b154a3e11988b6a4f30024103525f841254fa91cc5f7035248be00886c6a3ab07bc0e982aca38f05340b051b7ae66183a8d2c5c3036e17a430751a18dd652ca8c9c6470d853f8e0ef8ce29e9f08241078e1521b6377270ccfe31c4208547d44e079c0e085c10d820d1e9d381e6fe8e07041638626fec20f043237f28bdd0c92cc2139a8bcc2a52ca207ca892c2d92ddd44763bf91ea9ee73dcc61e50f186722b6286fc59f0b421b0285cc017003a030283ac14d073e05723e7c5150f9e1232243c57d090e155a7b9c33b19313b4e04380c09d5b0e34b4683909a7b34f475682d91da53d8e7b18f72926324c40b1506d896230aa5aecb5d17b22f0ca338a60a0c33afc0928da6a06341d41c650058ad215acab543bf877e1574ba14ffdb11640c27fdc6bb243d247e14e891e915b01f424188ac9f4b1bbca594f9382e65fa27c8c4b526493dfe73e92a29b9b0a5c6e64ce9806633a24f6c56113d93dbe293939c9e0b0e247824f5b8a5660827acc75f1edd3d3673e97989e87171cc0c45cd8b925fe21e1c5cd07853cfe77e95829e4b1d4cb5046b388621aca77ec2df2f491dbe383876e9def157cbf14d79876e35e2772d5650161342e119906c848f091c685408d811a5a92749c56d21e13a46a9580b09d074adc0584e7dab1202c2736c29305120a7a18dc3b3063539ae29291929c1b0a8caff4df58a4e4d4a6f5c0b92ed92d462558b509bc315d4b3f4dd5800e594a6e6c0b92bbd36d624e95c69b4b4f8cb924d998ada5b826c4c0b92bc136162b897469af35d8c0584acd86762b326b6c56b294535962b39696878700cc1e14d59a45e30626aad46d035a017c42d46b78eaa187c9d843c9899e46921e3d72d0d6e10ac84085710d0a515423583c9078e4ed495792389aa7157c7bf4d39896a529229fc563128214fcb7b922c9a5b00d49da4cef806a449a675d8a52a0d33a62e694c102d1336e020846129ba4f425fcc5c920a503de17180f721652e4610c821b1bd52d765e184b717b12b8e77b81b9038a3b92567cacf1bea2b42511c56d2e69286626b959b09b5074e0e981b3037207047ad41d383a607140e68f9083a73cfc0e98f42942f15c41ad49fb8c9a44720c9c19303221684a3549e9ab6227a24fccde7059e37824fbc5c92b0127ceae686fa93db127c5fc49e982aa279e09581fe93c3098c1308e9493af275c7d282691cd5275e13182611d21275610d89d504c609846ea49d59c1a09a46e649d39f263fec13d8e7c93832b5456594fb15b926d608d9668931f060c31b49859e5a3c341358efc92f7157c69c4969a9860afc78f493587064cda498c56b02ba165a490c50b24c1247e04b80e6922f003c00b8075003a02944de91791375244643e88f31721240e27382f109d1235617282e709dd2226b3c97dc8d9f0ecc0078021020a59e427646c980c6038a271c6ad26c511d604c8e5487ab12ac970436f8a3e4b6443c8f58846b02e499d41ab8766003c010852f0ada139c1b781378ada4f52091c37f234104862af84a9016e030eb898b4f267102c611a81ab0162030c0908137142e048c48d83d5141a129cbff8a210d421e2482d889710f2469cc2697c92b4a))) (q (ReplayFast.packedGroup 6 0x1e342a380b314b623fc52e923114ae02e460c887b246e4caa47fca610aca151c95d96d50e2a22646a291570a5a04cc52b80f906de13bc18d8a58850b0cacb928793237a1d7c8c540b3866e0cacb9286b90d3e041c2a38a9d016648c454780b911ba5b0c60c40b38f1a1e5419583872e4a1ae447f8285153a154455189af0942126c54780b3152d0a161ad8a4d0402501c0fd8a37050a3ea247fca9d054e031c1ad8a4d040202e40fd8e72863f0c7c47f451f897e147a845c2cd1ed53a2e259908b29292806c02825d1e75147e2b292f725622262240c7150a3e5e3a1cbd661254d0cae1cb848114022e4c19585471d1642740ae87530f2a155408d838b02b256a4c5d4e8b94020e5c5d4832b1d16041a8c5c54726a928061cb8107090228048c58beb02ce4ce29adc1a306314ce646e88052156155446b8d8114fd462ec22810694030cac08388dd101e23ac500448189021e4c17e82c10f1a0d5c8c544818656041c1cb848117523a2e2978d45a56252d2240c32b0a66151c84e839712de25c43a9878d06ae1e4c3ca93390b7605749ad8ba71a8a2e944fe8bab1d160dc405c84809d171f340a68e8aa6b71d4c1f486bb213e052cc0e4d45a45a202c43980990a8e14cc3a993390b22125c3c9878d311e371c1dc8d452f8146be004935a999f57d4b27432b8f1a0d5c19589ac8e3b203c47592428aeb1594916866301325762195cccf0f1a0d5c0838565072e1e4c2a3832b175a2eac795852b265603e4099832d101e2e4c47591c5292a1c545d296d109e262ec0ae432b999e041c1cb85470a56164424b832b2ab2131c46e83372902202c6168c390fea01ac4bc432b999e041c2b2832b20f615d4474880d232915d60838565072e46bc9b5871d0aea31029b5c3970aea310a195c547072e041c2958591092e165466784d702ba03fc46e88090ffe0cdc6168c43242e0cac08798bb17dd46bebae8c38999f1e341ab8107072e1e4c3be85472462219c667852b10320e5c8d78575066e310a8d7c337187115d62ba878d06ae041c2b2877d235d333e2b28ba7174615d493e932b09a203e49c98ba5026610940358805199e21129aac52f26714d061da80b121721ae424a4e8b8d4a02e4745533993ea1ccc3b84d458a8e42743d1838b1a894c46ba18586a5e70e9c1d482a306b54ade1c3986724e312b43d14969870e1d7c4b451c9ae4a1ae4876c3870ebe155408d896902b25fac83b41538aaa151c0a994c30a1a539a792d33922b53186b7d89f50df527fe8e4813e93eb174c2e884e688f70dcc60f410788f6041a08cc32114e9041e08c81070f1a27d44ff8321182a0e1cc0e8a25866e32da4ffc313020e5c9408c80ff13fe60741ce8d451da927feb92878d066e0c8460f49f593ea04641cb878d0a8e31340ae909d066e315a4fac107023227d4c5d878d2f0927d69cc8119020e546c1c4878d303a32dcb928993865a30524b4c11b062911fe2aa85470a5e44f43bc85ed2121041e23d878d020e283c5088397189a046423f93ef123b0c8460a448b85720dc44b4447f820e1e3423d8cb7066e0462195c7c90f9a1a7c3c9878d0aa2151c2bf911309e25bec1e7846d01224b740978105100a03bc83588790a3602bc9a041078f9204641cb87930f1a151c2bf852b24fa122c99584f10b3e5bec19581072ab20f3c4fa410781fe1f243c6891d0ac6465440487ff020e0cdc6554107898e11fc95a8107066e485c63d491d990e30ec43384c72732324c630870115310cae2a3852b09161e343c9932b09e25bec2cf832b0f921a7c08c83970efa15fc238851709ca264c4fa8c3b273224724fac52b0aa2151c83d846d25ba041400980ef2799247648e8a989327158c6f08805232924760858b4f2d2a201429c91948a2f167c2a394e709ce004c07783cb279913c62a3878d2a021b3c3e487930e8247c4a7385f501de4ad2245d27d0a5604643e687930f1a1df42a393191e4a1ccc24593991326145c27884d1237a27d4979891c9327131c35d84c3315d13c623884f093230c84002451793fe0c849f78c0e89e3151c98c87cd0f2a1b0c2d787a28917151c3e6852b1e4a1ccc98c83130f920e5c3c9878d0aaa15fc1ab89cf21221aec2fa8c45256a057405c848102360dc45f8432b88f6125c195848b24fa1e342558cb289170cac23d87930f1a44ec6598a11141e328435d84970a8e12f425b8c71191a28949db432b892e11ec3c686b9065649f4650432b894a125c23d913b093e3a443c9878d0aa2151c5078c8d065631c223dd51b02310caea1d91bc82330e5c3c685550afe2ebc19584f114c64e645ea81190ebe046c0ac80af09161a7c28b8bbb13222f3425491f7112e21e423d83d921d926463c68397175e0cac2788a63023215549cc8bd502360564245851717761d7cb0545178d3e02bc3c689911326151c0358f9b0976225c45189ab10f21fe43c38c1929c2038c5e68bc501223694241868f25d5122eb9281198f1a0464c0e8f1e82331e345cf83710f1a15549cc8bd50abe26444c985510efa122c0ac906b0a1a145c08c927123ee225c44c883b22ae0d1c0998135245a07e407c8091178a023c5118022a4e3125c254848f17993c7eb318bde9df75ca47cd448b8f1a3bec0a487c91322264cb318bdf091614bc95a4efb8f1a15545cf87930582055478f92cd0602) (q (ReplayFast.packedGroup 6 0xcac08b80b31342057c4d189ed2942578a4f6cbd914c22d740a1907b17712686195878d25e51e866cb811701660cac1d4815f13463fc414b89ec844b057c1d4411786561e4c3c6811706b60e841cd822505462b8c160954a84530d04aa2419d9ef20b2c80841178656045c1af839f05066014195411786561e4c08b89a1033a08a457187a09b2f0ddc1b88a290666294a571c7930ebe58b4b9285f70352004c08e989e93db57bc5ec419d833a3caa250c5652d924b3a0cec19d0f2a27b445584a0959f34f4b2c8f6289430cac0af89a30f261e342a3932b2cb212824d1c533134527b619589a1033a057c08b87930f2a1e342a3927d0b1e268c99591af040e094c1cb90d72b3d268e2bf87530f464adc9f849a1822e02cc157447f86ee3c8a08bc47f022e067408387930f1a057c35f83b30bba1e8c3a041178f2a0cac15182010f26045c3d0c2c10941045e0ce847f02be4ebc2a3875f0f420c54286811729cd1e863c9878d0a8e5964995447f8f2a0cac15182010f2611fc3af962d03be3c74b2c8d7f024a3a7a23fc79506560a8c100879305823c720cec32b0712151c2bf819d050b1d4cc0e931908fd06760ce832b27320e2408387930f421d7c14247a186560e243eb819d020e1e4c3d089692c5a5964663898d9daa249e0928dbe8f434e641c48793050b0b043d082a305091e863c982c107121e5410084a1a03e3da48054285850a128480598452a711286a848b9c850b0cdc80f900b05fe0cf4565419d86561e341ad83a1044a0cac1c4879329860b14aa540b38f420a14250832b016647240ce93990712041c07f89070642148c4d789b30a2e3e442548c052aa63032483d53918260dc499b47a1866e0a16250832b016647240ce93990712041c3d0828501f24b2c8ab8899120e5b54493490797a6148c8fb8f9109522f0caa98bca850b0a145e985231f222f0c34087930f2a1e342aa85510a8e444caa983cf226e142c28684651b2e1f5c0ac86ef2fa24b347b28d92850b16942cf879305821e543c685550a8e444c285850d0a5a1f5c14281590d725f447b28907124f0cb45cc49078aca4aecb6a90610e2a2264a9b9157068204cc0928dc28f43067419580b307121e342a388890a2f1e4c3ca91bd29b112863c9832b01664724160819d0f1a169c0b8971b0e823aac4c6832d12d5067619580b327320e2408387930efa60748e486b90582067428b971b11ba20148ab883b11321e844d389a30a4626bcb0d84a1134244dc4ce47a181fe05d40b982b9240a3acc1358eb68a2f151c3a9832b01660e24c0e87930d7202c428b419d865602cc1c4981d0d7202c43a987930a8e067428bd35523790c7e9da800729ad067619580b30712607435a91c90f1a05c44b58371033a0d6c1538329124e18b4af6419d82e6501c0ce8f9c8167041c3c9855101660c7c9a0852f0a2e527c3d0890522451e861bb91cd2562204a28bc31f0166041c8ef83210a5e15449a08793120e448a1f2c4f72c2d0c7e18f879301660b04083878d0a8e0f949188867265649f42688acf01f246bc66780a92596424c40290ab0a2e527c95392212ebe214a28bd2cb101621cc28b87a105720cb47188a4c8f4328fc53689ed14d5145e965880521560cdc085813d2fc10f96059810707ca4ce495385172dd22e6228bc77d06e64884409923530720d1c28b983b2839145e8dd97d887cb02cc28b92a706560a9c18f80b30a8e1e344448517074a0d7c08385650f261df4839813f0f4203e4409874107ca13bc8ab923525aa14b4b41868926424f4228bc32b054e0c7c059810715c661041af83a4863f02cc083878d06b60c7c28b8acf2673477c571c32114e652345374acf8a8e1e34444832b054e1e4c918852b265649f426883e5235e333c1e6967c8a2f151c3c6831f0a2e2226010800f0766222228bc31f01660cac3c6835b054e041c2b287930a8e145c284850b0a5a14ac95387a10e820ddc83992d501f2588c122868909de0f5c003800d007646f48f887d7073a2e340d285fd15c61bc456752d58f261df42a39073027e03e440984ef22ae48d409a8347012207e412781712e2a435c8de95d32f251e8615385650f421a0c1bb877d0a8e41cc09f80f9102613bc8ab92350bc204d41a387c9812260aa3d0c59f0f261e34afa85d12bda069c0e98acb144e2b648dd8ad48a2f0c7c059832b0f1a0d6c15381070f261e543be85470afe444c8d7820707ca31843e486b90a2e1c54afa87a1254f294c1968a6087cb151c3c68793222654043ca85550aa215fc9198741237a47c4a7384e70fae002c07788810be20f94bc983d6863f0cac3c6835b054e1e4c05981070efa151c98c852f063e448c00f817102ea539c38a89050f4315941bb813f1026455c8bf81350f42024432d824ea247459495f431fa3be1d4c3c9877922ca18b418f890681670cac1c3986706565c942a893410ebe1e4c3c68547237a02cc2868f252246444a91bcfe71d1a462e1308fa0a2470cacb9287930aa24d048de875f0166143479281170d721e342a3857f0a2e04144fa95f5006e448c15481f6a2470cacb9287930ebe02cc08e86b5070e06a4b1648ff800e4e42142c5470afe574c89185d109dd02ce2a89341050a02cc1958107070e1d7c18a82b706ee4b546c040b386565c9435c86b50d3e0e1c08385650f26) (ReplayFast.packedGroup 6 0x4bce1d08f609f93082c7e452e98bbe4faa96ad0b5256f02b40ff5243a8f23ae27eccfef059e3f62160c2c1057e16c4a5e520785ae3ad41098ec6a40b03dc2ab4ea79d763ad410c8ea6a3ef3b2ca9a82d705b63d846ba9002a3bb0a0c06f80d31ba5391e72382191c094726141954f0432085c72951bba4fa159c295857b228601d426696a7081a353c8d797ab2921466e79c83a11ffd461e83b834d074d248649092a09aa7042c2918d52a2e3189c586516180d628b2245c48b069a3caa8a4c4bf2806416a891c4bf22c2416a2e8c3110bee1742876c75f02360c648e5958702ad1b8e25f86e2a1c70144c0380c49ccf1a94733448b8916435e1cd8f2aa11b15542a494b89f5b16ac87147b98ae21ee25b3c8e9101a04ba571c4bf096a2c222e8c1a703521d7cbcd441d8ba21072245c2a3074e08dc1a8908d091626d45b38ae319923eb2571cae325fd3eb67bc819d05b20b5c823910d1db12d9e5b38a268917122c7d68ad88917122c7d68ae48917122c1918b2889170c4c2458366a11b0a8c7979077211a1d5c4da8cc915c61f4a4dad4c30236055c4da98a121b14356033962ea11b0de41b88ae8a0ef1d4c03387d2a0c315b429784e6982302e460850538b8a4352403d17122dd1476403916e86cf0d9c519851d1451217e2ae949509664e0228ec3210a46289c1968a3722824b5c51d436790be0d9c28e8b11865a2c72501d2353071147642f83670aba0dcc08898a9244203e440990ab22ae45fc44b81352daa15743c192cf257a5e5c3cf87150a3a10fc8f38b0a90bf0d9c57096f515c90d9e1b38ae111b22ba43a9885f1596019c3e9835f3081217e46c914115d10d9e09d836706e6280cb78885e94070dcc3c18111140648848c398a91026270407c923530720adc297873705ee0be41a68cea94074c34590485fb082450456a436794062c442b2885f15e245241b380f9103623e4ada8b210ea6414c58d96b10a8e4d542978737183a46ac8b1505386ce42ac423982890bf47e40888373315203e41928af90ea65ac42a3885e96232b845888ade90bf14bc42f4a03a0a62b542ae928714062b72829d18905922b842b2928715d2280e0338a029f5b0cdc1968aca8f03466c4d146438f02190c3cf4f83ab2e41627b4c5332ab13d767038f5d1f5a08447144f5f85260db4c2f4f238c0a12f43704eb39c6e3dac1088fbc9d3f0b2c1678f829c630e6c4774d97873a23ba678d73b2d3533861b0837106ee299a5d9cbb31fba0b2c7af4bb385b20b3c7aa4a199c3e0b3c71649a38a6a1d4c97449878c2647ea4c0c565263525deacf9147221525d6424982892e70144241890692d70b9cb0a49698d9a33c249ec6cd26cd241e04380c491132224482cadf065a2bd2444c32506762b9238ec5c3039e414a389c59f19c1198639087128aeb135c50c8457089a589a28fc0031bf23c341088eee89e315b492343bf8ada4baa195c5d503ce18d2142c7b70ae20292112c5db048a436a0a9c55f211a04ba08fc73f09d5045e2a885472a75041ec2188e881670cb418a8b9880cf0cac03380b3070e619a059c0672e3605d40b880b30656041c2b2877d022e261c4b58371023e2604903920d120a225c44c83891076455c8bf983b026a47143cf893d01221c5432d8153049e0e84129411f803e00543c9878d0a8e15fc9cc8905023e14ac93e932b1a9e1d4c0a1851b080a25d208bc0672e3603fc0b881772fee3ac2033c067020e61141958547050a045c98c93ee822f041c0338565022e50dc92141178aa2041c1958067050a477c1c3875f044a045c05987930f2a1e342a38aa30a5649f49959725247e13c4199859f13ea28dc361955920fe433c667935d03ed0a161128067020e159414291950aca203c47583212486477c539428580ce041c2b291dd0e2a465440796cc844b019c059832b020e151c2bf838927320efc1428224877f4e641c485650aaa1d7c4b4811b20ee05648768021232a02bcb0593ef10161fd419b984518de4cec6584225b08a03fc2b291950e3a241a033c32b0a8e15fc1128389050a08944d1832b27320e2408385650f2615542a3806717a60efc286852d02b22ed4057832d097a01ac99d8b990fe21fcc4b4917f10ca59649c691c4877f4e645e987930f1a151c8899659065a25a45cc40678a8e1e34444822513460cac08383890aca1e4c3ca85550efa151c28f84bf0a1a147429685750b0e0efc0ac88991136228c32e8661015e455c8bf88650ff204cc09a91c5012603e407d806726762ee2033c71509de1c5caf8897712e62ecc14b83cf01d216ec2f2806693470cac9cc80b3020e15942a38bd1241a226444d915722fe219409991c501f21c546a291dd0a5a2f645db87a1897657c225cc4b92f39089608b80b3065608943d08a0114bd1e862a3877d0f1a1e4c083832b044a0e1c3e689a30f41280614b89ed9e360e747f349a3820e0d7c2b2813f102645fc8e2871523b91e862b292a706be04fc4099235068e0d7c5008d9702bd089608b80b30f42268c11294a114bd089611281070aca1e4c3c6854713da365e99580f920e527b60af83a906550896112832a93471e8408b83770656268c112d2b70449268e0598a5f052e0cac53082250656041c3c9878d0a8e14ac99586bf2e4a13c427289f52fad1e863d089a186e20ddc52947a18f42)))) (q (q (ReplayFast.packedGroup 6 0xb6c1678eb69bbb2cec70982cf19cd350e75d8eb504363772673cfaf1c36086c7e949f9840a0e841a8834f1a86083c4fc8ecd1bca0b3c9748ce693f31eaca3789f89a33346410682151d8d34666ef820f1bc9339e7648de7041e51bc76e4995840a0e841ce8351069e2cec7028de3132a339c68c8e47059a4ba47194e0596760e841ce8d751c5a391c7248e051c45391e59d8e471c933f2c16d8eb89c8f381468c4e2da1b6168cb2c4e23841a085476282251fd53816702820d05b63fba702c2db1fde3924107946f2081378e7da82cf059a490c7e54b3b840207fc2d08b3a9a873b046ef82cf25d23b22673d479044a3f641078ce69a333b146f1820f28de3b5a685d8b909cd339e80782cf2081265610682151fb21eac7f543c786a20d3c6cb8995078e0a2467343c79b2e0d3c1bc83c699cf0e841ce8ff095a31d5c5628318932b1e644ca42059b2e0d441a787991a3208144cac2a1167a2cdc2e5920d29fa2ce2102c205132a342c568821719cd342e1d0839d06a20d3c683904299cf26541d0839d06a2385c7048ce7264126561028351132a342c69a8d071faa08647a94d358416083c7c04d0b932a081412c8351116e1eac3d78d351a15265610283512392265445b8ad98416085c70e4205840a0d3c1ce83a115b2410a102c2050742388c0fb83a11a862b641a88d411c0a356a711c3a11a862b646cb8dff1f6209cc8004e05a1ba478a6adcd5b1ec137fe32386e5221d2b666a187a90f5e0e841a88ad89a870e847ff83a11a861db49794ddb9eba376c10e8f469bb737fc1098e109a87350c6ed43c786ee0f1c5324ddb87423d847d882132335350e1a88d069a3f1a140544d199a860d4468f83a11a32400c88691f69a33350c68f8d19073a376c16b8e0504b23afc8868fd69c0b3b648868ed09bb734641ce8f5304b23de26a1cd1907420e7438a8ed105b25532388c7112559347e68c83a1073a0d44a9a8d1f202209647de4d1f84520b2c7bc4d1986a20d3c0ff8201003216c416291af1a61337e68c8d1f19bd34de10c956d2c5534c6bfb908b1d61348610c82cb1c69347e68f82190596350a68fc2cb1a6d34666908d1f04363462690c2cb043a350a68dc55f2db92ece06c812e932b0e841a893672392348499042059b2e0d441a78205132a2ecc59e829915b92ece1028d97069e0ccc68d4b47812e0ab24cac2050742365c1a8834f132a2ecc50b8d31012e2d1c90390f91a760b1485987112c461ec269dcd3b05ae0b2c7604d3baade3aa2698c2ad1ec254d48fb910d241d346e19b85cb16552ece0548b47012e499a5a3cdff05960b6416b8e1f1c5a44346ef4995840a0d3c6cb8351167a0f1c5328add07420e744ca856b00d22d1c83d807906ee36aa5a3cadd00d22cf404b80a9178e35845a380792d4e2f3a4cac34f040a365c1a88b3d02be0f1e4ca899702b62f5c4d58497095212fc25a84bb179e2f745e383c717792b5e38a943095a30e7468d83a106a2381470b93211eed08161ce820506f23de2102cbb306a20d3c10282ad0b96289e19e8b38840b2ecc1d0839d069e08143d787ab15ae376c5688a2706f634c41058d3b1a1534c688f87ab0f5e0e746988d0a9bb707141028ad7074235043d587af1a17588c3d7933895af08143d487af07420d4456b8d0b038a356e7d882111c5d342e0e28ad99a82550256bc7a90f561ebc5d9878907420e741a8834f15a2289c1bd8e1703f242d468592ff068e589c565923522b623c4afe8ad895a3056c56a89ab096a12fc568868515ad35367ff876d843a38ba102c76d06f20e841ce8351040a2adc6a680a91c1135367bb821d1fd508161d0839d06a21e4410282171ab6391c0409092840b3fac10e82131c1208147d5476d97660e846cb839d06a20d3c3d687a71bb60adc1bc8d4d0eda025c7118e089d4f4fdc4024e239d9e14ac0af4e099c8e388a3b6c13b02b63a9c70482fd0e5e1db2753c1c50366072c7f58f8f1b56087402a8073006a388a704cacb144e16040ad811b15aa0c544d584a9096a142c24b8ad315a23b3c1df4ddb86a21e9c3d683a1073a54bc1bc8d4d240a42d46ad8feb04263eaa6adc2191f9135366a682191a752ece3c483a11bb603e47538bb30f5644346ad82cb2a5207e41a48841101a04bc10b821d1fb5356e6ed8bb30f561e9c3d68ea707420d44aa78d212a652ece1d08bb31ec215bc5d98ddb1d4e0e841a7936b0f621e3c3c896591ab60b3c7b39529043608147004d5b9ea208147044bb39bb63a9c16c8d5b17654496040912897672ecc2b793730f612ece1d0834f0f1e4494b2c821917654dce1d083510f52550499c947ca6d734843d48ea71bb60e841a8954126724d9e7058f61041a3d4a99cc7a906a254ca892c34f0f1e1ea4b2c9124a6431ebc3d49540a63703cc98cc0370209483e16c81c520053b4698c90469d4f0d447684ddb86a23b447538ee30f560e846ed80ff296e3ac26edcddb05ae553a903c01926353b4619982ac9d4f0d4477187ad0f4e0e8475382ad23ee07140e88d21241e3642753c34f06a23b8c3d583a126420b2c16b92071d4e0204051800b21663b42903c1f90416481a990c3511dc61eb43d387ab074247dc7588f811a420b34107952f1ea603dcb21531b8016028a771cee305b20b6c758531985b23de27bbc21704363dda97fd6eb2441) (q (ReplayFast.packedGroup 6 0x5f3255bc691156d4f8e39893ae896712cc36f53e183064f56c1c983525954f4e03584a501d14f16356849f27894f3603584b112f14f16ae19362a70b02e460c52d381f247da95ac15d28bd399e14b8e6688f31a9425580b90dbe11e4073865b25a5244625e891110ca473a926d3852711473e294806b24993fce18c8dc503c6077c7f9516d91ae0e2c08d875f099a163c89698bb0aaa45b495a436386c6042c8e7538191ea23249c0538b8c5a060caf64a03aa1e093243ac2891c2120c650188f0905b3a9c6e5428b813a199c0fd828b044220b4418883b10ea4e2c8074443800e110a9dbc38324454e8604c8563084a5c8cadf437d86fa488a9cfc8170fea038a94fc0991b965b5c402929f00094e4615390d5069a580a324c75329e619228f5c78923d54e3614b8d39813234e226cd5f309b14e0635197309d430e147505373814a001c01a8b8ca6d7057c79553398e2a0bea988d22d25ff50fc40252f9900a4bce41d8448a5ab1314a2a8d8b1c3135669a386ad01723562959d20922a64d8a933c0ff242d49762f68778a48b025c6fd524385ee094407c925ca41f0e141d245178a2e568a3d1cad7131505ce29987a30ea64d4c00a85af02e600340b887790c6e01d40f651f7825e47b692c80eaa37b3f9c1cf901ea32320ec807517baa7e5ed485751298f061594887d73f248a5b72878c78930f64a5286ec6050fd70f6c14b87eaa1b712f48c8508b870a41be1bc901ea08715743c19310a0834accaf347c98cb61f227e6d2b30689235e7e688d6a0632404b6a501b812e0a6cab04f7f86a23caa6eec1fb1bb92b0ead382f893cf01ac9af473badca0bda394c57106a21a44b074659ae3a0d4c56187290e761e342bf8e7d0d0a15c47bf95a3237a48cc818842d0cb2279c2ab5011b0764acc915500f86e2579a355c6ab20a53fbe03390ae96af02ec5ab4feb84263ffa7f4d00d223e54927ecc49501613f4e97c88c28dfb17fc37e87be9f9b15548964623899e188a7e5c34d2c093a861a78731158a3a827e4ce41300e478a7e2c45b04a93f0e04b812e9d431d5c94694150e6256dc3b983a5063214d4c0f8ea09f7712ec4d54fb5895226aa5b9c11b070a1d5c18c984b237204a40ab8b73075242cc9934faf8706564a7d5c097051238ba4ffc37713fd38a614e80971c513e9e04b8e409ef33e3c7bc4fa384aa092cb7d963c861f0d34a54430d861a0c3cbdd4f8fa192240a3f6d505273d14f69d0853d0fd93e2e35186a5195d3de6a82917b2c2a5c522dcc5a70b7225da243c569248d022602e8557090e02221e1d3d307853dde6a78f6788b649f27aec03f2fb53d561568f519b7e3dd40e790329e8f390481b8f45842a3f1a763c32f1e2d074e76381d29e2f2b348788bac9e1b47b4c124e9f9d3e3dac16c901a9c0338047aa821b1ecd3bc676382ac85bb3bcc79097d523ae3cf416e8ea48157001c00880aa9ddb3a3412d8fc504d239ca75bcfe71d6e3f1a12fc25f1f4609647c5425f84ae097c7e64ee99dd23ec4740826d1f2d3ba67468ed784b63f1a763ced71d8e332c0d9906e9daf3d840e881b91b22332c7a24ed1855a3b267638f6103a23642763c1cb038a36c2762c3b5076e12340584ec1891a42c485a848e8f1f15bc3c787270f693af67018d071e953ae61bb8379154d3ade1068e409c331544aaf92ae9bbf35840928dde9c2b386470a8eb7041a38fa75bcfc31c2b086c1078e149d53006400580aa9c930b6c7784e47966e2cf49448a3c9c673ec410c8fd49c5b3d4c69a8f609c470de41b88c169c3707fc1008011003216a42d881a9058a0c42686c0811a19381e8fd87749be758e48f349af800637744d78f169bbb000c78649af84163bba102c02d06a20d3c0fd82051c6226bc78887af1c0d26be0fd8205005a1e342bf835125aa3c42102c1fb040a00b41a8834f135e37741cd8f07116e2cec6838f2d1dda08746f94ddd805a0d441a78ddd116e381e59d8e059a0e379e6f38b911dde085c6fc4de79dd25c346f74ddd83f600b478849af86ee0de453242059fd20d3cbff8205135e0e146ee8be117a653ec5ce4ddd869e5ffc4d783850e9261f4bff834f065a2e826bec2991af926be01683511bba27a44d74ddd869e3fa4bff8bd71bb7157c6cbc901241926be0fd89ae9a87381c6ed4ce783fe56c40a8c08b02a128663a2987c935f0de478348bf805a0ea2102c34f0b9502ce01c8cfb28ee1dca016c02d06a20d3c10292911b2e559c0598321065a2f82059c34f06a20814016839d107a0f1c286850b25221a9cab382fd117e53ec0598bd2878f15bc94898b92ec100b61a8834f040a4a441ce8799078e00b41508a1928f2436c716976125ca58e45a08b45097626ba50cc3510f3200b415083c7069e081494883a1143222fc5a2953513f203fc4d792e901ba37a250cc351069e0814948839d0ade27e42748d752c7100b61e38351069e0814948802d1aea38b44fcc56f09dd00b610283a106a20d3c673802d13f21eac97480ff1a3127e61d080ff13f208344cacec1059e3b22016cce706a208144ca83a128f200b450c820d2a69286612c8a18805b08141a8802c99cf0d3c1a882051676339c974802d1bc5339e1a78351040a2cec1d08d4328f208946ee8ce7059e3ee46f2c21b1f4d350e1d08de30f5603fc6a14de39bc63af41668fba9bc7) (ReplayFast.packedGroup 6 0xda49754fd9876a0edc7ec484f9092406a1b1c84f06c6483444b88a32156214403d901b804651321b1c023109e32c41b18aa2979b1cf4b2e484f909e0a4c9468023179940161978bd2909f37d41ca8167064a235c4274df5872a008c0b3832511ae304a6bdc35320c6492a5e6ccb1306232e2310c7530c421cdc391875300ce5a3a5a5d2af1ad92adec5b9090834304740d0831690871594421431da9e2326a011c023063a0e544bec56712f926763a9853329e640124c1c36d23091986ab383b3124a1cbc2b7852f0ea6487c3c697ad26aa1dc4323916923ae1984b8d85ba92ff0d4c84a87b902ee4aba4a2cbd706662c82476d4f720ed1cce3a98fef112a35ec310c52f0e6618843b8449989324cfa425d51b14b10406084813280470e5418e802302020a6eab3872f159215acad785810eae3bd408d909f26aa101c20289768203172c564829b0201101e3978e93156d04064929567008a1cbc56495af3122249407c95af092e15ac3cc978d296e0404150809723ee0c94035899c85371cbc2b595af0f320a6c20382a102ee05c41a982f4890b025c8fb4407924a559c022872f31220406ab3872f1d2611643d89087227d008e18e8567179a1214476802313fa4cd45c4896709960404197897e82032cb41998be2804712144768293109612b41b68789004624fc1978bda80471d5c08d909f0ace14cc2c087372216567ca8795cb020604044fa84070be23f345a592630c6e0adc34f831703425eec01180bd3065212e3ab811b213e1214660836110960cbc5f1484b8a661cdcacf950f077217fc203839918fe212c0358527097a4e6a476c56711da27f499a84cb128a260a600d16313ea1dca476cc011bea1cdc88580f911d9260e2b3923113fa0e546118c9b18fe043c035852713060d5c83e4df5864a0cbc5cf4c01864a308a5e6c99f063921ae424886a890b121455ec567246227f425685330ea645049aa8067112a62bc391968e890b159c2c08753213a450403390770fa2051c0a58613090a155a4dbc7151b8d260e2b3933513fa1cdc88598b12b3d2516192894492ff2f143828bcc928b301c3828c0e91db0c9497547c1afd641aa355c06900d62c145c48bfe863b0c7435588ed124a03e43e048ed98021cc43cc89b7064a24944a2810306ca269c49280f92ace14bca609873000a4614476884b2f1a21943ff8bf700d612f46fa46ab863a227c18e86ab12fe0cbc5ea497f865e260c4bf86a892cb14bc39b92548d530d942b2901b0f120a4c8a795f9127e2af45a595610e9a1d2c42486a90132414cc11436986d225941cc431d863a5414a51931c956f52e455b531d864a305c4a29502863b4c74a8e8325072a059ca86831d12ce5b022c9d51b17c50c7618e8c090212164aa8ed31d064a305c4b39502a95f1bbc816531d872a059c8a096c0909f213c002528d8abe0d8438fc5230e3d2d5635c90ae8937126c5aa94aea4c71cdc8b189f52a1d1f061b2855f0f121f040994965908e2594424519d8a92498a600c9252e3603e429789dd0e5e15bc197919d052a2f424a2c52f251923b63c48c01128a158c3bb88ed02651aae4b386ab064a3052355c3652982159439b8395227e1d0c98e88f122ae1aaa951c7570a5e4424951550f8eae1ddaa83d6fb21a5541649280f90b25540e1978bd696ab2d5497b47e18c5a1f843bb54fd84da3f1aa6ec26d1f41531e24780b0a9830c9419c8ae0a97b0f2c27644b38cc612caa5cc791124a1cbc29794e72e3603bc95791fb0be21dc2a5bc6912f6152d60fd8b84884344dc21091e4863b0c74192951b17410c7660b831d17ad52960ba9524a94714bc3978894a94303e4a4fc7152ed1524665d932517ad523e8688694a897579ca2596e6a7ab1a1c6b69273854a58327e1c2a11f8649ccb6f538b8a06485a975c295000947fe34892eaa3a3025c3c34c198a9247fa39dd0f700051aae91a917f0e75109e25283db267e3064b4484270d5521ae1b691d08fc31d543efc2a527150f862658dc482271f7c3f0811307c221aa39dc73b27aa060c1ac547d8d4640028a7d5f9229e493a39dc78906ca1cec09953e58e9e4f92a3bd439062d1d8e2fa8762a8db20f400251eda3da5b727e6c78906ca3f3239dc0f90e7542561a99094a7fb36043138817193621fc9fe546ba0360a82a33c4c3262550e628d913130594ff621b955920f632bc7c5943927fa31fa7e1cfc305415196c188cbaa8c320f45ea477b8eea1dec3bc4295852a0db449f9703073124fe351836d127d2ade2b88ab706aa1ed21e9c3d308c9517e033912c9f9b3f341cc5459aa7e0b7c6a1545786a652ea5abc4c3099a32ac5ab8c7aa83b204c347d157246a507233ec68f0cf951563338665192d18962cf86252bd94f4e60c926d27a55136c148aa896af128c5ab54498ad24bae26192eaa8870784942c75f07164a12a20c7d50f2a5f428f4d2610cf648ca7d4ce7723d23ea27f2cfe51ced4e8624f93a0a87700d4c0580a482a31b1ca6481509ebb09347ae8250916b0934b3d82508dcb1bc437288b526694d061db9340a3034604b675085802a003403a9084a873125c2559103190d50de8f890aea85f03e40488ac38cb62b0aa11c6bb018d50768bf93d4a7c3455c91a917f27c1500e76591d71fbd0d9e1b38b1ea7e30d9c51c52a9856e4aa29f7d217097a))) (q (q (ReplayFast.packedGroup 6 0x23ac3ce87152b3e0ee4b518c4107c630ac8368527238136ce90d8db2a4e719f42dd842d30c9486e94b97c6a42303fc3508ee10a06486c90b4ee18efe1efc90888f09b671084011856701fe14cc615806b06ae262c38a82cf221653a49c98db289c31d5c2b2856701fe27f4918935509c225da29ec6a107b614f2605c6ab0046302c77092732dae20f45f352738046001461b988911e24802770c6ab06ae41ec0118ee1107a2f92770c06b264a1c54939910a9b931a843628ee127263722605c77f0aca159c07f802313fa4cd4918849709963f346b28c0b013204bc6b4880f00d623ac61389b70f39302e011832117cd1aae0118c5b25f61d5c08d909f07b2159401180ff0d563154b6b8c3d20f630c4293806b097a46544c588090e2a2194605959e8d570bf42b3802313fa2e2461e923100f202646b286ab1ad14bee011832117e5495601192551752496e19b8c4aa4ab495492d8023175a1d145d792eba87e5f1a92dd255066e496a946ced524e74e4c6df525b8046315c07f898b06f20b3c99b525580462ec419b8c5885030a44140524b907a29ba873d0e7170948ae26483692c15482e356849f017257128ffd041186146161a89184a2e715948b9518582b63caa8b1c09915d945563b0935aa29f4b9429696b51af545160c182f8a24b525c8ce5117a0724c5c7465101a28a5b72876d4611829439e5a2883d166d437634788f0a12336a40668e76825704ac0ac4d1b9132455c68d4ecf815215b4767478bac9a3e5a0fec78b03fa0d1a843c77f2e7d41f62209036956b2ad49a450418956437280dc4d325f540465e08dd9179135ee9578d7aa00b10ac38f93829f9b4e4c7ad4d658a56159c96e80a5235e35927e1c49f30f13d0e2b096909e4b0a4ca404ec7836a4402735c3951d8d25a62de89689bfb0e2c8764df5843637f26e0c7571e4933aeb878cea9aef1d7c9e349fb83865f4a38ec49f2e4508c61189124804f009c38e4233846627ea173c2e72c4900a60148f4281db010407646b389921aca6b5c6b50d621ae405885ba9abf487c35886b52f8602c48af4b57886e41f2292c52531192afe255941894471cbcc2d49f187de59924f7c4bd1cd5267e04394ee9307439c3d9493d8bce24f24bac4a526e924fe2b296dc913f35ac88b80d31abd21462b3852b04aa093404083cc90932a541b58a9a8d53415c1e64417a26e0bbc8f2436b8132105a14ac66b05290da628a875b26d10d860678d76865f3a341308fe6864b27d4b394287a5221a9a011c33b004501ee05a80b91539008e1438325004601ec1b086a918090a1e4248023050e0dac2958819052601ec197970101f20da41928c209093008c143836b00f60e5482f927d0e7a548422c959e865f0a1c1b5852b0526227c197439985c20b8c885436b8526008c03d836107322124428836a90d71cfcb68484f80d61294075484db10645ba319c9f50c65211e0818a22865f008c1978be0882f128424f89b686db49b4838436581f25c0214ac565013a105cb73407b80460a54143836500f6213c1b68cbd0526046c2b3852b06c260a4423884d10f2469c3fa88c9252a330c8b6875f071611e484f8cab2c160fac63d84bd00d64cf46e0484f933e0a1a03dc2950046213c557836d197a0d94143807b102e21fc5ab927c909f21ac1b6884f10a35bfc143436d86ca3964143436590a20db414a8287004624fc6618365193124fe08d875f071644b4c5d85550f2a56a40ac436586c215941b2486b850e01ec382d6ff10251aa62b1836486db0a54011836d192e27c44f786a886db158c1b6836585260264ab04295850e1c1414a852b050e008c1ca815d22aa0d92382c295050e14ac3cc802325be1c1464c8819197e0cbc5f0873d2e0203e41b098291f860ce442383530f722cac41d877d2dca4252382c56300460a5414392df0a560cbc5f0970101f204cc382915712ea32fa382c2870ad6008c952859118fa125c149886a852b0db401182870a561c1440c82930f32227c39e970101f20a547e18fcd06720adc84a8b22913f0db414388190ad61e640118abf1bea260c49f88470a765694ab0946b113e02448ff4abf80460a541978bd890a30e5453882868e0b0a1c55f97010e0a008c4288df5130621248ab922d065e2f0a6fac0ff17b12afe38280f910a3008c14a8c9101322144097488b80d647da382c28700464a94b56888b01f25c04382889f81fe2f2a445c2870a5615ac2c884972d5a4a9401182930e0a31a4642886b80d6496a382c29300461c1435680b927a6317a428d15710d51f2635693848e3f15f43b097208933109424c4365957e2ac21b1c5e711150a1e14380230f921c7c143873d06c6227c90688a310a222648ab855f004604cc19c922b01f22cacb2e8b8e86c71c7c143802306c632e41b2878906722c746fa8b810d0e0d4c0c19273249537d6820922a8e3f0a1c011871f0f931f2444f951b17c11f2601190048e3f0a1c38f920d2416483444c802319860d848088339171e4f84595471f80460a1c5058a0719721aa465b4287850e0d84149855f0e3d0dae1928c1e851b49a45574287804637d4551807b2156211c1b58399004637d4551807b102645fc91a915706d60cbc5e98023141228341b18283051a0a1c58e8b8103061f2465b83531b051f262b287831b960d1c3e4879e86d3) (ReplayFast.packedGroup 6 0x294a09cc5cb0f320a841a8852b30fe03fc76a88ff235e04e419b852b30fe0c4c0608e8d06f202e48de8a9d052e5ab4554429b81b2390209cc337156104a615a8023053e04a45d48a5500462ec4011856b0af625c41a2829b124a101c5c980f9174a45bc09c88f0868b008c5d68745065a2e4c1a2931117490d1608d852b0af6008c4b78971077e20645d38bab12222e8cb5a843282530ad41a28023189e29fc38c811b0ade160401189c513860ccc19b8af118961d5c29789252ace1cbc88487771e82146ca7388ff0c3e451c1f68129255e491a38cc023107a2faa219d2e5159215ac348913723ca10ccb8d921888670f14266936c877f14ac08d856b0af61a44261842b077e5b4c23292dd079e40140a2814708651bf6035806915d51aae62186a11bc1197e35186ad1881109e2159864868b29c4213834489c30a5ca3e4427866e15ac07f8023053631642138c39245a201427092a52d4e31444248c4289c3008c61c80991f9a41b461644278536008c62c852b20f6556440c8c2d188631440358dc886c75b449b74345a5f620f401183370b962fba15ac4e1056a0d8c52e8b3717ae2f5432f8345084e0e1408d984b056e1dfc1bc86fc884f0e148cc961317a50d1632f838502362f545eb877f084e1aacc2582b706f2210c1a28715246a23c494a939517a11aae5eb8bd5070a2f4c3a28379249e45cc478871522ae48d4965922d307203e45df82b71be5109e59b84270d551bf64218345266e1c5442083bd101a48b45df46ab95aa0e141bc828f1fe1197e5ea8b990cbe2f5a334c3bd177d197e8b788f122fe232c38a915706522b541968bd3272a2f444038bbf25960ef607c976886c7138415a8363077a2a9465d90ed0eae0e1408d8315056e03fc3c4865f06f20d1491a88f1252a32cc76c910d2729197e1998b1e884f0e1415183a113690ef61b184e1056a0ef4553887324950ef61de842701fe439c08d83850eae0c5415b84fd86f24cda239d4c92071109e43983bd08e61dfc297856501fe109c19092cb131620144078715059e469c4758775272a500c3cf8743293a0012239c2a3084f0ccc1908ae0877b03fc1de8cb52dae323ca4892cb08421c544048c7320c221943ff852700d612f49a84401a69e485a1ded4910e2a4e544a2436389c20ad41b18a25066e32e465896d7191610843bf83370aca03fc63792cb100a202440791a710ca1ffc475921727de1e7c28186cd26f90d8e51280ff0aca0cdc5c08cb9054e1dfc1b184211916026409788051012203c8d387ff11d61e7c32d83bd193e132437f87030d3e18bc3df8b1d0a0613d4a2943bd81fe02640978805093e1ab4c2643638efe0cdc5058a070d9603fc637806b077a322c04c84b1025e14fc4028809101e197c33491a710ca1ffc47592171196140c20083330e320d8c3df43bd866e31bc3bf857717020a9c5058a070aca1b2c07f8689077a327c965898b100a2024407871910f21ffc47592170f3e13f42818427108a11cc77043bd8ada01ac29384c5077e41e404883b9025e201440491a710ca1ffc90b85010a061bf41ff42b5856a62541de8a6314ca1dfc29986ab14be5b5c52c907b1ed2440c52b8a5b092e149c035853d14a61d5ca1887790e2a17fc46593cf24dd1aae9608a5700d6302a1dec2b5312a0ef455980ff0a661e8c55586ab20f62a6404c84b7025e20144248a9f11b7131c1f190832a263932424c879096e1a84a5646ab8f462aac55980ff15221aac0358f691b922a7a3d1c9fd25821aae54c809923822a421dec2b5312a0ef446d87a30ace5a9c83d80ff10925b5c54986ab13162b5c53547a381fe29a47b487a3107a4a7c5354a6981fe20f44c5871528620014534921114d9236e93e84cb13fa03fc3d1883d14da0dac53543bd81fe262c1908715286229da15ad2c911b6298c5328a610e8a1dfc2b285290ace14ac72d923114be5b5c52c91e5078a44dc38a80f913020ef447885ff26f60ad452d4e5b8a56298452b806b1816297cb6b891114b2556452d4c0b8a5620646058a5891b74b2446d8db3866e2aba46dd2c90ace0cdc55888db24622aa4b6b907b152d236e2958a8f00d636cc554921111b536ce2958819152e302e7e68d652539236eb6b8a9d2ab22a5a270d25509c2236a4bec32915e1236e0118ba900460c845f58023189a21ce07f898b0e2a480a3cec4a30a7913864be84e100462ebc3ce8ba52dae2eac0118ba50132159c91891c117451e760118bb1175e1dfc4398b9320f61d5c08d909f07b2008c4fe8bab175e15945d1852700d612f43ce80f91b651e768858d4f0e2a0ee43ce93cf07f921ce0118bb1175e41ec087802313fa2eac2b28ba310e603e460548738efe396c46d453d8a4e1d3c29e46ab8e9e1a8477044e180460a7c27097850eae046c84f83d90ace1aac07f802310e630ec04c812f100a21e4939960b188a127c92986a12462314a939c0231876026461791c19f9a41b66b2968a90e7046c01189cf095a14cc2bd8e9310e6008c07f8c2f00d636ce1ab928c9817485cb2387fa89c31aac2708c0a90e75ad426691e50e4649ca270c11b0eae427c3bf80ff0af6008c2708db310e65b5c836960b18665f1c4c583332b4a1c54576835f254541b6b6b80231f9a309403583571b7d21ce1ec8565004630dcc44809910c604bc405880f10e6)) (q (ReplayFast.packedGroup 6 0x9bc26e8fa107de44446879032a18f0fb4ac38b35966a3f9a862c471218933a612b8fa082d333a481981b725ce3e82053c03525c63f1c10985c919d240cc05383ef081a409486381692072209c4488d0e814f00d49718fc709ba029cae480771d1a0154a6e40a7806a4b8c7e381df054a3e84053826d21b933a637b841509b9333601a8ccc887b10f467452538b3e06a2925cf75039636fa687c6cd1a1d48be36586f70dde40cc81c83f71a1d48667ba8dbf243240940e580410b9236fc4fb88270fd212d425f92e323ff47fc33752199eea36fc1fa843d039633a28d2c1b7234a5334c2852118bb608ec6d75203844642c2863cfa5198e431a58ac1db162907a62f681e9258d47fe3228fc6a3bf160c26e91c181b640b28ccc5d9274546161349038a2c309d481c5147966a3f1a88bc2731f8d445621f8441205a103481250ed85660e7cc2c848a80534094014902ca1cf09dc74650e18606067a86ec07d1d19431ea6e8e8ca18b0fbc26a50978906425a845c2a5015141f615389aca0df08240534aff80d22bfa836c14d1e55401691793089f2b098c7d04f41afe240ca770c56b2c1d3b66812907d1c813a9e32a97d09cb709747e34e4d80d245826e4c0b5017229f2699c32d17cd302e13a8fc695ff01ac57f4bd7a0ea3a325dfc2751d192ed61088e409767095c12d825d222d2e0e056820696e70ddc21945618ac239ea599cb3319352d4e32b90e096a33dd4c2c81cb198e36fa59ac25d20712cce1bd8a98930b000c4c24ad785da0bacb8a4abb8236339a549c0230ac6159461d4a6dab3e0f141dc8c2f097a1002534d4cb2a6611a2200c06b0a4e21943ff840094bb008c54096d714f520c68b78375106128968b7837521b9282e2b298809253008c62b85031505248e10482b0802b101c00a89290412248c04b8e410152282c493913694172ed40358dbf128b00d4c4d49238412248c10480971c823ddc0544929802a101c07f8ed50412248e8d793711f4d232e01a8b30880f00541048407125208141aa4407919624a4016840706265e2c00a833719721e24491976b1545248e1c29472880f00544658923080e24a618e8014924f46bc9b849238a560c7401692a0919713d400a4849841208141ad4539841214e23f8d1bd1e5519a6753893e8ccf0e0c699958a8c7b0b2c70f45dd90f21f222bcce3f0af219943338c3a8af3314c3358c368a73380ca3f96fb218913d61048354863b08241ad4129816e247c3f787f116a6455c29c96dc802b04a400a831d09ea2cdc2ee85791671177615091f9165e042ca1887151196238447490ab101a04f49168b351ed22cca2bcc4f5166e238c15044f581fe18f427a8b452856423c4918b8089eb24a4150431d821604ec5c28b3d054203fc46e88051012159c85587ff2666485caea96a716d100560948579128a0c7427a80150bba2f4c55d8789261a4e949fb84fb1732204c40288e12f162f542b28dcb211e232c3cf886d08761c5433445dd825250ac18e40158a060054424813b14165e2c2ee48498f120dec9d28813103648d447c91b1068e1f0c1d0839d04ba3fc22eec13b27ee02d44028e8d245a031c7b48bc4802b140c424835114ba140c424857b01f2159c295910b1a9e4ddc1a8813b1416249c2ee83b322861034b2580752976005488a876129c9282e1bc8393203d2126a158bde89eb28940948945063a13d407f863d1092172c2978c1506662c7c5c18a0b196521265128129128a0c7427a8a6901fe04ec75c9073027e14ec409881b06660cdc91a88f9163a0d1c3e182a304ba2122534c351285632da512c12912520c7227ac92901fe13d452e47fb819a390227ac567144a42741d0839d01fe042c55d837b27ee13d47f887fb100a2ecc0934a25944a03fc52ec13b1daa46bc47f80c1016a3a32512c52b06a203fc19b97b31416158c65e8819192d0c764a28129063a2f5c5128be306a214ac09d80b526663a3440980c722ae55649168bc6944b14ac2b280b52666204c8ab988902662f1c07c8819226e2f743808bbc863b2514094831d144a172c65d91df025128960948945063a0cdc65c431d81fe042c51291df14ba5e2c29993fd06ee33044fe831c94bb03fc09d8a5d06a20c4c76a91af11fe29a41af8333074a0a8c6644a6981fe04ec09f91bd1026455c0609487025d297619b8cc2944b477c51285cb0642308a512c337064230824a2c129128a281c0118ba91252313451280ff004627144e18a0b30e63122512c02324b5282e08583832a2e14ec8394a07827629c24a2c1290276008c5388c4e92530e0cc204923af161e1a475c297051e2c6a439c28f237921268de8f148c7b212431e88051f2921261c08922900f47fc62347a3a7b25f1a281d3f72f8d0ad686386a1027a2d44281887f11ea4df209cd11d000904a615a812902721e8c52e8bd7166e0d448458b990b961efe1968bd28f470ad409481390f461efcbc5833715451efe9258aa68f470ad409481390f462e143df838520de00b45b9833717011efe15a81290272439c3d1c4072f160e141a883a506660cdc1518b1c8e330de4219c2972379101e2e583be87db096c74643bf866e24a209cc79905420d4409c852b30fe29941df978b14c21d14295987f06260de492791bd11e20a5c8ab8a5f245a206452c43bf8b9646149534345865a) (ReplayFast.packedGroup 6 0x409217ec1bf1fce40dc17e829b067e06e42f2c43f05590bf681b8fe7067e06e41568fe7049a098c069903901be3a342f69097205906fe7f390370d9606fc3b285e520661c0c37d85e90b7a06f4130860d1d1a22bc41482fd12e6495217ecfe7037a17a46df863902d60bf45d98fc70c6b4a7c14d45e59fce40dc315833f03720ab42f28dbf0c6a208c412d27304a1208e7f386d3ab9248620dfcfe7206e06fc81987030df606f43698823162a390410d82ad251a0942411cfe7037a40dc7ba8219055a4a3412646d38d9606fc81987030bd23f9c0de86391b7e0a6c01f8fe704c23a3421f93b48c7336fc81b85bd1fce3dd410c8027055a209c12a80d311223a34307986b2fe106fe7f381bf0bca36fc31a82611d1a40dc7f3833f0dd640b42f68639204a1b4c01c96308da70ab481b8f7504aa10f41f795c88c6b40dc7f3833f055a1bfc20a82611d1a01dcae4803904a9179613190390dd6174e06f902c887f08b492a433f8412086c10c8e411a023dd20dfc1b91fcd067ea8598b2805708240514029805606fc3698e411f42067c01580290eca06fc01186d31c823e8481b8f75043a6144156882304a620e415990ed0916407c13c830320720cfc13b865305920b6416b82cb1d1a057c83b903b1daa402c29781490d821b1438f905480571b2c0148765037e1b4c7208fa1206e00ac7ba9023238240cc2f485bd0c1a22c444985bd012e026495191fe80571b2c3b28023043a00ac1569033054e1bdc3158af1205a12ec5754029837e1b4c4b580291c823e840cfc283168e088c7e382b3254e122a014cfa1037e1b4c72090371eea0874156825330a22074414882510ba25ac0148dbf21da407c13c903904ee3a344b9902d087e58c49bc8ae3160d00a61568f750b923e8402690ed203e09e418190391d8e067c13b85e520663a3431a90970ba600a24b5d0370da639040df8f9d1eea3ecc81191c10072008c7d098550bbe25ac6d794e320160a9c7e3830104da3cac56f8e8d20ea0c42811ce411b7e025c06d82ad205a088c37798629f67008c57a82a7168d3e7610e907d055906fe7d090231f6661640df8dbf05063e741118fc71e560acc953c26b2379408e7d98fa1037e36fcc2c92a70baa4c348114fb38da63904c2c8fa11f6636fc8e092a7838240ca8e0c6ed0baa408ea7198629f67070c81986f723813e766d78cfb0bbe1dca2fad0b50d8a44bc85885f491a3151c4684f898a8e4dfa459c54925dd1b4e45986d3044e0aba742c02315e539ce0118c488da722cc7d08fc7055e08e487686d2916722cc7d085e7207240dc0408227015250b405184371eea010401a85c91b7e06d492d90330dee40b406a926e916739cc11c803f276a22cc7d04e73b0c61bb437790371f423f1c7ba9033205a084c0db8001254e09b481295151d1936f602f8f568ca31de429a80788c9f19442fb958719ea06a41c3875f00c21f4c2a8864f1f6536de32786c08ca317b436286c121be19449a287e28beb17d424740599b7a016257dc42b2afd170e0358afa87e70fcc81183f91b6d0fd673985c287e70fcc1fa8dba9ce73a14734826b1ce53a1613b82711f11170e7428f9d04da3efa015c5e90b861834a66802a9d133a9c8574e639d12374410e8e62a69f5ed43e8533daf6a1f52689c5c3039e344c01353258afe58a43eb850b2c994c76ae484c92ff94c5e32993aa9ef314ac7bc5091a1223882971c0d51ced49e6b0a927911692e0e391913c811b02345c14d719ae24b8a0c8cd010322065439a877290b715fc0f68b8d2ae6216a100c20904014c362ea87dc9b7b16046de48a59eb222926b8c0df01b238ea605cc0b1b72035c6b848cb919607da68ac0391a290c5e8508316a5f7519c2849558808f00fc023846c871b1e548f894d903460e322fec5090a1617f49f652e7881649f2971cd6301ba3712963d2c71ac6033c6b852c781a603646e852a787e610f2696d8111a593b6e2e4957913ed34b62e48eda9817037c0698e8697f309b46058e8c916753f4746417d9f8e09c480f400180023dd411c85e71f8e05f46df8cc71f4209b4696417d80023dd411c803f02fa3e842f38fc704da4ed4746417d83b2561c74680d5295e0aba000c5e71f8e191421b8213236e36fc6638fa1036e331c7d085e90bce3f1c10986450b7a09b4746805129ae120c81686d70cde22e445e8829104222cc5fc817d0c1a0004191819ea36f16f421b8027104a209c42e87e92a7a19bc81286d708b640b2605cf2b20ea1b4e135901e8bcf194c45545c18bce36fc21b845d08c240b481297f10da617048db953c91832304605525b9b7e496c81252a383ca088c0e082aca54344445df4f9584f649ba696cd2d1d192c567ca8fe7162a3e8412b8fc7253f08b48994f959fce40e47ca803900aa076c039407780a201da0f4c41503d14a760a6966c83633dd401990371fce08642e48ccd1f4206c45fc88270fd23b6c81c9255251b25cc90c4ccd80aa078c666527384c25324746526fab623a3292dd7f12a7a5ccc687525584ae3f1a674cce91f8d492e12080a8a45f3e5481c521984c23a320f4c6eb03d105a602d8906814f05a405350dd815208e41138fc704120a0c2c18dbf243240b492590dd1d1a09c479591bd02cd4376054820904723dd44fb8827112217241138fc72a2a3e948129039245e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a340698dbe80bf3f9c0e381c900bd009e7ba80270002029c2f38e410052077c6df94c9019a3a32053c02903c240cc0d78001206e40e432086cd014e06f41518238814f00a40f09033206e40e4366864103be36fc0d780010046029c62482771c820874abd94cf086e0fbc8ef40a7835e008c152860d033e0a7a013c029000248e40008f75206e40e432080ab014e078c81986cd004e09de113860c847318340cf41e38052000481b8d4922223f8c67e8e8d1b7e078c32785a111561fea0f1c2a704ee0ab40cfc21d1c8102ae81c802900023dd40119037014e02ac36686a320662be466b8cfd00225e9a055d037207219040118025053e089c013ce41013255ea012c2090555000681b8d49005200943658001004e3f9c36c903303ba1102013c001004a1b2c7e390371a9200a414181d9004e40e42fb8cc72b0e36fc22081a91d1a40cc0cf80ab03ae0ab424582712379067e0ec82b2804f07643658d490d9a11048194001804a1b2c7e38023206e00a47ba821300023f9c12686db0db21b4414f902d206640e41d2843d1d1a43a41c39868800300943659037005200040f081df206636fc36686d7207240b44d682a30bca39040668e8d09063e4a000c2831f8e40dc7ba82130052067c01382ad0916094c8de9117207217dc21f81a92066000422140a79eea029c014419f804a1b2c1594027804e2d4481c40279f8e40dc01280290d9a4a8481940258052009c012819f03b2076c7f38dbf07560e9421e8e8d0fc60a6a0cfc025004e40dc7e3864500523dd410981bd1fce09340cf8b7f0abe097481c81e303ee01541d29309241e0e1c52592871715078e7e381af206e084c32281e307560e946df843d1db63a3404c87e31c81067e01490371f8e191401380251eea084c0de8fe7166a08e41d583a5033e0fb211cc1e30dd6174c6df41bd835e077c1518dbf1db610dc8d94025804a3f1c01490c71fcd009637c80271f8e40dc6a48029004a06f42fb8cc72b0e06a46df84411d1a40cc055863904721fea31cc639055902ae10482151c82000405541bd805240dc7e380270df2009481c81bd104a18e66a484412066075c68a8dbe888317543278cfc837b40e481b8fc704120854720803f276a2efa012c645054e42ec6938639037a40948198dbf1c8200942e382150882216237cd0371f8e00a47ba82130df23f9c12682ad038e07246df98a720651be67e38f75004e217481c8b51004e3f1c81b8f750426217481c8029198e224c6df8645055a2c6c76d86f904a5224e37682a71ea9217681b82130052029c412c283055a136e24581cd84e646f2053c1cb039a017a013cfc7004600a401380a703b2076c7f389131b7e0a7c21e82511d1a2cd445685d2814f009c81b8fc70c8a008c0148f7504260a7c129824d03c2077c15290331b7e31248db90dc804f3f1c01480271fce029cac383ec814f009c8a38fe680bf40cc6718dbe804f009c01480a70bee331cac381a9034e3a34030805f1b7e008c6a4883915e6136c41248399b7e1bbc06a902c814f029c7e3482583ae40ca053d0391e5609cc13a8bd7203d009e81b8fc70c8a008c0148f7504260a7c129824d004e17dc66381a91b7e2d44412402780463f1c81b8f7504260a7c12682530b92191401480270cde10dc05382b2904b3b6c21b84428df310dc86e40a7804640dc014844319ae40cc37c81cd014e43745784027a07240dc10988bd104209d47469111056640cc37c931d004e36fa383c7072be9208e6798cf50fd33bb47d447e380b60534b2d46d3829a5b6a131cc0b04c636a2327c5f319ae01846de463983b236bc2cf8cec89b717547ab41bd837a33fc0089252887f078488886ed2b1a33d466b811d0c9e110c21f875f070e1f4c0338967302910fe86f86c521021f8a13bc1e119ae07a6003989880533e840148fe703d200a46748fe6805326b47d0903700520a0c21f903308e63f1c26d86cd2072532474682770fe1136e0d782a30c1a3904154828309b63dd431c9203207209e43f846399d1a09eca9f903889b70874c2891a516fe209c1f784bb01321fa48168f2b12d2136c8de90390906439a306c5bd226602a484c9039086e010401a925a88e711cc7d045e5800202a2239c28304d61fc221fc9ad00520a8c7d081eb1b7e2fe47e3843f1c820334937443fa2663e5481c443d9dae3f9a0d8c6eb036110469639090867f00fc90381051b3108b6040822d28590bf62ab808b0d8d098e9718fe084c31e34a5d41bf93ee53344fd41bd847250b20d8c5ed212d00a601490371f423f9c0d89033037a06fc131803905fa0ab419f8e4104a210441308e8d12e601dc81c83ef222a24f2208cfe71c820374816433f9fce40cc0de82ad087e098a17ec0291f4206c481981bf1fce40dc13180390412244c10d819527ce3902131cfe7037a40dc7ba8219055a09340f4c26104c611cc74641bf9fce06f42f481bf03d20ab41319039104a06f42f241e99fce40dc1048913043639049f38cfe837f36fc81b8fe70db218e42e941b180523e840df8fe7206e008c19f81b9055a0bf46df81b103d22bcc2088251133e4862208c02315e60e941d582ad045a4a7477441e98db61b4481681e9207106c617e8dbf206e3f9c19f81b9055a3dd412a8411205a1054076943b204a10dc0d84411867e1b4c1f78411087a) (q (ReplayFast.packedGroup 6 0x12f403586d325be121482f46d3804641ec616806b18a212f42c18860890b008c242465f80463964243865f25be1b4c36a4797865a2fa236ac4870cbe4b7c01187968cbf008c72c848720f6160c36a806b0cbe12f4430c015090b0d4cb80829f01f20a742424767853a216232fd07b090e396436a806b004615ec62084a50a560cf432f87cf15e60d4c43588472e02046c14f967301f20bac04b8b31050647da36ac0230b0630ac6188c27002a0d4c14f8767012e23c48ab86d4900f1d146ac4487983629c42438e590a12008c83d880718ae31446168c4317de159425e852700d60f6c087917d01f2353c1dc83fd10c202e435289a8900f121c0118e590a121e5c369c7cf065a1b4a3cbd07b065a2f922eec32d17e11426c5d83071f264a12243c5690af6177497d84c32ab2165c284815d213602fcaae84870c2639647d687968bbb008c83d8e590bba31544038c588bbb3964011907b119641ec90d85dc9253620c3b345dd9856177462048cb98ae314c6228911185d23069a6935880af015c84d48a78a56450c45348aba28644dc453c89300e922963c483469127014c02b909e8bbb1774be3485d8cb642fa42cc09723d921360118a78864b450c03c80751662014c1924825a8562a4215ac2b51023421c474880d127d0ad652682b516f11fee03c857b0a5621ac423807500a659cc59882ed05d6442a3f1d6d716e11f3e19680048df35a7482f46db867a0ca45f745cfa5064b2a209d59f0772160c00a84170826316c61892cb097a1b5a209c413097a173c6174413ab3e0ee436d8bf114da104a36dd2cb0b9e1b5e20088088dab0d9409746d3a0822fa232fcc51066e2eaa328c705244118e649f96bf2e5d18de3a2881130fa292a2fdc65f2efd17ce3c493ba834707b40d186328bcb567c0fb81ed081617cc6d145d380d62a3a2e7c84d17c91706b6b8c388b370b8418a453d8efe14f22b0ca6117723dbc5e544db8cc61582239c5a90b561e5a1f9c4ab2fc90f2e2958c3918ae27344e58929013248b41b597c70942202462191a70e2a45bc885959f17de03e41dc811b0e3e0994616817d080109961e5922a83af035c06e8d5c839b036c6e7417d985a12c461c405f935a00066df800108e6017c0be86e90dea0aa437982a7207240b481981cd055a075cabe85fb1f8e3dd410886371c81075e06a8e8c839b017c000817d0de640cc0eb8dbe82fb017c1418473000207344538fc702fa561c88885fb20723d4426d82ae82fb000402f88a71f8e3a348b081cd08e6000432392390b9e05f20e6c05f050611cc6df800104ca55f47e383f32072073479543f38546000432391f3259a18d41f9902d24261d7c06d859b0d2a1f4c720806700fa4dc4af242659d1a11cc02f800104ca230481c42659d1a017c23982a31b7e000432385f70c6a1b0c4528fc704ca18e457d8271307a06b2132c0010ca21fea02fc05f20721b6c132405f80be3f9c6df80010dce174a132cdbf045f3a340698fe683ab042c291932c80bf3f9c6df805f20660754239800104ca1b4c81c86d50b8240b41fc825d1f8e4414117911f04123dd4a678e408b83000423982650da640e47f38dbf00be40cc0ea80d91c821704c3585e50a5a2cfa369c3f3074909967f38e8d230a3f9c74684730002191c2fb826504b61b04369901e80bf11cc36b903900be1b6e7f38001214a396a02fd03900be3a3236bcfe700020e946ff8387200a2ecc7e346d39f8e0e1c802465188ba492a31bc5c1015111ce31b8651000255f42398fc68ca318dc7d08fe70002095c8528fc68c7340b46df80a901b6390231bcfa1246e3a3400088a729f917ee0ec90d90bf616a42ed823b032a0024ac3805b0c6e1a5434d86f52626031231bc1d9047654b42ed819500860abc342930487e7191c2fb86c1070e4b3214dc3f3053508be11791048c6b191c88c45f999da17e402a8cd70ca118368d588ca814f418c05345e588ba13721f6c6370a6a0fb22e7c5f721ca33d213bc2771ac512360118c5088830cb45f5443f8046312a096d207025910f6af491be87ef15fc3e682fc87db457c703429ba04e36e41fb902084ef36841088d8c83c709dc0f1829a87d3008c4e14115822a5fea155c3b5076e531a13bc2771ba10a6e73b80d11fc109de71080d71c7508e6008943483c703740678e8683930b1c03a41c79ae236a471080db1fc106f624687cf07d24fb2055c7211305029e6ca9067015100a62eb85ce804f1a348f440018052000401390c31fce029c0ed8dbf0c6a009c014800121863f9c81c80ab07560e9413486d31d1902ae0138029014e07748199039206e000486186fb1fce1b640118c4901563a34133901f21de402c736818317560b34a7f906d1501029e0148001247200a401380012072029c74690d90b525f42055d039014f430c02fc2691fcd009e000802700be194c7a4405f814e017c0138fe7005240e40de80ab28c506f601380011fce40e4134926e814f3dd481b80271fce08640008023053e095404086c7004e008c7ba90371fce086414f8255005240e41338269203e3a343f18f2a80bf3dd481b80271fce08640008029247240e402f80a7055a0954055c26704d2407c74687e30755029e7ba81c51fcd017e7ba90371fce086491c8023053e095481b8fe7004640e4368805f15e61bec37f981b199a) (ReplayFast.packedGroup 6 0x37ba29bc7370a6e1582119c5830466101a2b0c7370aed08ce11987370ac215de299813d0ace30022b0c2330a6f49f4acf840b0ee50dae3a187ba86c30d846b44295ac821792119c583080e08cc1b58313073a00b41d0815b24fa159c09e834d15ae02a429b87050ac215dc6ec96d7052a2e1c2658b788aef0a54526456199324e9454b45378ace14ac5578cc323a20a841bd85608467160c203836b0626056c09e834d015208cc29b80990a8304f42a04537815214dc2a0c541094114de04b8d4b28562dd2119c13d06d60c4c1a680a90ace2b5c1ce802d0742056c29582a1012e158459982a1027a02a47058e2f0a82082c8e48537046638722b0ce171c125beca004541a4fa1c543b5959f22164874728453781520a8404d8e5688730264402886f025e0f2eb63988e86d7008c1b58c590f1215dc09e8c390ac6026491688051012203c2b0817d185a01ac1e5853706a62eb47e68d6501fe33142008541077210e4acf87ab1acd0f2e09e8c5918ae17041e58c508ac3158c93e849709a6131c355848c8a6f49f424b8355053e025cb80873d01f2567c09783b90dad0dae1b585830a6e0d4c2034537827a02a4011829f06aa0dac29b8c3d013649f4b80873d0206567c72b92fd286514de3a2802330fa0a7a1b5c0230a6e158462d96d718aa49f41b596928ac314dc3a293108a6f008c09e8f7318761d14975450580d65a7a268c0c912ed12160118c568827008c62244038046314a1c6c02315090e061c685fc856b1d4c0ddc5330ef105ce8cb897481bb392c81e80dd1fe104f62b481bb0a66165415a839d13fa41ecaac80b1074205cc2c18413002a04f403585270ad214cc2ca802d0742056c2c884972ab227f41a684850702042c39b959f077a1dcc1dc92170bfe100a1c0c381148e092454f4381870209245288a3f0efe1e721c0cab3054229d4350874f0f120dd4c5f8380890b01ac2938005021e121439b83bd1ede45f42b28ca6890b2aac2b2810922f9104e0dd82b50ad214cc2ca839d13fa41ecaac80b1074205cc2424381812e18e209ec5690a66165401683a102b61644aac89fd20f6160c24283810da6125c209810b090e04f45fa8c6b23f231b209ec0b7027a42b448f448796d22d048fc87868827290c1248a9087032a3463b8c79000a104c1c08565077a41ca242c58312ce0052209ca8d18ee319c05b933310261cdc8ab88dd176d0ad62b481bb0a6616540ae82b50ad214cc2c8916d08264f8c3304413a2820d5a1edc2970d4a4d0a15ac2b50b06101a15ac2b503761cc477a83db00461e64a5b82a10ad214cc2c8849720f60a7404b841318622fb44454413a0f615a42998591092e3bd43cc94b70542121404b955908261d3c0118c270d421e241ba87c711e2455c084812e890b008c5f2841380d612121edc0230ad214cc2c884972ab227f483d8c5518563104002852700d60f6c087874f0a6e4bc428242b583760ad42b283db12ce008c60e873701f2104a1edc02313fa41ec6158c1d12ce149c03580f9000a0d8e087917c856b008c2b485330b22125caac89fd20f6314c6228c5b185e1a841ed852700d6307439b896701f244fc3b98bf114da1d0c2ff810f10fa53d428241bb983606ec24382b5273215a483d927d0626125c016839d06c6159426880672c5e1f4c3ea94690eb21a7c99580f90ac218dc099880510122d3c3ff921718d118de1908a7289a34e64189802d06c6159493e84d1092e41ec1a687a31552174c3b38a4c86c749f4268907b197a31ec3808aae8377121c189839d005a0e8493e84d10a560ad49cc80b10ad241ec2bd86370daa1da403395010fa61f54b17875d0eb218cc99591af11fe4e4cbf3855706c657d4b208cd303760cdc5694769862600b41d0927d09a24e6483d834d0ed209245af8701148d1da65bb960115351b5631b848706260e74016927d056a4e642b4857b0daa019c3e98759265646bcbf38557089a1afa36ac565062600b41d0927d09a2125c9cc907b069a1b54124876902161c1409e4769b16a1fac5214249812e0a743328e2f0492466a36ac6d50216197c09e910116c51b565468a4b00d60a2442c4637890e0c4c016927d09a20ad49cc907b0c6e31ac54f8701194d18de2438313005a0ad49cc863700ce58bcb314637862600b41d0927d09a241ec1a687fb0c6e0a8407c80971eee442c6ef82ed2c820a6414e8b248c6f0a8404b812f100a202440590ab10ca1fd431b84ab239e247c05b8a908c6f4e2455542b5890e0ad4281c02d06250ad631b8487056a32b4655831302b6140c54e42b58c6e121c83d927d09a20c4c0ad85830daa101c1a682b515622e3c442893e856b0ad42818aa88dab31ec5578cbd1986042c55f4639853a213a31bc4870b0618dc1a784068c6f18dc2438583080e0c4c1d0815b24fa134424b907b069a1fec36a876918da32a431c8b7c8ed31da40358db111c62a6c14e8a468c73181431c476991c62a2236accaf28562a7a369c34d080d18de24385831cb21b4c32f84a50626056c31b8911239e2acc4319157002a24fc1a68a508c6f0c4c0ad8aad15560cdc3bf8a5f069a18da369ce5920f6160c189815b0da6101c189815b069a1b54494912916d11b564128c7e8da731dc63c88e31519197e294810b12ea1da4c5e4487983629c40118e59090e41ec32f8c51185a))) (q (ReplayFast.packedGroup 6 0x15b408b8b8716c62dfc09ed6d5257612ec035889b10ca1ffc2924117882e0d343c3808f022e196c81a9687027a148c25f9042827b2e045b08605052e3fe208bc5650ada105c1a6808f022e483444c915722fe04f44b1895f16ca372c96592cf00d6024407c87152e9a13ac1dc83cf0a164d7ca8c949b16f21af48f842338a4a27ba09ec34d241a226c432889922ae15b420b92bb25961c5425c832d01f213bc4a4894716820f3c6d28508822f0d3404789571702256c1968b452e4a142489683071b4a120c08b40c98742037409e824901920a7404b8232849304f40478ddb196503269fd808f02be0e841a68cb7141e2844064832d182a5c94284912d250a0c1c6d284890a8e22b41e993b48193023c0648992827b04f432d85650f065bdcb6e42339c5e447cb04413d81ba04f4047815f074208cc047815f049232c44d584bb082e31d2124c09104920a2e91e96d484930d346ca808f140a0cb400297250a1244b494283071b4a22b408b4233819200142b287832dba4644402413d8cca0e843f24129ac8a483206ec34d011e04a406e808f025202a49228b7116da2dbcb6a84bf2576226479a871522ae1374965852d01f213b42059896825304a43c340dd811e3bdc1a680dd191232448188b6e81bb023c0af839d07420d34054813d16e22db425f832d16865c94284830709063d6406e8ff704b23f3a09ec3a1069a1a6405486651c5104a664693fb192503261a6972528b24e3a047c08f019208cc0949077073a0c4a094c537011f08cc064813d0af6023c2b5878d06a200b471886d51242550cc43408f846603249cc81a7027a15ec93e83130a56159c1ce808f00ce1f4c3ea85150eb24cac8d7812908fa5f9c2ab4129a35e135cc37855701e2539c98c84e5083a1d02047c0c906260e741d085670a5649f41199399034e04f42bd834d15ae0e6434c80a9011e09242638325052a1744094809905162aa45c3831d000904a611980c906260e741cc824924fa0e8426381a70ace04f456b857b0a560c9414a85d1011e0d340548129000a02640d380c906260e842b3813d15ae0d3434c8399073a38dc17f854105410bfe17f8e088493023c09e80c9069a069c18983a104664e64124922d05162014554871d19490a2e05486992c921f8c2fe424981920d3409e80a9011e04a40d380c904664e6404c85410bc904a6047813d01920d3405481a706260e8404c85410bf9023e09e80c9069a02a40d386990ace2b5c18983a10a5649f411993990af604a404784c7064a0a5431d824919222dc462f8b0b012e51543048e4e8493069c09e8c5d027a069c124833d1611092609e80c9069a02a418983a104920a8404b829d1c4d09262b3813d15ae03241a68313074249f40d382491da104a634c8a99152a291433287e4811f069c09e80c9069a49f424b808f192232140948b70811f08cc0d380c906260e741a68399027a02a42b3927d09ae26c404781a7027a03241a686990ace2b5c189839d07420a2c5b78005012e0c761b98e08851703241a68313074249f424b81a7027a0a2c124832d16850a2e1508129190d023e05897252c5e1d7cc338315062215442aa90a12a7e3e4c04740c9863a0a2c11980c922d6019c0ae912d0cc10c7653880c904660bbe033802308710ad65c9832d17590a2e1ab80c985de03241a982330f1a15ac09e82b481930bbc3cc8353054208cc3c680c9034e008c09e8c5118720c7425b8a83225a0a2c5f7431d804631443138c3885df0c7426882ef0192069c1199141004630b404c8f251b96496428242ef85de0c742688663019208cc8a08023096e49f4263899b1885134606482332282121218ec0c9004608cc09e914118710bbe06481a70466450424640c994e20c4c0d38233027a0bbc1a980c885df08cc1cc938f034e134428196d70f9d069e2dc823305de019c27a962f063a1b5443380b1027a15ec0d345b989ea0bbc11985330ea641dc3b48fee834f0c4c295856725821aa47e685b907420e7428b859f0b4627d49958ccf03ee46bc0d3967d23a913d6538802304660bbc033912d0df2008c18e829f04660bbc033813d0ece0d5a21cd12d0df10bbe1199141063a0bbc1a682332732219c09e843916f22dc46ec8a4c88730c74177834d054208cc9cc8867027a02a42a097c721560264522938916d50bbe1199141004604f41778c390466219c62192c1087230b2177ca0709ea0bbc53844398c7210e2177c23307324e3c01188670f2e08cc011831d053e0d4c1cc938f0a0649f424b813d152602646e382ef1a9e0ee48448877101e372a281c0230bb913d6011813d14f6134609e802304660e649c78d32863b13d428184d1063913d627a84d189a20d3c355823289a30824119813d09a20d62355c209027a49f4189852b0ace2b5c05483a1073a1aaa3cec20906b113463c692a509a11da61ce930f0dd61de23b3c56b0d0e1ec485795af1abe1bbc00d800d02e205d4052824e8dab1e641a882a08ba31744b9246d3aa7e4cf2355c6ab0faa4cf463087950d36350a355c6e72a7e350a34bceff04ae3c6a15ac2b5243e1cc48ec87b081931e342b5857b0a565484064835d0d2e4c0c0a390d089a314ac39e84d08c7321e447e4637852e36c22fec0a90d32592415045e5994e376455545c18ace5a9a2bbcc07107a2f122b0c0970512) (q (ReplayFast.packedGroup 6 0x5442af815518ae483444c9157026603e460e922d187505561a682f90ea61cdc883852f0fc20d34ba8808f02ce1ddc2af8183241a0e6444c81eb22ae1a3c95892cb233a0d7c67080f90fb20554bb491a1024a37121ccc7830abe483444b88991076455c8bf8dcb259650bc3cf42f983062fbc90683710d1e22620a8c02302a21d94064808f05c20a7c62682f914fe023c6c0881322fe1e0c4ff82b706ee159483980f9259e1c5419e914515e10be63b280c9011e05440b388d7011e11020a8c02305f21d940648151064b50941c6415185f21d9406482e10f0e157c290808f257a226444d9157026604d407c809102ce48b461d856d226e30bc19e832d04662bdc5f8840303060a9408d91cb0d12054412742f986760c943b280c905c25b5444c9157112e20ec855829f0aba023c0b0878325764b2c6e582590122196c17c8d81067a28aa17cc18301f21c5417c95a7312604940f58d86864b0cb43b280c9064a023cc1b4373ab0e62ea192d6d51132455c96580f911361ffc43292bb0a421d940648f9117ce15b489b82bb17c90c7e1d884df27950c762ae831d02b2143428c8d450fa50c762aa912485ff008c62642edabe22d02170c20901920d6216fd3db20b50aee03584bb0a490966ba196d4837b0bb417582df1be5044e2b6811282a702441a6865b04360874aa782ed2fae049467d8db0822f5dac5504113879e1cfc27384ef05c258e2064c34d019210dc05480991bf60e841ce8e2f1c961b4c12c8e1c81bb023c06e85231f210376b6b8b7e81930d3406e87870aca03240478113022e2e0490687831132455c8bf8dcb25964b3c3cf809101f21c5432d84170ada13bcb9c8b650772279c5bc4117869a06f415d811706be0e1c1c492692889045e0a980b1022e05dc0ba954a857706f4906889922ae023c1ce815f02a602c42b692bb25961c5407c91e709de142c28683cf0fa6145c2aa948302b106f620b834d011e255c4ad8b6100d606f408b89f11b0e0e6ca6a89451eca60220dec34d011e256c4ab856d07420e7428b8681079e1cfc27384ef0a161434175859b0c4a3bc42f14113869a03743c3856501921b2c164808f16e2253c4a58b6d0a525b542b992bb0f06225c44c889b0e2a1c6c38b915722fe372c965879f0126025407c80fb0cb606f4688864320a619bc0c08747117222f4779883702260a2e16f82bb1e4106f6047894d12a20e841ce8517037a3edc19e9782837b14b4a5e41178ada0d342bf85170d021cfc1e784e709de142c53487d70dd6625a06ec0c9069a037408b82ff0516105c4d58497095212ec7488c6913be10ac35c81bd2ea90a2e1a684171f76092414589e513c610ac35c9755098a06f60a981bd2b621a046ee42ff873a054c20b82ff1f763ed463442ff82a609247dd828b9f6a31aa0a9c6b910024fe208bc34d015249141a680a907423eaa06ec0970192023c06e811702a632dc5068a090f06372c402880b10761fd420b828b2812403c609428b8ada023c637806b069a1a04aa9873f079e361c64f84ef128a213c1758b911bf1054e08b808f02a6283c508841718e20a2ca048992851715b4aa9873f079e3284273865f23ea2a920a9c08f012e372c40290ab065a054c1af8387071204fc5374153811e105c0a983a9055227c20a9c09713b627643c18dcb100a42ac41d81532812403c5fb41538ada554c39f83cf18ca139c9c491f51515045e04b834d011e0e841ce815f022e32dc5068a090f06372c28b88051016188c340883b0fea31bc035900f18262e6cb92912d060e125c35c831f11a1045e047839d0742025c1a68117141e284428b862318e201ac0a985592aa61cfc1e7828b1941045e047839d0742025c1a68565082e054c08b428b89de0a2425292d282a701ac04b96dd10161fd41968b9b092e054ca9f81fb051238444a28d9e82a73a4437f97250fae1a0433a89a72465045e4ed89d90a2e554c3698c6503f60a2405c8e71063e384206ec097069a02a46fd834d01520e841ce81fb0da621d2064c34d011e037406481170f0e054c5c38b7f2daa4aec44c889b22ae219420b856d25962d8c07c87a082a715941a6808f02a615cc29184bf20b6225c44c889b22ae2194145896112ba1e0c8218dcb2596196c32e80910126025407d84170ada2d94ba6806b07724d7c1fe84f907ba1f9c422428b869a054c82d889b1132455c25f8565082e15b411992bb25961c5407c91e723ea23945214153869a023c5c0841716c218141968b45070e054a119c4bd00d6221c43287ff0465054e0358f3713e2361c0f583a8822f032406e8117011e0d3404b8153196626ac2af84a9097604d46538c770516202a0a9c097069a15940a9824913565b7425484bb1016329463a828b905e5cb4a9f81fb0512000c1104249812e0a2a0a9c565011e32c4b6e880521560cb400288d71b022a8208bc0c901ba0a7404b81170abe148c25f858711461fe40a9812501d5045e08b808f012e0d341249035082e32dc63896870c0a12f46fb845d1e65092614e80971e723c6c39d8dfa822f025c3328117097e3ce46fd845d1e69045e04b834d022e47d47828dfb108e4ed208bc665012e023c08b96011545045e1a6808f1e7237ec81a8d9508ba105c79a832d2d0e12f45fb989713b61cfc9eb40c981ba0d3404783a1073a057c0648787082e) (ReplayFast.packedGroup 6 0x2440fc865b049e060c4be41d192ce2d120b7c66902dd06f6047834d12ce2d1439b939506520ab20b7c10901ba023c104835902de057c39b93950ee627c43158a8a82df259c3bf808f2df21cdc9ca877302de18ac1d0839d00f206f41ba8a251fe2370c17581d12ed2170a0dec07915c22bfc14c416f84122b1426f413580462a1a091ce7b0b8a05ba084c023037a04d4064808f0246059c17180dd0d96148c7c88c3d0d12042462c8f39065a0a2a084c1bd0192048c2918f91187a148c08485888517148cbc785c52d9e22648bf88971a2215742b982c9283e16249e5864301f610ec337858b11723bcc41b828a837b148cbc7855d2d9e22648bf8e7b0b8a225c8d3883b0f0615cc164831f02df0de492781fd269605bc3a5874d0b3904d61ac812381ba0b8c09183a1069a102c0648135171e483495d950d11362dd443287ff082e15b415d8b68826b048c06e82e307420d3420587830aba06f428485212a4e09648b388df112e226444d865b234e455c4328589026a4d8c07c92650d3e105c2b686ff092e0bb20ded2b902460e7406e82e3074206f4205c34d12ce140a091c2e3069a0324091840b14a23494934440b8aba4a1ca7d920d147e225c8d3896727d2102a091c2e3069a03240918523241a05542c4889b01f22194a868b75082e30742b68b690f422e3a091c2e3069a0374091853705c603740918385257206f61a6950d241a0de45b88899037a1a3a29bd2b90a1353ec5a441238b020d3409187370a5e4e543b98ceb2c9a0ab4315806900f236740d98d908a071cdc29793950ee633ac77844f583fe147a26fcce72a91136eaa791c90eda466a25cc209091222dc8e48d4d2a9d12266ad8ad926cd10e64d5873709764e543b9862b17fe0ca4582441d93d23c1a095d5b1025607fa171c5230aba2404b6742499c3a08747a94101a41a4bcc44b40dd81ba023c08080c904923134a328cb28493023c08080dd069a1e1c65980c921e232ea06ec0c9011e040406e82490046313a124c0dd0192023c0808565196a0d345c28783221d0376047810101ba008c73982491896008c047929511e223cc8bf84db186a105c2b682331851092612488f125290926011808f22ae45fc96584db01f2307461a40dd8efe0404047834d01ba2dfc2b28153a5f25b72091c11b070a048a06ec34d0202023c0a990f1170203745b684170ada2d8411988f32529054e1a68101011e204439b80dd16da0ef42e741238eae0c64c2582e302450406064815302020924192c02318b509260a981012536100a0a9c10102a60324660834d0f0e092450c8cbc849303240808153198253ec0abc9670009054e080834d27f61e1a091c157264e0ea2080c32502a6048c29196cf112e469c080896727d212320a9c34d064a048c080855d250e259c0a98aa9049210720a9c10102460c941a6896702a64ae45c3415382020e1408d8123064a0d344b3855d0a465b3c44c915722fe39ec21c83a107a6148ca0f81530b1110e60ab95b100050c96091852325325b3a091c0c902460c940118c55069a1222192c0c90246008c62a834d1716092465f41238046048c4b3810082470324091834d0a463a2cbc796cf1132226c8bf886521e62e3c5ba8589082e15b425c8b6882473164290920d25763a2c2c4889b187a219420b856d097230c2080c023064a0404091843889a353ec002412389a2048c00244d1824643c41a685230e6e162474583bd168510e61a680c9087212265c587830a465be4bc785892942325221cc34d019204a62ae852302524834745978f11322dd438a9157077a04ca1c0d28915010406064832502020e040024101887253ec2ae8523241a3a2c44c810117cd10e662a855d0a4648347458899187a04068ab8100883b4a24525440ba51229321e9c55d2dba2e1a1d8c129171d0e06a7d8c54864b0c941c0812900090e0629196cf0f06464444b432581920c941c0834d169a4ae45a4438197e64ae45f7432581920c9429196cf112e469c8b78373865a2e3a192c08f069a0e3c0b39214863b1d4c18e93950c5a5ac439a92bf0a2e1f341c0431d8c5a0c92064c02301910556bc7878682a31c54bc740c98762054404781550192259c62542f98aba4602064c15502a203244b38c56819305544b381510192509454140c98aba0554064838b250a483444c915722fe471438a837306390b86297943885330a646d84155a28203240a886db15e903260aa82e112ce0322170c15505c20c4417c43258ebe4e548d59085257e1c9439a93411ad60f4a188c7370a5e543a17cc151011e312c0aa983708150b8617082f9011e29fc626835903060ddca0e8d8085f3023c17081511896270c314861f138a47c4896815485c30b84205815506b2148c0c1862d064a5b3c3c182f9113207848ab868f25960d7c07c8311183a0adc4ff8a5c8817054462b96e915050b860aa9285288607744b3815105c2315c17c829e87a70e0485743cf873a0e6c4d741558762023c0aa815118961cdc047815502a2312c62693950ea6441c614852f18922fac087835906e2060c34787fd079e2384474883b101a60e495492ca879f023ca4a8c3523ce03e490b415582aa0ec68a080c882ab05541ac43999286452217cc7830abe483444b88991076455c8bf92cb1b964b3c3cf80f901221c545614155869a)))) (q (q (ReplayFast.packedGroup 6 0x20ec13e42eba41a225c8d393e9241a225c8d3883b0f120de492787c32aea1d0c34f8ca5062a0adc1a5825d04ea3bec69c8c752e5a3242158d0631af61684187427d8f120de4224934b170d05560708155253609f4158829706050ac62c083850236619cadc82fe84fb055494d82ea82ab483444e88c911461fe444c91570a46032494d834d06a60d3c14b84bf05622cac0c182a302aa09fc3528e8104fa0d0c6564353a41a22648ab855f069e5b745c7434fa41a227446494292b6e17fc32d82970dc50d3690688a30ff2032475083850236483c14193fb097e2e3cadc8b2b00d203a44bc80af193242340ac434384ea09ec0098fb11f2e195cb3b4303a41a0cf425f88a30ff222648ab80c90e7a0c0c1518183179a09fcab180f91dca168c2d5832d249225fc6044303865a2ba217fd20d11360cf449d856f05fe08cc58242ff857a453a175d20d1136148c9fd873d0ade08cc5b491e501922dd49d4930482ab12fc0aa427d83060324ae080f91b1e49240488c990d2258fa0aac29704410386070828302aa09f466081ef09a10b8e9c5924e84fb055407082831bb607bc002852325ae2e2c14181ef000a148c96b920d11320a3c13e4155852e03820a8c8f10253455c91a917f0efe03240a8983881c304a40aa80e1198107f606480f90e6e0bea070c5230abe03849068897234e07f49f48cbc83fb483444b91a7107622642af8573070a046cc2582b70f120de4927834b0f8655d427d82750d3e329c4368d391df6108c649972b18ed05560948ddb241a22640aa8b8b03fa0014194827d964e56e40c1835f0d1d07f61c281fd2b7206d665f833d164d0556291815501925f140b7c3792379055696b800482a3452c73d8347056e1c5432d81f9248504a66ed81290f0e032490688a3113a1fe44648151097e0554adc82a30306088413f81b51d02308c13d8275065a3e5c7d88cc321de1cdc17a415582de2b9c0aa8c2282a3483444b91a7070a0544adc929519860cf459641b5897e483444e88c911461fe444b91a701921a8c85b815515ce0a8c0c1822082ab483444e88c9097e482444b91a7216e1a8c45187f900d23a64304914912f2303c5fe80af036905462c080c9070a046c3ab8319241a1cdc44b88a3113a469c3fc88c9252a12fc17091090546060c8678c7f05f608849ae8efb00d609f46d541299bb6483444b8899113a469c464812902a2055417182eb06be0bfc19693e1171d0bfe9f08b4c85d70324adc950916990b8e1588ae905770cb459542b186520a0619e8c2082ab148c3bf86a325ae4d8c3e184b316920d7c60284bf2b724824572860900d23a645fd91492dfa30320a8c0c9241e0e146ed8129241a225c8d38523252a0544adc83b102aa017c38a82b082a3148c0a884bf02360e1402f828100c60e62158c1eb30a90a062a4920d1132455c2af805f026640b403c840d2e2d04a609481fd8e6e2b142c0838503fa2b42094c737253612fc1408329241a22648bf87370a46507c0948589292a410c04883bd0cb658fc5874281a41a22648bf85230b1252541de8c0884ff02bc8a8967084431b8436f85ff0cb607dc6958254843f20d414041fd8e6e148c3ab80c90b1203e418882e103ba0bea0f7c0c9241d06d68408c0682f30c0c7d0416fa41a225c8d390b702a70ca45964113af8a0326047811301920d3c0118353053e0fa414581fb02a605bc32c8c352dce2014855883b1b0229fc96f8beb06e20d0c15b95210f5619fc3398f0c82df054c047811301920d3c0118353053e313c3c483792ed6512c53f8c350d0a059c0fd841d1bba2aec1c74153811e03241a7816701920d3c1a98023053e07ec158951f1a0e1582089c0230abe03241a783531b2e0a7a084d26b026504063c4810081c353e400240c9811e038408480c905fd037635693428193042404780c901c232ec3c4834d0f0e03741bc81fb089220fc4209235105e203447880970512088432d944b2dba04bc646855901f2307420b8cb718e21d1440387c719421a7cb9c84c520f22b1cba240e18226042406483250226042406e80c9069a1e1c2af80972dba2014405915710661fd4417889911a631fc0a98cc30a42161caf584970952326c657842b2e5a42041f18ec10d3e02bc0fd828904fe038410f8221033605e40da8003165a0e8431781ee82a7032408481130abe0d343c396dd22ae22644698c7f01ba513c21c411380460424089815329f62fc20a9c109069a1e1c0a994fb1432307a0a9c109069a1e1c89f874330f9044e4b39251021212141a6855f0f0e1e240a94109804605bc04780c90212044c5538c4f0f060d34bb58b84822705bc064808f0212313c084808f019205bc1a68b850aca5b74405882f0fea201441d80970f06284c50a80dd296a0a24807983b0692088460b835f056e19ac08d8315191e1d8420b811318e601ac42788591946125c1b4416f8576008c084808f02de312c1ac820901ba1b2c16481fc857705bc08480dd069a1b2c04782c905322e040fec7450aca1dfc1bc924f22e623c438d9157246a45fc9168133307207f43cf866f01f622e4196980e853315943bf81528517008c4e241bd80462faa0b7c02302120374047816f037a0a64011829f011e0a2c152897c8533259c5f5428b80460a7c2b2808f06ea45bc4789157246a45fc6e588a51cf6) (q (ReplayFast.packedGroup 6 0x3fc415b825d0695048e0b680290246546c906889922fe455c291855f1f221624b6e8dcb259e2f1c07c8b3d01221c542b6842109de1a24b9c8bbd0772279c5e74123aa361dfc906889922fe225c8d3883b0abe15cc18f812282db546c906889922fe225c8d3883b0052157c0b68bdb13122f743bf812382464b3a0b6d20d113245fc44d8523005205b494d8be317c23e449678bc70e2a15b48f28233177905b6014929b241a22648bf852317c63e440b6858885c30b8418c4339a4121a8c14b86030c021e149b042ed8a5e1cca13fc0231756483444c917f22ae2ebc96792cb292a09c638a80f92ed22e9212ccb9506862e5a0e4cbcb06862f0a0e3c6910f65063e9f48bd882db4b3c07c949f178d04368ca8ba082031cdc259877319f61582049c78d087500a606480290b0626b2027c339111100a60148093055203240808183009e5214a3881ef010209f49b9404f8126040406480290552054c027816d031e308c0da810c831f05b408080290126013c0c781b583060aa4064862d0fbe428c6ea85a90eaa07243068009040e4b120c7d20d112e469c9f494fb183d05b601483851f960406064802901260aa40a9810130c207bc0b6818f29560dca0c7d4ab169905b606482a9074a0d7cc3094fb0552157c8d494ab169104060278100821b0cb466141019bb61e1a049c0290202254c04980290202013c7e58385071204320a8c6832951024e049810112a600a2049c101009e00a42af816d06be0e148d48151012605341d640938a460a9c3c4809315ce1d3c0da8b0d20b2511c44b80f903fa469c0c6818f268e1f1c297873709da2c5c34f849307ad06d6153868907922c0c7cd889710f2469c3e487c7162e1a7ca064093812601a4194828f00ca303c60384c5210201e45fe84bb1b5905b60148fcb0201055619e832d15cd054660f83291651040608080c90b060544961415387120e92086c153184504060808385009e00a40868787055a11e40da8329169104060278029020204343c388ef282a2e3a086c0c90b060542080c029009e137c086810082a3025c7e480008203040428484fb0f0d0436014804f09be032401198671bb61e1c20684791d421cf44b187b30126489c37a8e1916f1019682c8e4500c903f672296e281f742ec46a40938d5a3a62027c0290d96013a032c4b512f1013e291855f0ae61e0c7c8978f241a1624a0f8715112e226407c80fd01f6025c04982f710760c7c8bf82b70f3e60e41a485c502da191433788b90fb609c4086806504d6013c27c83df0852162a070c8bb104502563c18151269100a60708029071223bc2af8095241a22648ab96dd2b721e1a070c0e100520e24adc80958192025401483892a120c6c00240e1812a00a4906889922ae0e24477827f07a61f3c0aa920d1132455c1c488ef04fe0f4c906889922fe148c06485830f06507c2c492cf01c2096404880f90e2a196c0e3427f8e6e0ef20aac0c907120abc1d24095852e00a41c488ef05da055404a82a307ba03240c1905b11461fe444e88c90a4612fc13f822120d61a7c2ac80f90d4a0ff41968c0f288e301c840961126ba2e321fec523012a00a41c4905b11361ffc15182ed0b3a12fc4778c1f021e0dc409393ad1cf10f761c4905b113a232445187f903060a8c06483dc82ab0bb42ce8029071223bc1fe815506520cb459443fd863600a21eec297097e088434f97a907761e5405797d12d52448a18dc389250a4b6418342ed897e5e5c45187f9113245fc8ab889710760254064855f0b06372c96592cf0f061e7c04880f90e2a196c17b82b72b4e60e41a4828304e203a40318000812b416c44d8865113245fc8ab88970052450425f838911de03242af858327f61e1cb6b87831b964b2c967879f0122025404980f90e2a196c32e80fb07ba0cf415682fb038e0cb45a184210ada0bb20e3c75f02364a148aa81d903b6071c208902f0906582c3ec84dd06363e221eec5230ae6157c18f858312ba2dc4210856d16ca5d3403583b926be0ff427c83dd0fce162a2ced1410051166e07c82fa877b483444c91570a46157cb6e87871f224b2c1de8b6e8053160c014458b8aca4f2a12cc55d04b1161e36585fa88830cec220412d80fe04b20c8c03f03210d661ac91a2869f086c1a745618192558a2acc0c92b810ce619c86da8aab5edc37c45418ace3de229bc0c91091101e06484068a1f16f46874503a5ce432227dc0c92825137e06483a489a3032498244b38ea22e0a24dc0c9142d11e6064945a8893023c6b6443b8192489217bc0c905ed0bee06482fa85eb032417a42f381920bca1adc0c906b50d56064835486af03241ab443988c24662211c0c930a5107604797b8882f03246a4440d855a0aa414f440b852e11e21d8c08f16ad0e668bc81f485bb0b2416e4369811e2d2a0d3c1a727a90d6673e92d486a714444c3434f9e9e37d21a6c08f203d0d0e2ad849a861f14bc9314303897a1faa17fc0b927890226287808885d7159c9954155983e0cf457340e181921624bc780f9267100a60708155005109f606486912c1a515a0dac73101921e3c2b7852f13ba558c0b885ee805306d4002802929f60cb465f4029800a0324adb802929f6286c50e8a22836b3a841c2811b04fa56e417581b484fb483444c91570abe09f4b6e8b8a84fb3a849068897234e) (ReplayFast.packedGroup 6 0x4f42038ad5056a1002245c0e108fe122c1d18385070e120c2c44095812a28da2c5c705027d162609e8b21163e28cc88e963b163513be351920922a64df223fc13d09de03846fe83870b120ad409e847f01920cf41998bd288ff04f419e847f1545162604783a6827304e45744571a60228e227dd1f9065a28da070c31309f6122c2b8813d15c22c7c590883d138203240708ef9060220c22b8c4fb09160d9c1c483a889f713ec09e84ee8a9b101c1d14509a2ae45fc967871524760bda0b6c37f0d4605b227dc4fb230e0d7c147980489f704f4194833d182513e609e8b1f012a238c59044f1b01659aa277c4071e55124ea158cba812b28e451d8565012a00521b3c13d06cd120e04783aa8903159404a4335866a59ba23dc6a325650d16593834515d110a633d906323f65e520a8c5a1030e0542208cbbb18fe20f45fe440d827a0052200c33716390d964778014838f071c58740ef86ca4922032c52f0ade1cbcab389250f1e27743da87b329ce5c6c02290630a9a1a449e880ef00c90ff695286870a5620641f2c54110a10f7e0148014831b0634004808f0a56159c42382ec87bb160c00a43cd803600340b8817508960294344824c877b435400a43ad81c23e821becb2b146e4f94572434b88b23f121a2c37d161d0d060148b1c863f0cdc56a42ed879a3e8a170d0b91dc90b7eba7950685870b0c7b1428d8eae0b8213fc64704a109c6291810b23fa534a12ecb4323f22dd209ec271027a06e412e4271837200a409e827114ea041c1968aae84e303240838029037204f4557855f0b06057cafd83bc827b06e4083813d04e2435413f88c3051909fe2af8897113242ac8ab922104fd09c69448592827b09c40dc8107051a041c0dc813d192e0324014858302be57ec25a8cc306f6354a138d3db118506e617694250052157c0dc948d068a523486a834a837300a4a128107027a543454b410782024504033962f020e09c4080914111d9041e080813d020e1e0c8a08067215e1a7c3a983dd265206e4014855f2a364834a628a5b1bc2225a0dcc0291095041e8a0907706be14bc08387151129041e967978f07ca2382080d425020200a41d68ab2820304f408092892a1a041cb788c08820f5434944852f020e513c8ad848118c5041ea86928905be3252080c13d063e040408380290abe148ca8d8340820300a42c180c90e6e259c9ca80010ee64fc40808ccb2c0a0a9c7d081b913d90c7e18f83ddaa3600a452c885f14bd0c7e39b89670052148c9068589112e03e441d91a705ee0adcc1c831f06e229da17cc55f0efe5d2450582f911c223a427b90ab23c25de442943d38216499a1b9c2cd1dd504f6a1282ed04ba0bb42b6802908420dcc1e9948d027a295a1ebc23311350f4e014951b14c10f264b383c8851b00a414643c9819614bc749873723ca1dcc2598ac50be2263c2b043bd92662aca146c47b05190eb612e94fb12ce29d2083c52f22b61c5408392ce86e7148c2c494a12f1d0d2e4998a6486932d24a078b8e8687060c13e434194a653e4532417982f246f218fc3792386463c00242ed8192160c014936a856b0e1c8c3427fa32a2e7a138c0290232298a12ec0292a36298a12cc2d91d2d087e4d28660839313c41f59280831f16b42d986c11d8905b610f90b680db01b445440e9852e02e40744159ad76182c615413182ee05c417a410d94060952084d5471e4101963aa92ec8053546c0148065021a15540328023005204c4084896f12e20bb2098c02900ca008c08682b500ca00a4a82827e821b01942c1816711ae0426014806500462ec403280230052157c084893317590426906889922ae157c0848023241a22648bf85230abe2ebc8a585891f2209c2032d51b005201941c497ff20ee019c086962f29361f5435c81310d3e1464906855f22b203e4091854902b202bc0e4832d04b104c63e087590a32142c2b6812329ce23fc8d7810509ca53b406292dd29be11b2086c02900ca0e2483b810d0262578c5ec41318abe00a4032838920ee4834086915901f2019c2c184bf02625ffc1c4949b0faa1c3c28c81230a920564a5994c920263f3c1a0903c8263157c0148065071241dc8ac80f92ffe019c2b6949b0247142c3ac9112821b00a486a8065aa36483444c915700ca048c29180290abe05b42e5810d04ba157cb6e91a902620d7cc1f410da41a22648ab855f021905b6014806502da157c906889922ae063c086cbe1065a04320b6c1230052172a098cb2f29f22cf2032d51b02460e140328131280e0aa445f41318052048cbc5806502360e142c0813106a21a1c15387b31b3622d40ac8ea70cae3e62098d20d1132455c2af81312dba2cf2098d20d112e469c68d93e916710196091978b02360e14014831f22aa619c906889922ae226c291855f031e2f744cb8be1052e5b7459e835105460194098944701222f1c2b8869128c609440c38657255e11b43dc83b902da2ef4272913680cb483444d80f90ade08cc5de9137178e0494032431f82465e2c014818f17c20cf456e418fa41a225c8d39295241a225c8d3818e81674e5431682a92bda177c0cc80b3000e06b4ac8425da9f22e720b6c4bb0801048e014816d0246164c014920d1132455c44b91a71076148ca8d855f29f25b743c48379173e1e1c8d487c3070a046c1538bdf3096))) (q (ReplayFast.packedGroup 6 0x40c03082a32b3a056c93e852b0306023c2bd815320f621ac1a5828d2b3d0aee2b3852b0306023c15185591a9e047c005834b25fa592c851428d83060a8c70696732b66590207ac18305e6156489b80f52ce63832091c129011e018415183ab074a056c091839304ff0184151808f075612b42b386b70a66056c2bd80670ea64ebc85787bb058e1de4ab8827f1a9e5c6c55b427fa4fa023c076827f0575048e09480610546023c1d5815b074a0e4c09480610546019c295856724fa0a3409182eb1a9e1f442d185ab0b620aec96088190dd655da15dd27d0a561b0caac84c72192054a146c5670a56019c047806105460eac0ad857b235e23fca3d97e70aae0a340a88867258220644bb963708690a3693e857b051a4f04b1b81ad237607b452781f50e0e1022146c5670a56023c2bd910b2b3e53ac07885570cae1144226828c856b3d8c8eb8d3c811b159c295808f0af60bac88585b10e125884046828d8d5209420a9c5670a56023c0a9800905d906ce047857b226e47948d796372c665f9c103911b295105e630f977a82ab2f745329223178d054e2b3808f0af6214416f8fa280df01bcb0e412982a604a403082a302aa02540f7840c82ab04f40a9812900c2057c15a8eb9081a060c0bc412980c2054c09e812902aa02540c18e2302f307f40bc415580c204a4151816e812b0e2404a4129825204f40a9806102aa025400a4155827a0e2400a4129827a054c03081290c5a057c0aa93b10ea60e4a094c13d02a60184151815f02aa0e4c0338753075642bc0948171030e090c9d89421113e031c85c84b30d7504a60af8f1b1de604a416582dc82ab0a8c04a854c82a7054c03081832b720d7c0bc80f902a905e699b898b056e1c5417a416f82be56720aac2f305f61c5415b884282a7103486a813d077e1efc5cc4139852e0012094c29717a1038617d80f305e90256adc907680c303840d9812900c202540ad8a3902720a9c9c88b2d2856054c5944139964a1c04581907b22e102560d98061027a2c7a030c061054e04e40a980e10272056c0948061272206cc153808f2c0a0d7c2c1858b012904e6094806127220a9c0d981390b020e1408d828d00522c841a0831f06f2120209cc12900c24e440d98139289e103409e80c9146602d40bc8000827304a40309391054e06cc09e8cc909f22c72030c1b301c204a409c806102b6023c664858b146a1c6451d406182b60e1cb17854700c21744b92850d0616164491f808f203e439c7d04139825206cc070848b00520c6c2038b21005205ba094c1b301c204e40948ae7027a2c7c047815b2c0a28e41af810f239a205c3fa8155165a1d3c9f2869f016a199c58b941725f62c0ca888b0c82ab24e449b82a7066a05520a9d2c113fa023c1e6841507c904a609c82a7036603840a9808f02b658141af8565068a0aec5748a29027e6104409812915950aee09c81b301c2054c0ad808f2c0a0d141af810f057627f4960807906ce28ec5178a2d1c9a1d3c90584b107c228c21b3d1f9239a2c3c582977311410d16047886706890cd604787530a664ebc19a8778868b031c2a18e8c82a704e40d980e102a60d145708ae9005228a46688b18868b03840d9813902a60a9c23a8029080e2c844188301075905e62788e8c82a70a9c09e836715c2054c1ce848e827306cc09c8ae7164a03840bc8b2d0e9e0d1458f815b0ae10d162af8029097e5ddc51c4179836604e45738b2501c205e41ce8371086505e60d9813902ab0554594413982f203842c7815b03660d1409c8a28868b163c07081b302f2056c0478cd1068a10cc51a4345a3f20d14593907b0e022c1215dc2bb09f628ea15dd1f9057505e6070858f0366056c047817914522dcc002417982b6023c0bc839f1fce0a5c3288a3482f33c241d2828302f1163e0d980e102be00a4570858f080e2c840b7c8eb02dd163e070815f0712163c1ce95088b1f03840af81b3091f00a4588447583660d9a20ac5330c2e12b42598676866b459437292770b620cd21cec0c9073a41da19ad279295106ce07081b3011e03241d0839d027a103486a90770e1e0a3c7ef83352a7106ce070848f036610542998dc10eae1de4a18857b0ace259c2598d29072e3b24153839f0c9e58b220ac0e1091e06cc20a847502b60cf4147816f156111d6034857b0ebe4e44b1780610a8e14346948dbe882b03841bb887288031d1498041d38e6e44fc3b98755315506ce070848f03a60a9c20084150a6606ca200c1d3073e100420ac15b065200140348415067a29ca0e9c15b03a6163a0d9c329054e0014034839f02b615ec20a8a770d4611d46e181b32c9a36720d9c1b304d636441118da688eb01e4c03966b20f6420ca588a6b0d8a11d223fc079300e59ac84186c4882b02d499988170fea44ec9f941d38a660a3c2bd964d08fe074c9d381c11b623fe403c98072cd600e420a907b1d0202947fb80d11c5d163e147806902b60ca46d8833d300e59ac9df8a72891f123c245858f070a046c2c0828c8b1f122c070858f051e00a4194816f182d163e245848f071210022c4c7550a6a5dd2247c0e109160cf4014828f02de46f465c83710636304a245c15f01c111fe6a0878a80c358bc3ca85512e4a1d7c2bf8d772b0e2c4c2fb943900c21b0c2c7848e8803450483b40e181c211fc245808f0192) (q (ReplayFast.packedGroup 6 0x4e619e8a3a825f0184046921301960a9c151833d025d032e0308351011a048c08c815b24260e9409c8143019604fc2b58351074a0d7c0a98155151a4d2c40388f11536455c60d8a950ac649248ca80f92e02297a0aac35114020e920a9c74520f65a9c36284e11536482c54a413f80c20d44046812302320e940a1815b2426280455640cba85601840918351074a023490981390286054c1a883a506be04fc40a87ff02160cdc0aa8bdd18f2060c39e80ca82ab1c049118bbd0686318a0a9c06102320234909812302b60d441d28139028615ac83d96a7018e1b141a883a506be484c05a83371d0205544f081830e7a39bc18482f4828715ec95283cd034e05440c281830a562b24b568819061a0da498a8fcd0c360e6209cc06106a2048c1fe806106a2046404692130246056c1d2835f0ad60cf40978a351476436c351829702de28b2097c139066e04ba09cd42b164d04be200835115ba189c39e81c68247048c097808d070a619c030983f0236484c1a880291972283465886a3002a0de439e87b3208a595c31a8318825f050c0468123070a619c030983f0236484c09c8a0502a60a8c8aa8015057a04ba0a9c33d163504e6046812302860e14c3380610236484c09c82bd02a6455414b8351307e0a8c0c1818d030e1a8c1bc8fec831b44bc360867b0499061e0c182a306a2285483194a90b4235ea0a9c139011a048c0308385307e484c0a9837928ea437c3ee873d207e1dac823415380c202340a19213067a2c8209cc08d028601849098014825f060c158408d82320234097813902b629cc08c815b00c20d440a98393074a0a8c19e8a2882a704640ad80610ad615ec1a888ef0f1a1ca4b42839f14d6001404c82971c5e14ac3544139825e023409c8a730052304a09cc12f02460184bff8351005204e434387b3066e1cf45cc41399c460d4409c87f0825f04bc046811902a6056c19683210652298451b83932b7105beb538b7a82a704bc08c806106a2057c196802902a61a1c3d9873d0029054e65c8351196242dc14b86a311ea1fd44648329163a0a8c00a818304fa088425b8c8a82870464014815e825f023403083512ffe1e3439481290ad61124487960f0cb61a341968aa912322a5c0138d89025e2a72094c11900c25ffc0af408d825204ec0308351011a0e4cc1f8005074a0a8c0a191eb1841050ea15828115d1023609d811900c20d442bf88ef0f1a1ca41cf93df0ad6243cb07868d0cf614ac3c7843b0d52112c0139233021e023444991ba825f1e3c35d4129827601841a8832d02520e4cc1f83a505460ca45918b2b0d460df2094c13b00c223bc3c6872906be04a4224843b06422d72094c13b0247057c08c411f8ac216ac2db83ec823b130421341199efe0182087d5dd2172508a081c71520c103d69c092948197166c90b409586fe482a046d6b706c2034c06c8dd680c3023406589670196023403082a3012a120c0ad95b922820e4a04ac13d01960184046818302460a8c60a810f03fa025465d878906ea1d3c0da8cb30d461f1c47987ff242e31c431885892bd90256151809502dd032e04680cb00c20a8c08c80f52b72040c295856724fa0b7491884cb22860c3480e410380c203d404681190546047207ac11900c2023407a927d05ba040c15d40f582320184046818301960a8c2958567051a054c0c6811f01e9046608c8061011a048c151813d196e07bcadc8aa5070e124a08cc123027a264c65b408d824601841518129011e0234241815b074a0d7c08c8a63025e061c5c493dd17b6050c5dd418794c60d7c09f8b9f103623e4a68412f825209fc046411982520184151808d0906056c047812302322e249ee80ff025e2aac548806b052e36a49c98ec2825f048c094806105460234241815b02322e2404790d501fe0b842998dc10eae0e941af86b70af6042c09f81871026159c2599157246a1e24aca8347025e0adc0fc80910342112c12885bb0cfa434c323955d0fd1046609480610546120c0ad8123023201841518129011e02341d2835f0246042c8e688150ffe03fc1e994f104fe061c2bb907b08210236094812300c20a8c0d1831b011a2f7c53190d528562f8a046c061054604a40d1831b024636cc03082a30252068c18d808f024603fc08583a521aa0d7ca78852b011a206419b8c96834704a4091806105463c7c0d1808f0756056c53a8323155d068e047810b074a0d7c8e688150ffe03fc1e994f1066e325c83d8c7a830f473440a87ff01fe0f4ca788c7f20f6326a094c40d21aa048c09e891d17a9048e03082a30252023c091852b0ace0b7c0c1927d023a206416e88510de21fb208ed27d12ce060c295857b031a054c83d886b16620a540c39673023a4d720c3c2fb226e59045988075023a59ca046c52b0d9e159ca80927d011e15ec0d18187030a02348d797ab21420c2c2bd907b2ab206ca046c18524fa14ac175910b0b5616c43ad870905ce06848dd808d0af641ecaac830d2151068e047815303460d2c6a7431b811e056c1c283a286174144a83825105db2d4c10341b3a72659cc0d9408d811a131c98a41b3861a07d20d1c5670a56054c0d99393034607da16fc1230252160c1de4123825201841518123030649f415d810305ba054c1e4828c85bb49f42b3852b0306023c1518819246221443788e0c851b) (ReplayFast.packedGroup 6 0x3064c088992f2e03042548a46818315944c08899257a13dc409932310a6203c80495d4811b0304011829f010a03ec83d89fd1ed249f424b91b102b60a842c183b9011a0054b1a896701f204ac1408a3f148e292c29e8a42825715943cc848702271b5c099408d81f6008c14f808524fa11341e891b10ace14cc2bd91410ea6435483b929100ce1f441cf85570ef20234bd58ef11aaa22ac0f640fb810a008c14f927d2362159c29980c101f64a441ee80670ea658bc8a69355073e592c3bc885b1de103ee93e96350e6e62c2060c6bf054102160608113002a07e43c380fb0182008c14f8067025658bc0428b4923122ce2095c1130182008c14f812b166e0c8c5c041f982260304011829f0f320a845c08b3703f2484c1918b4483f3044c0608014825743545a240fb82260304011829f002a03ec0958b8081f7044c04280fa82270304011829f005204e408981f9147e0c8c51e41f98226008c14f8139018207e419b8b2e83f33f4c089c023053e04e4060906516910306060811303f22e04014855f149a054c0498523069107e60608113051a008c14f81f9027a00a40498fd329f629420fcc0291186225c8d380c1147e054c0498d2f1699054e011813d053d044e042811282574e64526411381822d2401182a12f8e42ac910815306250306011829f025603040a98085022629320a9c29f02b6021452640c1818204ae011829f02722e0409580fb81f62922095c023053e04e40958b81019250ac5c2838702a60ddc3f8825b1f7d054e1bb8023053e4ccc9fa8813170a455c91a917f070e23bc3c392cb30724b3c07c82b70e2a0bda095c023053e054c1c2811b0255054e011829f027229240fc8b8100460a7ca9f8295170a0e1c0a9429586f617cc9a540fb805203ec19b8b3684ff5ffc00a40fb8052160407d852d052a046cb5a82a316da02a413f42a38842479439e878684ff03240148023053e255c4ad827f0f0e4b94957922684ff0264b6b84a116fe1dac19e827f1c790a56014828d865a2d1213fc62f055903ee0148b6101f600a4011829f01262e143a2827f16da134407c92ff249109fe0498b850ade1e644aa8959086e4a4c5bf84bd046623cc463833881f709fc3c3856d00522d840648023053e0a341968233168a2024473838525964b3c07c871509d60bec23780fb03b6017a146c02916fe0324011829f065a2d141c2833d280e0ab213fc029019246cc5b64085810a09fc18980c10ace056c521923114960a843cc907b0d3202a49c3427f818209fc0429399054201ac1f7808f0d7e36fc196934d147e1d7c449427f818209fc52892c9010909fe060827f051a292c060852b0ace0a8440c8591148a132c17f8a46851b0a849648f5f053d09fe06082a10ace09fc11988f331860a06528815b010909fe150827f050202a436587990d3245dc5ba4281897a181423d82a084ff0a8429585672da641045be8745046623cc86040c18f460a82042c023053d0176044808500ba030213ec023186908ee01489c28443008c4e3420b804625ba0f7c4ab094a30aa0e9c023125506d629b81d303de000c4d78eef1e5a0aa40da41ef83a601846838de70552386a0e9c061073638141e741b380c2347a0d1d51b1c8d04e609e81b3005204e42c1815f03de0184064853703a60d7c1d481a32ad23bcc8d782d903fe3cf43d58ddc83a70184c0281d31676063448a8f1083a70184ab481d3235e07fa0d9c02900c204f49098d25036649a452841b3805204f4bc5855f00c2484c69291a9036504e6014813903df160c9b541c785060e7cc02413980c2032409e856f1dce5e2c01692130272071c1af839b0972341c0e9cef3300a082c78841c780c203242b78ee7005a14dc7978ef3036b05ec664413982720ab20d9ca4d25122e3a0d1c3c703b211ba0d0c2d91e79050e14487f081f7050c07d9638831b0cfc0544187810e536a097cde7025e26ba0b7c2151f61055670191271e95054ebda97a8828742ec481413fa522342a09cc333144d04be040937082533bcc79c821d1bf5048ea868b74823f2f845ee8bbd0e92161208ccfaf2e11032e3c9872a811b1d5492e40658ade5a02030c061011a5e2c08c80cb00c2023408c835100ca1d5c08f82a3073e057c08d83190bf2000208fc06500c204641a8920f02bd0196030808d00ca0a9c15181390e6256dca1481310d1a19ec11d811e80cb01841a8808d02464ee40324123823204a4030808d06a20e941c9814d1dca04bc09181392b6e1a34511413980c20d44032808c825f0184046835111f60192091c01b001a029422540cb82b60184046835101960e4c1d282a303a60192065c72f0839023608c8061011a484c091815b019604e415382a3073e04bc5588aa9146e0de43518069208a11fc6e1412f82a604bc65f413980c2046404692130246056c1a880cb074a04e409f92a50286174c03c9405146d04fe558856b15520a5c27092950d8a23d4b538c1b0fea2a3c9e68a96827301840918351074a0234065813f0272054e085856b016a4fdc9ff87ef103623e494a8789126a3294b538c1b18ea5444648413f80c20d441d29213025e32fc09cc14307f904be380862718fa41ec64c40cb80c20234091811902b615ac90980cb054e0a8c1cf812f027204fc19e8a3528ea436c36296a7145904fe0ad833d1991))))) (q (q (q (ReplayFast.packedGroup 6 0x12d46414133811e474a095cddd010903fe01b971e81ef1a1c04240b18162008c4b780f70b0605c400f800d02ee041407f802902c2047e74e82cb1d2d04767888ef3042237ea083cef31e420b4c79e40f781ee02c4105817102ee003400f8105011e5fca081c6f501f503f605280fa81ef02c41f440c182ea05c4225947f010902de1268f4b010902c605880b700c20214102817502e205dc74f87ab01820e6c0ce80f71ed63ef4109901881ef05d40b88228818302dc0588061010a08140b881771d3e1eac0ba95352a520b2c69a9550816f04dc058c061294a0212051c0a3016e297c05892c917a102de05180b117a2159c05b8bb72d4e41ec80840b781622f4493e84970a560184042809702160fbc293806b016e2f24aac83b1178102de05b939f271102563a780948163028c05880c117b60184b008084818300a452f928917ba53dc47740b18052297a051c023175501ce03088b680430184683401d80462ea200bc437013619ac34c80a91c7d003e0108029003a04e4083800f065a2422007c00f002e0ecc05180f913f21cf400e80210272041c29095bb066e25b2007c0170766028c07c89f90e7a1c5420c80210abe007409c856f121e003c0838073066e047a051c01d0042041c2908061010a025c57e4021820e005c2b7801d121e2b2450a874500c261f4042401d8046003c4e480170ade041c20c8ac913760304145400f802e02c4b56856f0afa007406480a30f4e008400780610351003e00b80c901460edc058857d0f4e3e6407b800f0b4a02140cc83551a6214da010c01d0192003c01081048147005c1d9800f0042627200ec0a30b66007410340a3801e007400b8e7d014a028c05896ad020e10640b3833b122d028e00b8e7d001e169403080851d6e0744154819501f5005e05180170046274200bc023020e028c07e828b0a42005c7c889bc81fb053c2d280170b661a4c03983b3003a03f4047852b1a9e567c367905105e206aa07ec0230146169400b85b30d2627444de89c90cc6059c79c40178162306c051856d01620ecc00783b7002e0a2c07e84670982059c03a8dfb1b0e033408140fd81fa028c145845d055602bc081c0230052054a07ec0a30ada01cc05883b320f20474bb881670122040c141802301f9028e051813d00c202142d985a50d36556c0958a1113d619ac04e8e5282570ecc04786a70255028e030800f003a028c05883b3076e16cc2d2856d026504a60308085031e0e84094410780e607e450f81ed020e06e4506410783da01840fc83b3001e16cc00e85a5011e1a9c051810702bd07e603985070ade01cc0f681390052157c48789b312362884bbb93e5092e1a7c76241d18b4a12440e841ed80e6008c4e641d18dea3b120d5c20701f506a614580291e05068e2b596a6831f018426d808482a70754486414fad5a02c2039c073029e03e41d9802301fe51444b8414f82a601cc011892d00d2053a0a9c073004635cc0a7c4ad05164ecc0148271121903f64e489c5137603f482d40738766003c2d9801d0b4a01840518eaf00e6080c0c784ad0356559c34984dd02a60abc31897ef2a620184007801d014602140d4815280e70184007801d014602c41db85b3076a080c0398d792172068c24a40738b66018400e8203001e028c04285a5029e01cc0a982a9032a06a609580b38742147a039c0730dea1ba476240738b66018400e8203001e16b42d284df033201cc31680b327ba2cc2039c0b1001e16b400b80730352364c0e884c9125d0746a1e892e829f16cc030801d0406003c05180850b5a169400b8385035a053c0d182ab287a053403a9591032a07443748ffc83a301840a9839b0255068e37386ef02a5053e030800f003a028c04280b10afa0edc2d280171d8a3f6478084c5029e01d4ac88195034607441cd932f1a85074600e948b0dea04aa0d1c5b30b4a0d6c0afc69b0255054e0308085001e16940918d430192066209bc06106b504cebb88467098a1a52095c5b3003a080c07d41239c2a0944042410781620ecc1db861482073a0c0588f1b1e72008c4e489c5097e1b6479a8f37098259d2080c45d220503ee1299139010903061eb8f9a811b0ee42224085810a0234060810112ae03ec2038b85002a040c3c3810714921cdc847959501f20adc17b41078aca040404680fb002a2e140838b4522de20c447882b70a11041e08080fb002a03040428023053e1d5c1c2811b06321cdc08381fd0a5e42ec0ee950e820f008c14f8385010a1d5c08d8315056e040404680fb09fa2e12081c3b31b16288a080c023053e0214081852f01820ecc080872f0ade041c064928b2b6e362c60c81310a2243448fd410780460a7c0428103005202340d1410382724504330810681830214011829f018203ecab3810681f703ec8a0808481f70234011829f166e43541908b4481830234042852f2ace030407d8b85002a1cdc27684e701f21e1c0468103211e2922081c549011a1e1c011829f237214745a240fb810a559c0a940c1810a0234060815f00522e140e880850e6e14bc27680f92ace14743c340c1802a00a4060812301f6543452240c1810a559c00a80290f0e15b409b90610e2a030207dc0852ace1e1c00a8023053e04e4a8682f902060972060c0f913022264bcb8497018215f42158a6908ce196c0488b670f35) (q (ReplayFast.packedGroup 6 0x824ae7430d841233ea17cc2091a110bde10490b085a70824a9a42d1841256c2160c20928f10afe10492f4856b082489942af841242ea152c20921690a661048d7484ff082486642558412424a112c2250109093e33d8084848b09140424185830a02120ccc209033108fe11f8084846f08dc04242438486021211ec23d01090906120808481430284042422b84560212111c2230109089e1138084813f027c042418383060212125c209055d085e1528084840b082434c420384aa02120fbc24f010906d612580848367082434a41ab84120d6a0d4c20906a906964038c40832b1a440424133a4fa159c295808f124a1cbcab3878f028604cc3d980450f2211649e882f724e9050e0478d8b0e72567a097c5391f460212054c02318a9005e08b81fb002e028c0308085012e023c72080a920f625146df812700d631da093c061308d005e03080850f32045c0478783025e005c093976b1559049e0308085012e15944168a952dba128440288090e2a469c43287ff22de0014a188aa90a524794885959f151a03e41dc806b024e14043b583fe825f045c0308085011e04bc1af8142825f045c030808502b6023c4f49874822f39cc0308129022e32d404282991965045e0978005022e04a465987831ce601840428565271e0adcb6e95f71009045e739812919661e0c0308117010904be7398061010a04a41ad8371028504a6739812906be23bc1bc8cb4825339cc09480c90fe239cc0308289010904a673980a3025232d486a8990825304a4051878928da39cc0308085070a045a094c3651ce5047e24f920b09fe304204ec2b50eed01a604e85c2807b0064030803d28f2177c67c898c807b018401e85db032a42ec02189f880cb01a4580403d8f660066064802d003200f408f801900ca00b40648061010a06940948d051dd604bc6f393211ff904be0168d0500c20214102830b025a04bc24d8e9730261eac3d39643135d0696030808505820afc9038ffc825300640168061010a08140d28f1305a60b4478c8e9b0f5604a20d2c061010a081400c8065005a085cbfa802d00c2021409487a90f5e04bc7fe8cdd2a8104be01681290f520184042830b025a447c68190fe825301840978084823f032486a8139080d00f603080852a5a3e1c0c98cf08033006417c803d00c2021410281291d3d006600c870b0b620be401e802d00c2021410280c903ee46bc10181aa80330be401e802d00c2021410280c9058a596400c81f70f5613d201ec0c900c23e1c0168085040a481c0d2803d03ee42cc08f412b80c204aa0d2c061055e01840648f871c6201940168085036606d40d98061240e07a4686839b005a02140d2898480cb00b40d48061019209fc1cd89271f0e0214032820486170184054427f83520324030827f010a081490380611f0e021415f8927051234ea13fc0c9027209fa032c065023d06a6016806103520e6c4f481a9005a03241cd806500c2021417c820506161eac74f430b835200b403080850a3e0be603080c921765dbcb8389f88353018406481a921765c1caaa89f8835300b40d48061010a4a3c6f341a9805a06a2032d4c3136a0afa007c00f00c90bde00784288393003c0e442f5801e0c72132c00f04c9029e00780a680b3003c02c42f1801e10f2175c00f25550b9e007831685c3003ca1b42df801e25fa16ec00f0c410aee0078964804f003c01342b5801e47ea158c00f0f010ab600783528557003c28b42a7801e3fea151c00f24ad0a860078d82853f003cb574295801e548a146c00f2ead0a2e00795d28503003c69f4271801e2d6212ec00f0e590966007938284a7003c35d4251801e4aba126c00f237d092600792328463003c8f84229801e1c32112c00f20c5087600785ba842711dcba58213049104a63d58128842b169cb7641a980c206a2105c0611d7a0212082c105008a5d820ffce9f23ae3b8a0fec2c9056907ee164801483f3008c53d41f783ee0b5c724411f823e0b5c1b941f784b23a8a0f6c13706ad07460828333006e07dc0dccacd1cd62bd20d0c1a11de506ae1d08061023a02120d4cffd0109067e00790350d2a16d43239436833b2ed47ba418f9eea067c81b40b380c22cea005c0b300c2032459d815f00c20214001800a82ef05dc0c782cd069e3ad20c7cde51c2505de68c820f042a0b3470f415382ee0b340a9414f829e0b6c166901682ef3f6c71a820d1f71002e0af800b1e71057e016813682a7346475d414f9dba0b3c76640b3816604f60308085040a0d6a059c13d0166002c064806106b63aa416290b30e2104f600581288167002c0308085027a053c0598d42829f032403091ef1a6104f60a98061216a057c09e818f02ee053c0ff808b06b61eb42ab41778a26144418a8176831f08c4bfb4177801601840428d2319a904f603090b5011e56c4a9f95f309b204f47be415f829e0184005808507360d6c3d687a702be05dc6838061010a38041668eb082ef0184042839b216a08c466f92b682bf057c1188177031e087431e418f85963f6a0bbc2171a41057e69b8d3a82a70184bda414f80c2002c1ad856f2f6a1ec2005c061116e018434c8085040a1eaca4980c9029e0b14b2c800b2c323b8a0a7c0610d32021410287ab03f6378c1128e9e827b053c09e849f095232220a7c4ab096e12fc640413d993a) (ReplayFast.packedGroup 6 0xbec1858061033a0c2c039848900c107262ed80730616018424480610bb601cc17d830b033b0e840ce40e1839203840798f6300410bee030830b248904e618f8138813b16a42cf809c85df04b487f41c985f634f4010405d8ada5d1498981c900b90bae7938060813b14bc04e417780c262140bb8061011e4032158c57b0ace02b213bc18f06ba609a0bbc061011e05dc13b834f0c9a6214aab427780c205dcc428069011e0a348da8276851b555c0304277811e61520bbc061011e05da081c103036901a60348277011e3964030988506363ada13bc08f1cb20184c42812304ee497c37d42779cb20184c42808f0406140c1b4406980d21bdc93e40698552018403482f91cb20184c42808f07a249f2034c2a91cb2018404792c10a8201a20cec19d1c3901a603c98851ea209dc0348e40815b0a9419f80ad302d064e1e084cb018d042ea928060804300840858061003a5492010c10b00c20c6c146810b004201841548193003a063a010c02102150a360858061003a52aa004c35b00125e820bfc5d708c20baa085c02305de2ea41f6802305de2ea4291801d0162042c0bf8bb127fe205c855887f112e57acb678deb174a2ebc1ac8ba682ff4f6c01182ef17520a341588baf0aba234c97b8ba3095205fc5d342ef80460bbcb568ba685df4b0405c80231cb20ffc5d2428d80460bbc52a83fd174e0a345d48e59174a0f2e38e8fc310de0f2a177c02307fa2e9c05c828d175239645d282ef254a0ffe5d1849900d6628c44142ef80460a345d483fd174e39645d28bad175e0bfc1778bb087fb008c1468ba910ce0052146c023175a0a341f6c02914a90a3601183ed17620e0c14643ed804614849988ba5003a5c74b7a8bae851b4fdc44b95270a762ad2132c6b30a5a582c38f875b04ca0a346a843e9878a47946c292e50e4e10b410e43e58ab661221dfc567114d09663ca83be8263168412c409d826202721f0c2c9159d054610b815080db129403640e9895603a210fcf49016d07060e090e08127024c10f4191832201821eec20100c10f5e6a181f6826304c40584389811e0e22178c0c905e106d675b81b487a31bd40c742039c06080a1b7c06b184d0d460118c268583008c37e429982460d9405b41d7804630b202bc42b0ad2015a0e6d05706c906de0db88ce82ef62140c740df81be37140bb836f1add037e0e680de837306e478b41ab95d612c4576417783ae47746e24153835605dc1a8800901920d9c00e82c10f560a64bde815282ef0f4432d80c906ce007416085df053205da1e9c02918950f461a880091e7e03241b382c1003a0f4c10d83d087a70b4c00e43d19c6e0b346f443319c3a083c72941d7a3ba075a191c33106460cce0148bea83730b2419981b8879f023c0b3405780ae230403a405780a2015a1e6d0ab112e205c43f961b09e64c2a1e4d49900390efe2bf8613215d055e06483de820b041407b815686df035c0688d60839b03541df40df9ba6037c0e642458f560d5a11fd45f07bd041608281ec83a308c42ab4105848a08fc00e80c900c21eac7718e9f2cb2475c2d5875b227a00743d58e9f1dc603cc06481050a5a5a1c0e842eb8e165f0209ec67305d50076064808f06de04f400e417f82fe15445aa436fa84a0f22158c7530162487c93f8f4d05621a7c5d38ba506de2e8a1e4c029027a03240118a54878f16f42f481c30c1d0efe8ee8dd3019a38921dec02315e10e0602f83471fcd0c462e390f485c709c43b942598b5210b412c42df804600a462641a5829a0aaa0abc06106ad04e61a28464815338dc6f482d51cad0116022801702720014a0d8045002e00a409c800529f62ab2022c0a90046055c00a8023015201140abc02907010116011804518a202a408b815715020b8cb80873d01f21d1419680050236493cc3e88f122ae492419e8c3715e621ac8f282df1856575c0d242e398a21d149758c5282af008c0228c51285602a2022c023015208841718a81008a4a240998116808b008c1718a810152011447b915d20ba055a022c0a90046314c3bf82e31502011446c8e72808b008c1718a810152467c00287372216567c188804502ba1a7497e84c32eca3102171c0230152088401481170266314cb1a80f90e6e567c20b97c72596469c404916f0ffe001408d87570622103c1718c2a84130824a0843b7841243aa0cfc209033d08561048214830f08240c340858412522a007c00f010904fe104813e82ab08240aa415182a202121dac3cd01090436086808480c3018404243b3841245ea1d8c20912890eb610491e2875308242fa43a3841236520c6c209031907a610481e8873b08249a740ab841202aa1cdc20919fd04b6104812c84c309840424191841206421ccc20926e10e4e1048ece850f0824143438990a2021216fc2df01090e1e3ef8084834f069c04243858412523a1bed0950109009e013808486f73d74042437584121c4a1b9c20930ad0da610486a686cf08249744365841250b21b0c209240d0d761048d0686b7082486541938412064a1aac20909350d4e1048cee86a30824be7434f841244821a5c20906b90d2610493b4868f08246d7434584124a421a1c2092aa90d0610493ea867f0824bda43398892021219ad68501090c7e1049618863b0824b2f431b841222da18cc20929250c5e1049654862b))) (q (ReplayFast.packedGroup 6 0x6d40d9c06106c2071cc4241798a6605e2034c06903650406039818e802300441438060802300442d08061011e040403081b5811e063a09fc52b0ad6023c2bd878d087602c409f83930542248c0da424b807a3f9a124c01d221a55a2055c67901561cc41714239847227547f2423993ae274a10ec7270e720872105d2530735053e105814e843700e418f41f1a60e22f20b4c16903e1082e105820f1bc507be06490fa803300640f641998a5a0fa41e286192f0d02a601183df07a64e3c19140a3a0ae07bc0fb40438042028a01ed1c901520a0c10d820d206e3f5400e8153209e06640218efd0079066610d903701920a0c0a9904f003a08347ea81990b465efc16790188153472414183311c82032400e81531cae02a40cc85a32f7e0b3c71b40a9803a010c77e80a88453008c61c42258f5a1e9c32b82fc842b0bccbf980a28417265416d82cd1fb907f60b38ddc83eb021c03e83d682cb15ec0b241ef8116429a0e3d0f91eed06ee0b88175016d06c60f78c41097a309a0cfc647049106763ab986c8323046c1c5875f055662ec18385a12b5105de15e822482e7134c160414bafe60bcc0104147984a127c613412b988e127c61e410f8eae06ea080c209304d038607082c30041026e010963703f9021629a87712c0e093203dc4d32ecd01a6326955680cf00a45784065b01a12ecba9403da0320b5476f401b9162215c04d953c801b0184047800d0a16006c03981012206116418d83690519006e00d800d0a161d7c3ae85150a324e640308083011e15fc01e83a3310a07a40968e590ad241ec88181ad076241a4227888104520e942ef81f3049500f6030800d00360ac43af808f024603ec13f8313073e39047a290068037006c006875f0eb21454285939900c2020c047857f0ac20f8410589a1007a0a9416880ad21ee497c24a85691cc605dc03d403d80c2023c07d901f310a0e7cacd401b801a142c0a385690b2a0184047857f015a006c1cf87cb0246415c14c401b828e00349cc850b2ab2031c72c875d0106023c1d2832b30aa01ec746400d811e00342d083dd27320184041801b00d21f4c03380850bbe17542f0818b00ca6214c2a8097007a219c063807b1ba100f60348061001a16841ee801b0fa600f403380850316092a032c08f20f63e241d88dbf30aa0192042c061011e609a034c00d007a0e7c00d85a107ba04aa01ec01b011e00342d083dd016e177c2f0959e80370034008c5d72da201ca006c061011e004400d800d02e205d4058803d1cb201a4093821480d3023c0b8817500c20e8c07d403d80c201cc83780fa802301a4087922906be071c087856b0106023cb07807320f6476c93080610636484c3c693990afe004401e83651d6d00f61778084802301840088239261207d401e83730369043e030808f0afe064408783a50416052c92f87cd02460a64c42856920ad052e04787d1073a151c0338123033e6212087c19d02964e6404781730f261f3411885f7021e0fd20cfc52b24fa116c4814173828e05cc030856902960644047857f0fa60e7c03081cd05d506763eb839f062505ce0a580610322023c0b980fa832306cc1db87950fa105ce0a3907b0ad2052c030808f02e60e7c2cb845d304d05ce03087d30fae1e4c11882810bee092c1d881f28297018492f839c828f018404780fdb10a3e9a041c08f0a661d4c55e80fd0106051c030825d04960ecc0ce935324e2067c1cf80fb111a62120a3c08301fa2af429982b3028e052c85793af01fa1d4c2b393550e46094a0a3cabd0a6603f404182b302960c4c0ae8567028d052e3a987930f2a09c43bc41478a662af43a9857f229a42bc0a581472051020e2b3808281bf037c2c6889e81070644047808305e206440478083016e080c04090af0f2a081a041c5330ea61de49d785df213a14cc2c88191010603f455e808f0afe0a8c0b9861f0c620b8411881b1024600fc82b825909ae113c153855684b3556405241b1a62e11f41fb417382e64ebc2ef80fd0a6616440c881d1157a1d4c047839706860dec2d582e10ef64c5c0d8908282e74ebc07e85df0e4a023c29980830322427412c821d054617b40b9815c84b30a8c12c82a7828e05720e8c08f1dc106460c885330ea653cc9d780fd157a55643248721054d06462998191213a1d4ca79808301fa15fc3bc927103a208c42f8814b02b9074629987530ef22af485791692325064655e8547133a42ba041c0fd157a1d4c299806104ba020ca79819e8107018407e853307664e649d78753011e15fc10581230532177c0c89885025a020c3bc861f0ad20742178c21f0ca6191c05b41738afe052c10f85f10baa0b8207ecabd0a66023c058817320f64f8c07e417382e602c49f1853327322af4110808f01fa556401189b907b626fa0b9c0b127c62af43a98533011e0bc401180fd2ab205ca07ec17502e2003400d864901f90d3e01189ce85e302c42da817502e2006c2d785a700c222540cf82f1073203ea0b9c9bf121605cc4dc434b8046372217dc89707c90a4e26a86fe84e715cc3a7837f27922d6a0e4c293052e314a0cec1e70ef101ce039809700c101ce17d815f00c20c2c0398eb7033a072417d83a124221bd493e800083930184005807305f60c2c0e4839f1d6d072603081c9069601cc1858e1d1caa09cc725419d80e6) (q (ReplayFast.packedGroup 6 0xccb8e82928067002c05b808100c2057c0198181029e01948154181ac6e081a0a7c00b02be190405b8081035e0b240a78173086e05fe9e194b104c5053e00580611eda01960a7806482e71724abc97108067002c07684d51eea40e43e89025086e19043b78033059206020b7c0d90df5059600580c702c6397479482691e2900e6005803881b3035c10b835d0016609c10b40bf81ae02fcbaa908b0016035c05f80b701021ae410386552db25fb205fc00b01b2085c05b80610d723a9c05f8ead288102fe00580d9042e02dcbe885a91d4e1ae405f8a41035a48bc7f340d980160b44c1340d78016080c0c7821681a7008c8b140cd90ce00342bf8165019a002c72c93c31c82034c06b890700a236fc06c80db1fce3cac81682170b1a05140c340d78016048c7a3821681a7002c72c93c31c82034c8718dbe81a7002c06d8173205903360058165010600347468307009e002c72c80cf1fce002c10b98851c82063c06681e51b7d033e0058e5901a6033c06b8dbf1c8240b426985be82cb002c433800d018e0d2c7464161ae5a52c20afc00b206d04fe005960f063604fa0abc00b0046025cc4282050af1054e0058fa681fb002c72c80fc829f0e5409bc167011d0476005902c8213002ca9241078016609c15a818e820b002cb9e40c9801635fa054c00b12250296152808705ee064a051c00b0f65023e0058f2a8117002c13b403d8016609a01cc35d016d00c60058dbe805f002c0c7402d80163d1a00ec24b0017002c0af83cf0017002c016801d019207b401780611bba04743d5831d1e7a0b6c752402f83da00b46fd802f1b0e06a401880cd1cc100c63cc802f1b0e00b46fd8031046e036478d4031820a3ce40178d8700163c440168dfb02a63bcc0188f3b007210dc2e688bd104261440d795872e0900e60178d87005a37ec0478fa501b63cd2018c26f1dfe444479b81cf0d9a19b2016c0c9006201841b090f900720324018806106c243e4c4283a1005a063400e80c901163b8c698846302fd00e6030800b003a03246ee946f2ad100c600580c9011e059c0188039048651bc6ee4039aad20072018c08f02ce00bc00e80c9235e43ec1cc9051047a090c21b96c51de6041c1e184e51e6100be00e80c9007a00e4054802f079e43ec084402f805e00f409b402f829e0414054801d005e3e0416b8ede805f00f4017835701523ac401c814f047a3d840058f53003a3b8c6988105006a1e643d687a7240a028c052843708a63dec01885c7062222f485e825b075e39941f79396805f02a400e8ee30072053c11e800b05ae3b2c75f81c50c8a07b43d385c9003a02a46988ee3029e041401c823d006a1e643d692050146029421b84530ce200bc0f8414f807a06a209bc58102c902a601c8243019251bc211836702ae5084005801d05b6053c09b80a9041e3f4209bc0c9007251bc211824306ce00f400e8ecb026e0b4a0a7c01d0072090c064946f08460d9c0ab82db059e00f476f9019026f1e740799871255902a600e803904860324a37842306ce055c16d82cf068216842cf803d001602c410786d91d7e3ef43ce80f330e25eb414a8044807300f4054800b0192387409b84230072508471782571c1e076cb0a8773037104de054801d0192382c16b82cb1bd24c6c71b403d8152002c064801d00c204dc01e8e0b05b20b5c1658e571bd23acc07990b2807b04dc0308423007200f209bc06100160074064813706ce108ca3783410b460d941b091af058a053a0abc00b1fae413c1079002826f04dc005806101160e846ee4137826e007477181ef1d3d04de3d581368117002c716808b1c65054e005848902ad02a60a98061015200740b083cf021105860a98061011e059c0b080a9049105860a98061015200741e781a082a702a4005809104260584122815304220f3c7794161812202a40058213003a032409b87ab1dc64c6c74f4157820a07da0a9c00b1ea6007416c8fd68153055c2118039019202a40cb81530b3e33b434b41538122108c01c803d02a5055e00580390152108c7d880cf2c6239d2054c091084600e401e800b01523c440a9c061079d02a6211809103b600e401e81531f2e09b4740826b1fe202a478d403d81920c7c01e415384ae08340ed800b04b6097c7378eff0153018404791c68117002c7168d351fd500f6005803d1ffe05bc71740478052045a005c00b03da018400e80c9011e011c0a9878d28be022c0ab90af0151055e00581ed008e03240a9945f01161604115801d0d8e46bc1128eaa82a7055c023c00b03da0184064808f02c2054c8d797e70ade011c1c88cf705d9011e0f6856f008d054e047800b00c205841e4408b801608ac06497d50369011e2bf82ec803306cc82590490da23fe2005c31b008e0a940d4981706ba0cfc045800b05520062005c3a100160d549de846b248e0f142ba404783520c6c06481ed005a15bc023830b02a61ec412a91af2e2a379a0a9c04703da0c2c01681531bcd011e0f6802d06ba03240f6856f1bce0a941a2804708da020418a41b5803a03240ff41b3a09a3ffc36686d9200100de173803703e5040618d955680d315a42cb40118ace14ac034801126ee06d4039845909d246bc0d98061050e023c1ad955680d30184143808f1cb206cc080401180c20a1c008808f036601a40dac061050e) (ReplayFast.packedGroup 6 0xee4295816f2ec22bd439e8acc826f000401183db0f9202e457988831cb21fe48b19070825b037c08396ad024f0004011810100f21bf474282b3052e36b2083c00100f2008c37e84cb1d0a0acc31b410180022bac25e81ab1cb22bca06fc1a30002008c9528e8515de12ac06986a10f7a037c57684cd01c3000415982970d8a3fd206fc4370002034c0118aef0d42458c36587bd05660a5c36280b91c564f0c73f40d782662bd2069c00100462be404180d701a618ec57a8159058201e408340d38002008c0698aed15f2020c0e9886715de0f2c5158191009d035e000802301a62bb457c80d715ee15ac0e892a52d4e196c7428d8915dd035e000802301a62bb496096d71d09034e83d800100462be4000802301062bd472c81590c7603ca044c8d1011102fe00082de8167000405f40a5816214bc3a982dd0ee9021e000813680c3268c35a86b1049900fe0008beb0676304a01dc001005209f200bc001072100460b88175016d003601d80108003034c0008061007a01841ae80d30019004601980d701010036030802f0003018400682af00020da4030400d80020034030803f31090036008800d073e435a006c00d0002005c030801986360602006c00d0001005e0308123054a160c2bd80ad016616340ad80a5002e0ea400c81dd036a021c1e040a582461c0c052830d01bd01ce2ab87a5070900fe7b3836880230184000801101c2062c0c482a903b20ac401f80010202056c030818d018e306c039802c807f0004080815b002215ec0308349025a62142b481cd024e00042b4800d008a15ec0308385007e11cc6db92fb1a2e3e2c74a400b80160a6a0dac00b0471040e00581028157002c05541b3801656820d6c00b037506a600582148343002c7a0419b80160cd20cbc00b0769030600580c08327002ca5f400f8016003a0aac00b02a905460058150821b002c086418f8016078a0c6c00b07e9061e00582608303002c75b417f80161e3a097c00b025d05ce005960e8247002c091416f80163c2a0b4c00b05410596005820282c3002c7e0414f8016509a0a5c00b1c7104c60059024822b002c3db410b80163b52084c00b1a8d041e0058dba820b002c6f8410180160e9a07dc00b1c8103ce005903281e3002c80540ed80163a32070c00b0749035e10c815e8167002c1d5403f820a0182000c00b01a60184000891306ba092a000c0d301ae02cc0058061005a00fc1a480011d1a3f1c0f281e904165372059c00b01ae02cc030828305f2062c1c040d78016034c13b806081a7018418d800b02150346005918a817f00a4614401f8016007c3429826816f042400f40a18016555a04fd2850ab1026e005901e803f002c0ca809b01f6007c7bb409b801601844d6408b8016618a032c00b2071017e0058fc6803f002c0ca80fb003e002c050819515721eca00fc01f032a07442c180f3002a002c0ca80611cb202dc159873d06f9007e0058261003d00de01180291751007e00580f30026065407d809f00c2019400f80c502ce045200fc00b00c2065407d809f01e603c403280b7003e16040988359001603cc00f82b30f66059ca61838f00be077c0f580370ec20a7c1ef405f8016017a032c00b00c2058c1c88f1c80b7008c4e5403b80163fa201cc00b020100ce0058fe6800f002c01c800700660334365815f1eea3a346df80010076016c81c81cb001619040128edb086e09d47e3822701a6390202dc00b107100ee00580391b7e001c1174039807200cc01d800b1f42331c6728055264a0c24920814a8077002c01c8007006602fc01d8e6900b63e3201dc00b0075016e00582691f3e00ee895821e8073002c01c8007065d00e6005819b000e3a3403286ef205a034472085e729f9001e00380390016066cc2c4039801600cc06b80330075001e01980390116001c01dc00b1f4233cc02d98bb2cb63b4c07d4007801600e400380cd0f7a1b2c0af803b01c21bdc7ba90391b7e40cc32089f71db620744138437111e224404d90c5078d038601c80070d96057c0058f75207240b4320826f1bda3f1c1138e4081371904070407780161724c2895811ac500ee0058f750016014401c80330d96057c04d931d207203ec7208641120e55ec2648ed9007601da04dc00b00a2066c01c80330f7a1b2c0af809b205619042f580ed01f638ec483985108e2207444786ae813700e404d800681db01f4bfe81612b91026e00586cb02be40e43208ded1c82089cc3140398016001c019815f0d721bb437795871eea041c819902d1f4206fc6df97fd00a2241c07d400780160bc40058203000e031cb2d83eb27f2110a003c00b03ea02dc103863f1d4e29040af8033040600e40408e890d9603b4a6b8007029e0a1404d414f859205cc21b93c281db1acc4f940e18bd61aba06cc00b1f41035eac38fa0817f002c178408180163dd2032c00b273900ce00580d905e2002c06680d701b200e403080b7010202fc019806502ca0eec10385a92bd90196bfe81688067033406b80d9007202fc0d7815f0c5e00cc00580ed09aa3f9c7ba9039204a10dc69640338016036405b80cd01ae00e40dd8081017e01840b282070c7e16c41458a410c5e00cc3658065086e038400581af02be0b240a781731ee10196005817e8067002c06c91ad019a035c01c81bb017e1b2c0b7862f0516)))) (q (q (ReplayFast.packedGroup 6 0x2fa2073c001187d02b60008c4c8143000461d408b80022be2020c00114fd00f60008a8080730004533402d8002313a00ec01d005a010403f802a805b00e400e854f0a9200b201cc4610cea1ba41008039055e076404540398402028200ec01d007a00e400e85d908b2039c01e8e59078a003c00c81e7068e00040b38f371b0e0fe479a401d81d20d1400e803d08ae105c016c0ad005903fe39e80a2803b00f407485e1003a0d1c07ac0fb0062036c08e40e9807a00ba073c001007a0abc0738459004a0592073c0e7055e00f403380e9082e117c01740e9804205ec04040e7855e00f4050803d0636234201ec4611cb200f4116800103f900f6230804102aa118402090990079035e081816081a318ac29a8731036611e4560813c819f000411d40c3800200a4627409580020094111405b8046016a046c75f02364b6a044d07b00af003c25e805680e3157c0614063a582003a024c0ff0091016e000805b00c6035c1e98a83011201c424b84bf096a12ec24680d1001e529c62c88d90332315a038c00100c60f4c54180d700e20004044806307a6058c04680d109823cd2046c00100c60f4c54180d7016a3e0a044c00100c60f4c54180b502c6035c07a80c70952048472f86a5091a022426780d11f0a0f3413381408113000403183d31506035c038cadb001d018e0008071091a3c94046809501ea02e43528e6701a2033c62c86c507e61fbc46280e901ce482436f8063012217fc32d808907b6003a044c5690a62133420f8e8f11660222067c00100e2123404a80f51cce03440678a8320f6012a067c00100e2123404a80f51cce034483d80cba5c2003a04ac00106260574046809520f6015e261800f00ae5e0204ac00100e2123404a8c591e4a034404c85c1001e141494b87ee812b0234189804b20f6034404c90830002012c83d83e3098e14c4a89814d0292390c96d875f06e22fba046c00100e2123425b84bd01a201d683d800e80e300041898e5901a202640388a83019e24c4c3b848480e3000472c80d10132158c093807101ea1094046804b254a01d4242408d80e2025407a4071820e00040808bef10ce31640938e5901a202642c18531254a12140fd92010652032c5d688f100ce085c438862f28ba060c038810d011a3542093c00102022fbc1898e5901a2026424b849f02fa03d44338c5906fe0f8c2988e5921060534a89814a820f39640688099001e49f426580f501720db447e410181c60254b5680f481c7012c9188547225902560008e5901a2127c05c84710132316468e86112f920a3c3f7886f00ce0254071988f001e018c1dc901a81eb00040118c4281af000421f40d1800208a2067c0011cb230e426583cb1885032e00084850cd614fa04fc001009629c203acdcb10aa033202ac00102b9013e0008a70809700040438083006e008c0098c570196314c007804b187612bc035856704661fcc0e48978809700040438083006e008c0098c570096046c2ee404b802600040438083006e008c62b800f0196314c302806b097a0cb45f8838b0ebe45b46e2807903923fca009c00f00d6021c025927d22da10dc24b856500aa216400085670a56020c0278031006606bc0ef81e5077e450c040875900ea15541e185610026027c272813080ab021c2b3852b0062450c9cb807501da0154068404b810e032c01b800102ae159406782b3001e149c03580311f9a07ac0ef81e51eb64d7416480f301b2020407c804b06c606da067c5670a56003c03580311f9a16fc7c7812e8197021c049c52b0ace49f418980cd0dea5bec0198289019e065c0d280ec806f000406580d70f1a003c89680930ade10ec07a80370326008c0008333008e0f4c15c8605202903d63c6814f2d55035e000841d03a2175c2b580cb0f1a10ec93e817f016204fc08340cb8f1a10ec0588168816701ac25e8605052e1b8446688c7100621a444389ef0ace149204ac00100d6538499d8c391cb21232007c023001d009e000838e801f0004059852b001e009c6128e592ab230ac2c3805d8d8a0192013c00100ba02cc93e8027185e003c618809501ae132c07a8c2a812b000417f8095185a259c5f2405d8166017439e802680bb050c93e852b2ec2028c22c8976804f00040808a7907be003e00080b31372049c02e8c2f0ad610740b985d7027e49f40078027032a1af426b405d800202cc0938c2b0106075c0808a79066e2e8cb6b8c2510d614ac423857b13720cb45f2811b0ebe45b4065928522625eec118825300b9049e00080b31cb2309443380d7084a051c066865b1281041e013819504a6135a080c001140e02ce00080b32e32213206fc0011245035e000835081a700040b34067804600040698067145650941de40d38002037c01180d315de132c0e985670d3a4cd40ae80d7020200040e9802301be034c57784cb0ace4cd434e815d01ae01e437e8dc481af035c08d826481af000448240d38002008c06980d7026e2baa06bc0010046037c72c8aed01a6035c57b84d30ace4cd417f8af481bf000406f853101ae034c742802315ee41ec5769163096e3d0c46d8aee81bf000401180df15de041c09340df8002008c575813701a5035e000802301a6074c06f8aeb025a2bbc0ac8e851222035a0acc001004604b457780df15d6149c37e81d31cb22bb48b1856322ea) (q (ReplayFast.packedGroup 6 0x5fc01a800f002602cc351813e806b008c83d817e804b0034019805b004600ac0bf80e920823734012800e806700ac011817f010604fc1bc8023001a00ac0bf8083027e1a8c3bf82970f8623d443f87f51192355c09380331ed203a2019c569052e4d0c20584cd001d00ae0a6800b005649a40b3402b829a002c2c5800c804b41ec093401d804625ec1c1813f0276007200fc4a70d4a02ec038401d86be48a43af814c803302540224011803a00442b7801f0049004600c911f000e00d400e856f310a004434280b70d16117422a830d0436091c040802b00fe0dcc05580730f1a016c022829d2fad009600e8faa803f04543c882090151006600c801d804a00cc06f801d0ade007c19f8038803f007cc4280d680730c6c08a401d8072007472c80de803b00e4026800f094a12f425d856f02521a1400e9079011500e6026800f0072013400784a5096212f40c996ad009101360a9849701be0094342801d0c5e3614234841b085e0eb2024c023025900e625d84b102dd00ce0f28006801b008c01c817b001a02b405f928902c10036011805f02ca0034050803300ca505c03284c700be013429985830072062c86f8049226a41fc2a2855308620ab4360986d0c3a43f402982bb0029012601c805f21be008c03284c707c600340508165009a14cc2bd817b031601a48c185670d3a0124028955d276e0ab40b080bd00b101a6057805f00ca131c1f18165009a00e40bd80230c62019c0b6813d0d3a008c00680a100be0594026803902f601a49db816080d31d5c299857b0292146a006c06500be0134299857b0072062c2b484cd00d201dc0b0806f2e5a420486f814502920ab4006406f80ca13342b4805f02ca0134299803902f6058c35084ab052e02e436280e12fca3a3c318806f118a0314a6b885d0dbd01de09d8065099a0154034406580ca00e40bd805f252e0592032c05f02ca0a5c01c817b0d46003c25e806502c61fbc46286df0cb601dc03580ea80ef008c048809928920282032c00f00be059401c817b094602e4bf287ef0469017e026803902f65ab40b180231cb2028424f80990172587c43d888310e21fe4c4783b900be41c4007405f8d9201ea026c023009a02b401c805f008a396405096ad02c6127c04c815902f601941dc80772d45019601c817b00460134056805f008a5ab40b18e590142127c6a780f924920194402407790de019643c961e80bf00e40bd80230d96063402680ad00b6017c0b18089014212dc04c8065001e01d629888da80cb1a8c79188cd00c31fdc282405f8046184482080750141013601c817b00b600a42af927b02c100e60118039017e0584a1280ac807300e40b0809f009a017c0b280550b31017e0118e6709561a940508b4f0ad213343f788c5249a102a026c09f0072058404281650046189c83d80a08073008c025907b0142159c96096a702ca00ce733816280631f24007400d8a364b6c3b140098e5e028c07b8685310a028ca0580a301ee00340c080c1001261840688079004a019c06981891af900be147861080370294030804a8017008c01c40078066006c003802f0016037c03e9884805f00cc01281e1034a037a00dc08f003600bc00380310065006e00380330036023c018c6f50de6002a00dc08f000e029c00580330dde057c026803100be01dc09880f301f6019400d850e814f00cc0f38024809b00cc0ec8024800f029c0198025009a023c01781af03b2001a053c033310a007406f409580460572026c04d011f037c019404d809a00cc37a80f4809b00cc230804d011e1bd43798cda811f08141ba8319062e029a026c43907ce0f8c20294d70099022e01180e680670a2401940818a96105c09c407d899e0684007405f81e600c40e180d8809b00c408e80d501d9001e0d2800701e600c406c811d01aa036c026808f01da03ec83a807d013607044158891024a27ec085815f07320902003c1ab034a1bd437780f3006203640af80650bd2001c10b81f300ee143c13788af00be20a40b581250602042c07882e5057d01de1f781a1003a4322003c15f0b7a17a401881090d96009403b83fb07e2025404080071a2619b47638327060a051c139808a812b088c137805e80ef0094287826f1162017c40f8227012a01dc04041ab9cb2019c10b8153b10a054a0d2c0d90dda019413d80ed011e41d413c809a81930494064400b8836002a0cfc05b00aa0cdc021913723ca0cb4174938f000904060118100810b5ab404f92a502c5018631589a30ea614d478780610e6a02142d482e08333074420e85d72452067c9814197804600f20cac023020d064e2588121804604820abc0230205002e005800e800300040ab4191800206c2095c0010255063600081c8831700041a7418980020b020bfc001066505f6000836e82f700041924175800207e20b9c001044105c60008cd882df000413e416980020bd20b3c001037904d6000813482cb000420141638002104a0b0c00107190576000858682b70004220415980022a4a0aac0011b91053e00092b4829b0004670414b800257420a3c00115e1050e000890a828300044e140258002009209fc00117e504f60008bf0826f00044cc412f800230f2096c0011865049e0008be68243000461b410d80022e9a083c0011881040e0008c468203000453e40e98002) (ReplayFast.packedGroup 5 0x19a002c0231cb211c4001812f00024b0400787c9110621fc3fc88f509c6016c5c4806d00cd000e72c8001013e48c43af80e3254a134c2a380c702ea0034c3b80cd01225acc0c740018026001c0008005004a0112000c00b000e024c00396ad0016000c0008029004604fc0ab80b90652019c00a80231cb204bcb568157084a02642b1812b0036196c223886f10f24cfc031401b8306085c72c83888003001c0058013002203f402280010096020c004c19f25a1001e001800b0026008c02380cf0186001c025801b0ea60b1a003c0290055000e011800b004e05fc1bf802901a600242b2877f16b623c48bf801f012e001c3cf810506a6000a00fc32900ce004c3de804503f6008400f862d070e1cdc04e4009804e002c01480130f7a011400680090057056c02d40278056004c3de804500463964b5680e9025a0dfc017800d254a009c0be80991b8616fc725402f804600ac00987bd008a5ab4074837f1cb204b4005802903f61dfc5ad8329004223c4033917f2912007c0bc83868057004c3de8045001600a4011802b02ce39640938031001a1dfc212802f05fe127c033805b06d64d92018ce59024e004419c877d06f2047a016d2a5006100ae1bf86ad0e9e1f1447a887f00261ef4022802b06fe1ab43a787c511ea21fc018800b00261ef4022802903f600841bf874f005a482c01d402da31a007a015d2c10061002e027802b002600cc00680130046002c08b814102ce01048fc9189005a00840b48329028d002e00685230026008ca12800b007a050c96b8321065204d4010816900cd00ce0048197284a04a2015c05b00261f3c02a802300565ab406381551cc100ae01580b50066075401f4033805602d402d81112fbe056a015c05b065a002a009c0870056004c0138371069900ae0438013004b020c00fc32d00b5007600881868027008c00f813f0026059c0bf801d0016049c7d782fa8027009483d8025004600ac009401f804a004c0088023003e061c015c1270346399c074401f8046059c0bf800b003a049c05a938c803b008c0b3817f0016007c07480250026420405784bf00390096009800f004a002c05a84bd005600740b3402b8056009400580130022008c09b81870332049c1af9222805700940058023027e0e0c0078013276e436c1ea8119024e016c0748167098656ba012c013004600dc0bf813f0d460a5c012800f0d96008c015805b00ae3c8c09388cd01320182015c023026e04ca012c297027e003c06e80e8802700ac00680230066016c0128035024e12dc01c800f0026181409f814b09dd00e6011817f024e026403a4035801a00cc02d80230056))) (q (q (ReplayFast.packedGroup 4 0xee407c800f0322044a005cef525be1cf402d815723ca0de486d800e80130004043800518365ab42958013008a046caeb85670016016cb538009001d002e2b3800b061d004e046804a8017046c0ce40098c66001e30280f2800b08fc0004003810e0014001849f013200344db84a0800b002402d800308e20004011800500ce001c0e892df0016196c352849d0522181c36e88c510f205543254007800a019c004805b000611c4003804500320a4430380b91b69001e002806700064a9405c8099051e001a002c011000610dc00080050016011495280f70672085c0a881a7035a09440c181850c36359498a86fb024646bc363400b8ad600440cd81d125be196c9d081968013020c00180010172026400280451712019c14792c1000f127c0c4800f01ca49b424c40059cce000e0018007008a0004002907b001e4104181805b0bfe043a003c0050006020c003800b0012012a005c0b908e2031c07640078106016c002801d001a1084820800e800b000c0008121000e00342b5800525be05d40a780ca800f000c09086a5000200143af84ab0172001c08d909f07b24d5cbe340078006048425586a502ea2d3cbe3400580060484352847100b9000e72c84710002008c001812f000a0034952802d001e220c0358807094a1fe4454805b1712) (ReplayFast.packedGroup 3 0x25da004c08300b600142b380f30c0a003c02a95bc800f107439e808300b600043af926100220744127841d0162001c35e821c800f000c0118337021900160018009000a002c0ca8007001a004407b80fe800f000c0048001010e002c0ca80e302ae0de40118007025a046c2c0922d100a20ec8d39839263e0adc02d85330eae2e24a3b400b8006008c0048007025a0004005810325be5b5c006400b8006008c0048007025a001404383790d46300c478915722fe5254077800c800f000c0048023010e396408380050002046c2c0852b10d6002c006856500261cdc02d8421001e59cc00340139cb2008cacf910b23ca)) (q (ReplayFast.packedGroup 2 0x6003808300b6001400080232d5a05cc01e837700aa360419e83371026019c0219157246a0024006893f259660e40c180f9056e06a2004c01103a2248435e8176800f001c0068009000a000c3d181008013001402a8009000e0034000875f0ace002cade8715077e03244c5400b8ace14ac4fa95bd2da6) (ReplayFast.packedGroup 0 0x870002001400b802302e2026a000c003000e00040ca92c1013d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40575 : (runProg 6 (evenMask 217) (s40575,get4 s40575 0) p40575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h16 h23 h28 h29 h30 h64 h72 h76 h78 h87 h93 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s40575 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3436,(R (R Z7686 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4668,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1862,Z5682,Z1862,Z1862⟩,⟨Z2633,Z6935,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z226 65),Z3686,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1173 23),Z5273,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2029,Z5818,Z2029,Z2029⟩,⟨Z2772,(R (R Z7117 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u106 Z495 106),Z4194,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u28 Z1362 28),Z5387,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u43 Z2223 43),Z6160,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2891 u128 128),(R Z7320 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z908,Z4450,Z908,Z908⟩,⟨Z1591,Z5500,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6773 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3113 45),(R (R Z7485 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R Z7776 u30 30),(R u65 Z32 65)⟩,⟨(R Z1119 u30 30),Z4728,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1889,Z5706,Z1889,Z1889⟩,⟨Z2665,(R Z6973 u30 30),Z2665,Z2665⟩⟩,⟨⟨Z292,Z3763,Z292,Z292⟩,⟨(R u8 Z1221 8),Z5303,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2054,Z5845,Z2054,Z2054⟩,⟨Z2795,(R Z7184 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4252,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5411,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u43 Z2248 43),(R (R Z6348 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2973,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z970,Z4482,Z970,Z970⟩,⟨Z1665,Z5597,Z1665,Z1665⟩,⟨(R u113 Z2507 113),(R Z6809 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3183 u30 30),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,Z7813,(R u65 Z68 65)⟩,⟨Z1137,Z5212,Z1137,Z1137⟩,⟨Z1962,Z5770,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3818,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R Z1302 u93 93),Z5322,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2076,Z5871,Z2076,Z2076⟩,⟨(R Z2835 u87 87),Z7227,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4324,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1477 29),Z5445,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6492 u64 64) u128 128),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2994,Z7400,Z2994,Z2994⟩⟩,⟨⟨(R u28 Z998 28),Z4564,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R Z1755 u42 42),Z5628,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u49 Z2525 49),Z6857,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3234 u64 64),(R Z7599 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1154 23),Z5244,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1988,Z5794,Z1988,Z1988⟩,⟨Z2745,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3873,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1339,Z5358,Z1339,Z1339⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6048,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2865 u64 64),(R (R Z7291 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4359,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u29 (R u23 Z1574 23) 29),Z5476,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u45 Z2337 45),Z6719,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3045 107),(R (R Z7433 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1022,Z4612,Z1022,Z1022⟩,⟨(R u43 Z1804 43),Z5651,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2558 113),Z6906,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3322,(R Z7654 u30 30),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R Z7703 u30 30),(R u65 Z20 65)⟩,⟨Z1095,Z4698,Z1095,Z1095⟩,⟨Z1869,Z5686,Z1869,Z1869⟩,⟨Z2647,Z6944,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z233 65),Z3721,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 (R u8 Z1204 8) 23),Z5278,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨Z2038,Z5828,Z2038,Z2038⟩,⟨Z2776,(R Z7141 u30 30),Z2776,Z2776⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4208,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1397,Z5393,Z1397,Z1397⟩,⟨(R u107 Z2228 107),(R Z6248 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2924 113),(R Z7325 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z923,Z4455,Z923,Z923⟩,⟨Z1608,Z5504,Z1608,Z1608⟩,⟨(R (R Z2458 u16 16) u64 64),Z6779,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7492 u30 30),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R Z7783 u30 30),(R u1 Z39 1)⟩,⟨Z1125,Z5196,Z1125,Z1125⟩,⟨Z1913,Z5756,Z1913,Z1913⟩,⟨Z2669,Z6978,Z2669,Z2669⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3769,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1245,Z5307,Z1245,Z1245⟩,⟨(R u8 Z2058 8),Z5849,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u23 Z2802 23),Z7190,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u109 Z657 109),Z4266,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5415,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6372,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2979,(R (R Z7367 u16 16) u30 30),Z2979,Z2979⟩⟩,⟨⟨(R Z985 u87 87),Z4496,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5612,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2511 113),(R Z6820 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3193,(R Z7569 u30 30),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z87,Z3615,(R (R Z7845 u64 64) u128 128),Z87⟩,⟨Z1141,Z5217,Z1141,Z1141⟩,⟨Z1968,Z5779,Z1968,Z1968⟩,⟨(R u113 Z2712 113),Z7014,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3829,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1307,Z5326,Z1307,Z1307⟩,⟨Z2081,Z5960,Z2081,Z2081⟩,⟨(R Z2839 u87 87),Z7236,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z755,Z4336,Z755,Z755⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5451,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u109 Z2317 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3009 43),Z7412,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1002,Z4576,Z1002,Z1002⟩,⟨Z1770,Z5634,Z1770,Z1770⟩,⟨(R u49 Z2529 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3248,Z7608,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3658,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u23 Z1158 23),Z5249,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1992,Z5799,Z1992,Z1992⟩,⟨Z2751,(R Z7086 u30 30),Z2751,Z2751⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3878,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1343,Z5362,Z1343,Z1343⟩,⟨(R u106 (R Z2203 u105 105) 106),Z6073,(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,⟨Z2870,(R Z7295 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4368,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1579,Z5480,Z1579,Z1579⟩,⟨(R u109 Z2357 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u28 Z3061 28),Z7442,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨Z1031,Z4624,Z1031,Z1031⟩,⟨(R u107 Z1827 107),Z5665,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3328,Z7661,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R (R Z7711 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1101,Z4704,Z1101,Z1101⟩,⟨Z1879,Z5698,Z1879,Z1879⟩,⟨Z2652,Z6959,Z2652,Z2652⟩⟩,⟨⟨Z247,Z3739,Z247,Z247⟩,⟨(R u23 Z1208 23),Z5283,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2046,Z5832,Z2046,Z2046⟩,⟨Z2780,Z7167,Z2780,Z2780⟩⟩,⟨⟨(R u43 Z531 43),Z4224,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1407 u92 92),Z5398,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2236 107),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2937 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z930,Z4462,Z930,Z930⟩,⟨(R (R Z1622 u87 87) u93 93),Z5508,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R Z2482 u128 128),(R (R Z6792 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 Z3139 109),Z7507,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3533,(R Z7788 u30 30),(R u1 Z44 1)⟩,⟨Z1129,Z5201,Z1129,Z1129⟩,⟨(R u109 Z1930 109),Z5760,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2674,(R Z6983 u30 30),Z2674,Z2674⟩⟩,⟨⟨(R u8 Z304 8),Z3794,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5311,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u8 Z2062 8),Z5863,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2815,(R (R Z7201 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4284,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u28 Z1426 28),Z5433,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u107 Z2273 107),Z6420,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2985,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z990,Z4500,Z990,Z990⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5616,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3205 u128 128),(R (R Z7577 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1145,Z5221,Z1145,Z1145⟩,⟨Z1975,Z5783,Z1975,Z1975⟩,⟨(R u113 Z2719 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3847,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1315,Z5344,Z1315,Z1315⟩,⟨Z2089,(R Z5996 u30 30),Z2089,Z2089⟩,⟨Z2844,(R (R Z7247 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z772,Z4340,Z772,Z772⟩,⟨Z1560,Z5465,Z1560,Z1560⟩,⟨(R u109 Z2325 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3028 107),Z7421,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u28 Z1006 28),Z4584,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u106 Z1775 106),Z5643,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2550 113),(R Z6892 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3258 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z183,Z3672,Z183,Z183⟩,⟨(R u23 Z1162 23),Z5254,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1996,Z5809,Z1996,Z1996⟩,⟨Z2759,Z7095,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z437 65),Z3882,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1353,Z5377,Z1353,Z1353⟩,⟨(R u43 Z2210 43),(R (R Z6100 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2878,(R Z7305 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4432,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5485,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 Z2363 109),(R Z6739 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3099 u128 128),(R Z7458 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1038,Z4639,Z1038,Z1038⟩,⟨Z1847,Z5670,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3393,(R (R Z7666 u64 64) u128 128),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,(R (R Z7729 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1108,Z4716,Z1108,Z1108⟩,⟨Z1885,Z5702,Z1885,Z1885⟩,⟨Z2660,Z6967,Z2660,Z2660⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z3759,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R u8 Z1213 8),Z5290,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2050,Z5836,Z2050,Z2050⟩,⟨Z2784,(R Z7175 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R u107 Z556 107),Z4242,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1411 u92 92),Z5402,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2240 107),Z6304,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2953,(R Z7341 u16 16),Z2953,Z2953⟩⟩,⟨⟨Z934,Z4474,Z934,Z934⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5593,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2486 u128 128),Z6800,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3158,(R Z7513 u30 30),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1133,Z5206,Z1133,Z1133⟩,⟨Z1949,Z5765,Z1949,Z1949⟩,⟨Z2678,(R Z7001 u30 30),Z2678,Z2678⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z3810,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R u29 Z1255 29),Z5317,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2066,Z5867,Z2066,Z2066⟩,⟨Z2821,Z7219,Z2821,Z2821⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4308,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5440,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u45 Z2299 45),(R Z6460 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u106 Z2989 106),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u28 Z994 28),Z4554,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1731,Z5622,Z1731,Z1731⟩,⟨(R u113 Z2519 113),(R Z6850 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3209,Z7584,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1150 23),Z5239,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1981,Z5787,Z1981,Z1981⟩,⟨Z2731,(R Z7055 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z365 8),Z3861,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u28 Z1322 28),Z5349,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R Z2099 u72 72),Z6032,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2853,(R (R Z7271 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z776,Z4351,Z776,Z776⟩,⟨(R (R Z1569 u78 78) u93 93),Z5470,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨Z2329,(R (R Z6697 u64 64) u128 128),Z2329,Z2329⟩,⟨(R u107 Z3037 107),Z7426,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1016,Z4602,Z1016,Z1016⟩,⟨Z1784,Z5647,Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R Z6901 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3263,Z7635,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3680,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u23 Z1166 23),Z5268,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2020,Z5813,Z2020,Z2020⟩,⟨Z2768,Z7110,Z2768,Z2768⟩⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,⟨(R Z1357 u92 92),Z5381,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2216 43),Z6120,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2887 u128 128),(R (R Z7311 u16 16) u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z883,Z4438,Z883,Z883⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5491,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6755 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7467 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z1042,Z4648,Z1042,Z1042⟩,⟨Z1856,Z5676,Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R Z6928 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3399,(R (R Z7681 u64 64) u128 128),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3437,(R (R Z7687 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R Z1091 u87 87),Z4672,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1863,Z5683,Z1863,Z1863⟩,⟨Z2639,(R Z6937 u30 30),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1201,Z5274,Z1201,Z1201⟩,⟨Z2032,Z5819,Z2032,Z2032⟩,⟨Z2773,Z7125,Z2773,Z2773⟩⟩,⟨⟨(R u106 Z505 106),Z4196,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u28 Z1365 28),Z5388,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u43 Z2224 43),(R (R Z6168 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2892 u128 128),(R Z7321 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z920,Z4451,Z920,Z920⟩,⟨(R u23 Z1592 23),Z5501,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2435,(R Z6775 u16 16),Z2435,Z2435⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7488 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R Z7777 u30 30),(R u65 Z34 65)⟩,⟨Z1122,Z4732,Z1122,Z1122⟩,⟨Z1890,Z5707,Z1890,Z1890⟩,⟨Z2666,Z6974,Z2666,Z2666⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3764,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1238,Z5304,Z1238,Z1238⟩,⟨Z2055,Z5846,Z2055,Z2055⟩,⟨(R u23 Z2796 23),(R Z7186 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4254,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u28 Z1417 28),Z5412,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6352,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u106 Z2975 106),(R (R Z7362 u16 16) u30 30),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z971,Z4486,Z971,Z971⟩,⟨(R Z1672 u92 92),Z5608,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2508 113),Z6810,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7545 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R (R Z7814 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1138,Z5213,Z1138,Z1138⟩,⟨Z1965,Z5771,Z1965,Z1965⟩,⟨(R u49 Z2687 49),Z7010,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3823,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1304,Z5323,Z1304,Z1304⟩,⟨Z2077,Z5872,Z2077,Z2077⟩,⟨(R Z2836 u87 87),(R Z7229 u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z749 u16 16),Z4330,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u29 (R Z1487 u13 13) 29) u30 30),Z5446,(R (R u29 (R Z1487 u13 13) 29) u30 30),(R (R u29 (R Z1487 u13 13) 29) u30 30)⟩,⟨(R u109 Z2313 109),Z6520,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,Z7406,Z2999,Z2999⟩⟩,⟨⟨Z999,Z4570,Z999,Z999⟩,⟨(R Z1756 u42 42),Z5629,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u49 Z2526 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3235 u64 64),(R Z7601 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3653,Z141,Z141⟩,⟨(R u23 Z1155 23),Z5245,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1989,Z5795,Z1989,Z1989⟩,⟨Z2748,(R Z7073 u30 30),Z2748,Z2748⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3874,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1340,Z5359,Z1340,Z1340⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6052,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2866 u64 64),(R (R Z7292 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4360,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u29 Z1575 29),Z5477,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6722 u30 30),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3047,(R Z7435 u30 30),Z3047,Z3047⟩⟩,⟨⟨Z1025,Z4614,Z1025,Z1025⟩,⟨(R u107 Z1815 107),Z5652,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,Z6909,Z2574,Z2574⟩,⟨Z3324,(R Z7656 u30 30),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1096,Z4699,Z1096,Z1096⟩,⟨Z1875,Z5689,Z1875,Z1875⟩,⟨Z2648,(R (R Z6945 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z237 65),Z3722,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1205 23),Z5280,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2041,Z5829,Z2041,Z2041⟩,⟨Z2777,(R Z7142 u30 30),Z2777,Z2777⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4214,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1400,Z5394,Z1400,Z1400⟩,⟨(R u107 Z2229 107),(R Z6264 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2928 113),(R Z7327 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z924,Z4456,Z924,Z924⟩,⟨Z1617,Z5505,Z1617,Z1617⟩,⟨(R (R Z2460 u16 16) u64 64),Z6781,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7500 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,(R Z7784 u30 30),(R u1 Z41 1)⟩,⟨Z1126,Z5198,Z1126,Z1126⟩,⟨(R u109 Z1918 109),Z5757,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2671,Z6979,Z2671,Z2671⟩⟩,⟨⟨(R Z298 u78 78),Z3773,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5308,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u8 Z2059 8),Z5850,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2804,Z7191,Z2804,Z2804⟩⟩,⟨⟨(R u109 Z659 109),Z4274,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u28 Z1422 28),Z5416,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u107 (R u106 Z2269 106) 107),Z6388,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨(R u106 Z2982 106),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z986,Z4497,Z986,Z986⟩,⟨(R (R Z1677 u92 92) u128 128),Z5613,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2512 113),Z6821,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3202,Z7570,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R (R Z7847 u64 64) u128 128),Z88⟩,⟨Z1142,Z5218,Z1142,Z1142⟩,⟨Z1969,Z5780,Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3830,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u28 Z1309 28),Z5340,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2083,Z5972,Z2083,Z2083⟩,⟨Z2840,(R (R Z7237 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z756,Z4337,Z756,Z756⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5452,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u109 Z2319 109),Z6612,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3011 43),(R Z7414 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u28 Z1003 28),Z4578,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u106 Z1771 106),Z5635,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u49 Z2530 49),(R Z6885 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3250,Z7610,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3661,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u23 Z1159 23),Z5250,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1993,Z5800,Z1993,Z1993⟩,⟨Z2754,Z7091,Z2754,Z2754⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3879,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1350,Z5373,Z1350,Z1350⟩,⟨(R u106 (R Z2204 u105 105) 106),Z6089,(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,⟨Z2872,(R Z7296 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4422,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1580 23),Z5481,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2358 109),(R Z6732 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u28 Z3067 28),(R (R Z7443 u64 64) u128 128),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z1034,Z4632,Z1034,Z1034⟩,⟨(R u107 Z1828 107),Z5667,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R Z6917 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3337,Z7663,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R (R Z7722 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1102,Z4706,Z1102,Z1102⟩,⟨Z1880,Z5699,Z1880,Z1880⟩,⟨Z2653,Z6960,Z2653,Z2653⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3741,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u23 (R u8 Z1209 8) 23),Z5285,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z2047,Z5833,Z2047,Z2047⟩,⟨Z2781,(R (R Z7169 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u43 Z532 43),Z4228,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1408 u92 92),Z5399,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2237 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2942 u105 105),(R Z7332 u16 16),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨Z931,Z4464,Z931,Z931⟩,⟨(R (R Z1624 u87 87) u93 93),Z5588,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2483,Z6793,Z2483,Z2483⟩,⟨(R u109 Z3143 109),Z7508,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1130,Z5203,Z1130,Z1130⟩,⟨(R u109 Z1931 109),Z5761,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2675,Z6984,Z2675,Z2675⟩⟩,⟨⟨(R u8 Z307 8),Z3795,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5312,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2063,Z5864,Z2063,Z2063⟩,⟨Z2816,Z7204,Z2816,Z2816⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4288,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5435,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u107 Z2274 107),Z6440,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u106 Z2986 106),(R Z7383 u16 16),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u28 Z991 28),Z4504,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5617,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6830 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3206 u128 128),(R Z7579 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1146,Z5235,Z1146,Z1146⟩,⟨Z1976,Z5784,Z1976,Z1976⟩,⟨(R u113 Z2720 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3854,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1316,Z5345,Z1316,Z1316⟩,⟨Z2092,Z6000,Z2092,Z2092⟩,⟨Z2846,(R Z7263 u30 30),Z2846,Z2846⟩⟩,⟨⟨Z773,Z4344,Z773,Z773⟩,⟨Z1563,Z5466,Z1563,Z1563⟩,⟨(R u109 Z2326 109),(R (R Z6649 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3031 107),(R (R Z7422 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u28 Z1007 28),Z4588,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1776,Z5644,Z1776,Z1776⟩,⟨(R u113 Z2551 113),Z6895,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3260 u128 128),Z7628,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3675,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u23 Z1163 23),Z5255,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2012,Z5810,Z2012,Z2012⟩,⟨Z2762,(R Z7098 u30 30),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1354 u92 92),Z5378,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2212 43),(R Z6108 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2879,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4433,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1584 29),Z5486,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6740,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7459 u30 30),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z1039 u92 92),Z4640,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1849,Z5671,Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R Z6924 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3394,Z7673,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,(R (R Z7732 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1111,Z4718,Z1111,Z1111⟩,⟨Z1886,Z5703,Z1886,Z1886⟩,⟨Z2661,Z6969,Z2661,Z2661⟩⟩,⟨⟨(R u8 Z263 8),Z3760,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u8 Z1215 8),Z5294,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2051,Z5837,Z2051,Z2051⟩,⟨Z2785,(R Z7176 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u107 Z557 107),Z4244,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1412,Z5408,Z1412,Z1412⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6320,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z2957,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨Z936,Z4476,Z936,Z936⟩,⟨Z1653,Z5594,Z1653,Z1653⟩,⟨(R u49 Z2490 49),Z6801,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7517,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1134,Z5207,Z1134,Z1134⟩,⟨Z1953,Z5766,Z1953,Z1953⟩,⟨Z2679,(R Z7003 u30 30),Z2679,Z2679⟩⟩,⟨⟨(R u23 Z320 23),Z3811,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1278,Z5318,Z1278,Z1278⟩,⟨(R u8 Z2067 8),Z5868,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2827,Z7223,Z2827,Z2827⟩⟩,⟨⟨Z724,Z4312,Z724,Z724⟩,⟨(R u28 (R u12 Z1432 12) 28),Z5441,(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u45 Z2300 45),Z6464,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2990,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z995,Z4556,Z995,Z995⟩,⟨Z1743,Z5623,Z1743,Z1743⟩,⟨(R u113 Z2521 113),(R Z6851 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3210 u128 128),Z7586,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1151 23),Z5240,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1982,Z5788,Z1982,Z1982⟩,⟨Z2734,(R Z7056 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z366 8),Z3863,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u28 Z1323 28),Z5350,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R Z2100 u72 72),Z6033,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2856,(R (R Z7277 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z813,Z4352,Z813,Z813⟩,⟨(R (R Z1570 u78 78) u93 93),Z5471,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 Z2331 45),(R (R Z6712 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3041 107),Z7429,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1018,Z4604,Z1018,Z1018⟩,⟨(R u43 Z1789 43),Z5648,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z6902,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3317,Z7639,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3682,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u23 Z1167 23),Z5269,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2021,Z5814,Z2021,Z2021⟩,⟨Z2769,Z7112,Z2769,Z2769⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3906,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R Z1359 u92 92),Z5382,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2217 43),Z6124,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2888 u128 128),(R Z7312 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z894,Z4440,Z894,Z894⟩,⟨(R u29 Z1588 29),Z5492,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6766 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7473 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),Z4656,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1857,Z5677,Z1857,Z1857⟩,⟨(R u113 Z2617 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3432,Z7682,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R Z7697 u30 30),(R u1 Z18 1)⟩,⟨(R Z1093 u93 93),Z4696,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1864,Z5684,Z1864,Z1864⟩,⟨Z2645,Z6938,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z231 65),Z3716,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1202 23),Z5275,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2034,Z5820,Z2034,Z2034⟩,⟨Z2774,(R Z7137 u30 30),Z2774,Z2774⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4202,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u28 Z1368 28),Z5389,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u43 Z2225 43),(R Z6236 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2902 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z921,Z4452,Z921,Z921⟩,⟨Z1604,Z5502,Z1604,Z1604⟩,⟨(R Z2456 u64 64),(R Z6777 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3117 45),Z7489,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1123,Z5193,Z1123,Z1123⟩,⟨(R u45 Z1892 45),Z5753,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2667,Z6976,Z2667,Z2667⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3765,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1240,Z5305,Z1240,Z1240⟩,⟨(R u8 Z2056 8),Z5847,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u23 Z2797 23),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4256,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5413,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u43 Z2250 43),Z6356,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2976,(R (R Z7363 u16 16) u30 30),Z2976,Z2976⟩⟩,⟨⟨(R Z983 u87 87),Z4488,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5609,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2509 113),Z6812,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3189,Z7561,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R (R Z7816 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1139,Z5214,Z1139,Z1139⟩,⟨Z1966,Z5772,Z1966,Z1966⟩,⟨(R u49 Z2688 49),Z7011,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3826,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1305 u93 93),Z5324,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2078,Z5953,Z2078,Z2078⟩,⟨(R Z2837 u87 87),Z7230,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z752,Z4332,Z752,Z752⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5449,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u109 Z2315 109),(R Z6592 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3005 43),(R (R Z7410 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u28 Z1000 28),Z4572,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u106 Z1768 106),Z5630,(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u49 Z2527 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3236 u64 64),(R Z7602 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3654,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u23 Z1156 23),Z5246,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1990,Z5797,Z1990,Z1990⟩,⟨Z2749,(R (R Z7081 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u8 Z376 8),Z3875,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1341,Z5360,Z1341,Z1341⟩,⟨(R u106 Z2201 106),Z6056,(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨Z2867,(R Z7293 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z4362,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨(R u29 Z1576 29),Z5478,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6725,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3052,Z7436,Z3052,Z3052⟩⟩,⟨⟨Z1027,Z4616,Z1027,Z1027⟩,⟨(R u107 Z1818 107),Z5663,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,Z6913,Z2575,Z2575⟩,⟨Z3325,(R Z7657 u30 30),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,Z7707,(R u65 Z22 65)⟩,⟨Z1098,Z4700,Z1098,Z1098⟩,⟨Z1876,Z5690,Z1876,Z1876⟩,⟨Z2650,Z6956,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z239 65),Z3733,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1206 23),Z5281,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2043,Z5830,Z2043,Z2043⟩,⟨Z2778,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4216,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1403,Z5395,Z1403,Z1403⟩,⟨(R u107 Z2230 107),(R Z6280 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2930 113),(R Z7328 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z926,Z4458,Z926,Z926⟩,⟨(R (R Z1619 u87 87) u93 93),Z5506,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨Z2476,(R Z6784 u30 30),Z2476,Z2476⟩,⟨(R u109 Z3134 109),(R Z7503 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1127,Z5199,Z1127,Z1127⟩,⟨(R u109 Z1924 109),Z5758,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2672,Z6980,Z2672,Z2672⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3774,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1249 u87 87),Z5309,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2060,Z5851,Z2060,Z2060⟩,⟨(R u23 Z2807 23),(R Z7193 u30 30),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4276,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u28 (R u12 Z1423 12) 28),Z5417,(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨(R u107 (R u106 Z2270 106) 107),Z6401,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨Z2983,(R Z7373 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R Z988 u87 87),Z4498,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1678,Z5614,Z1678,Z1678⟩,⟨(R u113 Z2513 113),Z6823,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3203,Z7574,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R (R Z7850 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1143,Z5219,Z1143,Z1143⟩,⟨Z1970,Z5781,Z1970,Z1970⟩,⟨(R u113 Z2714 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3831,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u28 Z1310 28),Z5342,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2086,Z5984,Z2086,Z2086⟩,⟨Z2841,Z7244,Z2841,Z2841⟩⟩,⟨⟨Z758,Z4338,Z758,Z758⟩,⟨Z1556,Z5453,Z1556,Z1556⟩,⟨(R u109 Z2320 109),Z6616,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3016 43),Z7415,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u28 Z1004 28),Z4580,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u106 Z1772 106),Z5636,(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u49 Z2532 49),Z6887,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3252,(R (R Z7611 u64 64) u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3670,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u23 Z1160 23),Z5251,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1994,Z5801,Z1994,Z1994⟩,⟨Z2756,Z7092,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z414 1),Z3880,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1351,Z5374,Z1351,Z1351⟩,⟨(R u106 (R Z2205 u105 105) 106),Z6092,(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨Z2873,(R Z7299 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4424,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1581 23),Z5483,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6735,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3073 u64 64),(R Z7455 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z1036 u92 92),Z4636,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1833,Z5668,Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R Z6919 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3340,Z7664,Z3340,Z3340⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R (R Z7726 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1105,Z4708,Z1105,Z1105⟩,⟨Z1882,Z5700,Z1882,Z1882⟩,⟨Z2654,(R Z6962 u30 30),Z2654,Z2654⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z3756,(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨(R u23 Z1210 23),Z5288,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2048,Z5834,Z2048,Z2048⟩,⟨Z2782,(R (R Z7171 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u107 Z551 107),Z4236,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1409 u92 92),Z5400,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2238 107),Z6296,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,(R (R Z7334 u16 16) u30 30),Z2946,Z2946⟩⟩,⟨⟨Z932,Z4466,Z932,Z932⟩,⟨Z1625,Z5590,Z1625,Z1625⟩,⟨(R Z2484 u128 128),Z6794,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 Z3145 109),Z7509,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R Z7791 u30 30),(R u65 Z62 65)⟩,⟨Z1131,Z5204,Z1131,Z1131⟩,⟨Z1939,Z5763,Z1939,Z1939⟩,⟨Z2676,Z6988,Z2676,Z2676⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z3799,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨(R Z1253 u72 72),Z5314,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u8 Z2064 8),Z5865,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2818,Z7215,Z2818,Z2818⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z4296,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u28 Z1428 28),Z5436,(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u107 Z2276 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2987,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z992,Z4508,Z992,Z992⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5620,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3207 u128 128),Z7580,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1147,Z5237,Z1147,Z1147⟩,⟨Z1979,Z5785,Z1979,Z1979⟩,⟨(R u113 Z2725 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3859,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1317,Z5347,Z1317,Z1317⟩,⟨(R Z2097 u72 72),Z6012,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2847,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z774,Z4349,Z774,Z774⟩,⟨(R (R Z1566 u78 78) u93 93),Z5468,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 Z2327 109),Z6677,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3033 107),Z7423,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1008,Z4592,Z1008,Z1008⟩,⟨(R u106 Z1777 106),Z5645,(R u106 Z1777 106),(R u106 Z1777 106)⟩,⟨(R u113 Z2552 113),Z6898,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3261 u128 128),(R (R Z7629 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3677,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u23 Z1164 23),Z5256,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2017,Z5811,Z2017,Z2017⟩,⟨Z2763,(R (R Z7106 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1355 u92 92),Z5379,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2213 43),Z6112,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2882,(R Z7307 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4434,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1585 29),Z5487,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6742,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z1040 u92 92),Z4642,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1850,Z5673,Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R Z6926 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3395,Z7675,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3488,(R Z7772 u30 30),(R u65 Z30 65)⟩,⟨Z1114,Z4720,Z1114,Z1114⟩,⟨Z1887,Z5704,Z1887,Z1887⟩,⟨Z2662,(R (R Z6970 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u14 Z267 14),Z3761,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u8 Z1217 8),Z5295,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2052,Z5843,Z2052,Z2052⟩,⟨Z2786,(R Z7177 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u107 Z558 107),Z4246,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u28 Z1414 28),Z5409,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2242,Z6332,Z2242,Z2242⟩,⟨Z2959,(R (R Z7344 u16 16) u30 30),Z2959,Z2959⟩⟩,⟨⟨(R u23 Z941 23),Z4478,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1654,Z5595,Z1654,Z1654⟩,⟨(R u49 Z2505 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7531 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R (R Z7807 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1135,Z5209,Z1135,Z1135⟩,⟨Z1955,Z5767,Z1955,Z1955⟩,⟨Z2680,(R Z7004 u30 30),Z2680,Z2680⟩⟩,⟨⟨Z341,Z3813,Z341,Z341⟩,⟨Z1284,Z5319,Z1284,Z1284⟩,⟨(R u8 Z2068 8),Z5869,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2830,Z7225,Z2830,Z2830⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4318,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u28 (R u12 Z1433 12) 28),Z5442,(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R u45 Z2306 45),Z6476,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u106 Z2991 106),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z996,Z4560,Z996,Z996⟩,⟨Z1744,Z5624,Z1744,Z1744⟩,⟨(R u49 Z2523 49),(R Z6854 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,(R (R Z7587 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1152 23),Z5242,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1985,Z5792,Z1985,Z1985⟩,⟨Z2736,(R (R Z7059 u16 16) u30 30),Z2736,Z2736⟩⟩,⟨⟨(R u8 Z369 8),Z3866,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1327,Z5351,Z1327,Z1327⟩,⟨(R Z2101 u72 72),(R Z6040 u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2863,Z7288,Z2863,Z2863⟩⟩,⟨⟨(R (R (R Z824 u72 72) u76 76) u78 78),Z4357,(R (R (R Z824 u72 72) u76 76) u78 78),(R (R (R Z824 u72 72) u76 76) u78 78)⟩,⟨(R Z1571 u78 78),Z5472,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2332 45),Z6713,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3042 107),Z7430,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1019,Z4608,Z1019,Z1019⟩,⟨(R u43 Z1793 43),Z5649,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2556 113),Z6904,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3318,Z7641,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3683,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1168 23),Z5270,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2025,Z5815,Z2025,Z2025⟩,⟨Z2770,Z7114,Z2770,Z2770⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3934,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1360,Z5383,Z1360,Z1360⟩,⟨(R u43 Z2218 43),(R Z6136 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2889,(R Z7316 u16 16),Z2889,Z2889⟩⟩,⟨⟨Z905,Z4444,Z905,Z905⟩,⟨(R u23 Z1589 23),Z5493,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3105,(R (R Z7478 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),Z4664,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1859,Z5678,Z1859,Z1859⟩,⟨Z2626,Z6933,Z2626,Z2626⟩,⟨Z3433,Z7683,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R Z7701 u30 30),(R u65 Z19 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4697,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1866,Z5685,Z1866,Z1866⟩,⟨Z2646,Z6942,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1203 23),Z5276,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2035,Z5821,Z2035,Z2035⟩,⟨Z2775,(R Z7139 u30 30),Z2775,Z2775⟩⟩,⟨⟨Z512,Z4206,Z512,Z512⟩,⟨Z1371,Z5392,Z1371,Z1371⟩,⟨(R u107 Z2227 107),(R Z6244 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2921 113),(R Z7324 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z922,Z4454,Z922,Z922⟩,⟨Z1605,Z5503,Z1605,Z1605⟩,⟨(R Z2457 u16 16),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3119 45),Z7490,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R Z7782 u30 30),(R u1 Z38 1)⟩,⟨Z1124,Z5195,Z1124,Z1124⟩,⟨(R u45 Z1904 45),Z5754,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2668,Z6977,Z2668,Z2668⟩⟩,⟨⟨(R Z296 u72 72),Z3767,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1242,Z5306,Z1242,Z1242⟩,⟨Z2057,Z5848,Z2057,Z2057⟩,⟨Z2801,Z7189,Z2801,Z2801⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4262,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u28 Z1420 28),Z5414,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6368 u30 30),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u106 Z2978 106),(R (R Z7366 u16 16) u30 30),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z984 u87 87),Z4494,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5610,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2510 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3191,Z7567,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R (R Z7817 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1140,Z5215,Z1140,Z1140⟩,⟨Z1967,Z5773,Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z7012,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3828,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1306 u93 93),Z5325,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2080,Z5956,Z2080,Z2080⟩,⟨(R Z2838 u87 87),Z7234,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z753,Z4334,Z753,Z753⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5450,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u109 Z2316 109),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3007 43),Z7411,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z1001,Z4574,Z1001,Z1001⟩,⟨Z1769,Z5631,Z1769,Z1769⟩,⟨(R u49 Z2528 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3237,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3656,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u23 Z1157 23),Z5248,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1991,Z5798,Z1991,Z1991⟩,⟨Z2750,Z7083,Z2750,Z2750⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3876,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1342,Z5361,Z1342,Z1342⟩,⟨(R u106 (R Z2202 u105 105) 106),Z6072,(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,⟨Z2869,(R Z7294 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z829 u72 72) u76 76) u78 78),Z4364,(R (R (R Z829 u72 72) u76 76) u78 78),(R (R (R Z829 u72 72) u76 76) u78 78)⟩,⟨Z1578,Z5479,Z1578,Z1578⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6727,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u28 Z3056 28),Z7440,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨Z1028,Z4620,Z1028,Z1028⟩,⟨(R u107 Z1819 107),Z5664,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),Z6915,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3327,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,Z7708,(R u65 Z23 65)⟩,⟨Z1099,Z4702,Z1099,Z1099⟩,⟨Z1877,Z5691,Z1877,Z1877⟩,⟨Z2651,(R (R Z6958 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨Z244,Z3735,Z244,Z244⟩,⟨(R u23 (R u8 Z1207 8) 23),Z5282,(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨Z2044,Z5831,Z2044,Z2044⟩,⟨Z2779,Z7160,Z2779,Z2779⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4220,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1404,Z5396,Z1404,Z1404⟩,⟨(R u107 Z2235 107),(R Z6284 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2934 113),(R Z7330 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z927,Z4460,Z927,Z927⟩,⟨(R (R Z1620 u87 87) u93 93),Z5507,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2479,Z6788,Z2479,Z2479⟩,⟨(R u109 Z3137 109),Z7504,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3531,(R Z7787 u30 30),(R u1 Z43 1)⟩,⟨Z1128,Z5200,Z1128,Z1128⟩,⟨(R u109 Z1925 109),Z5759,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2673,(R (R Z6981 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨(R (R Z1250 u72 72) u87 87),Z5310,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2061,Z5852,Z2061,Z2061⟩,⟨Z2808,Z7200,Z2808,Z2808⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4280,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5431,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u107 (R u106 Z2271 106) 107),Z6404,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨(R u106 Z2984 106),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z989,Z4499,Z989,Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5615,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),Z6824,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3204,Z7576,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z113,Z3618,(R (R Z7851 u64 64) u128 128),Z113⟩,⟨Z1144,Z5220,Z1144,Z1144⟩,⟨Z1973,Z5782,Z1973,Z1973⟩,⟨(R u113 Z2718 113),Z7027,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3842,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u28 Z1311 28),Z5343,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2087,(R Z5993 u30 30),Z2087,Z2087⟩,⟨Z2843,Z7246,Z2843,Z2843⟩⟩,⟨⟨Z764,Z4339,Z764,Z764⟩,⟨Z1558,Z5464,Z1558,Z1558⟩,⟨(R u109 Z2321 109),Z6620,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3018 43),Z7419,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1005,Z4582,Z1005,Z1005⟩,⟨(R u106 Z1774 106),Z5637,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2549 113),Z6889,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3255,(R (R Z7622 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z177,Z3671,Z177,Z177⟩,⟨(R u23 Z1161 23),Z5253,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1995,Z5808,Z1995,Z1995⟩,⟨Z2757,(R (R Z7094 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,Z5375,Z1352,Z1352⟩,⟨(R u106 (R Z2206 u105 105) 106),(R (R Z6097 u64 64) u128 128),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨Z2876,(R Z7303 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4430,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1582,Z5484,Z1582,Z1582⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6736,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3080,(R Z7457 u30 30),Z3080,Z3080⟩⟩,⟨⟨(R Z1037 u92 92),Z4637,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1837,Z5669,Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z6920 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3392,Z7665,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,Z7728,(R u65 Z27 65)⟩,⟨Z1107,Z4712,Z1107,Z1107⟩,⟨Z1884,Z5701,Z1884,Z1884⟩,⟨Z2659,Z6963,Z2659,Z2659⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z3758,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u23 (R u8 Z1211 8) 23),Z5289,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z2049,Z5835,Z2049,Z2049⟩,⟨Z2783,(R Z7173 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u107 Z554 107),Z4240,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1410 u92 92),Z5401,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2239 107),Z6300,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2947,(R Z7339 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z933,Z4468,Z933,Z933⟩,⟨(R u28 Z1630 28),Z5591,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R Z2485 u128 128),Z6798,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3153 u93 93),(R (R Z7511 u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1132,Z5205,Z1132,Z1132⟩,⟨Z1943,Z5764,Z1943,Z1943⟩,⟨Z2677,(R (R Z6991 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u8 Z309 8),Z3800,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1254,Z5315,Z1254,Z1254⟩,⟨(R u8 Z2065 8),Z5866,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2819,Z7216,Z2819,Z2819⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z4306,(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R u28 (R u12 Z1429 12) 28),Z5438,(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u45 Z2298 45),Z6452,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2988 106),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z993,Z4512,Z993,Z993⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5621,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6849 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3208 u128 128),Z7583,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1149 23),Z5238,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1980,Z5786,Z1980,Z1980⟩,⟨(R u113 Z2726 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3860,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u28 Z1321 28),Z5348,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R Z2098 u72 72),Z6020,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2852,Z7268,Z2852,Z2852⟩⟩,⟨⟨Z775,Z4350,Z775,Z775⟩,⟨(R (R Z1568 u78 78) u93 93),Z5469,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 (R Z2328 u105 105) 109),Z6692,(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,⟨(R u107 Z3035 107),(R Z7425 u30 30),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u28 Z1009 28),Z4596,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1780,Z5646,Z1780,Z1780⟩,⟨(R u113 Z2553 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3262 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3679,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u23 Z1165 23),Z5257,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2018,Z5812,Z2018,Z2018⟩,⟨Z2764,(R Z7109 u30 30),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1356 u92 92),Z5380,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2214 43),Z6116,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2885,(R Z7308 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4435,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5490,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6747 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3102 u92 92),Z7464,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z1041 u92 92),Z4644,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1853,Z5675,Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R Z6927 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3397,(R (R Z7677 u64 64) u128 128),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3489,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z1116 u30 30),Z4724,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1888,Z5705,Z1888,Z1888⟩,⟨Z2663,Z6971,Z2663,Z2663⟩⟩,⟨⟨Z283,Z3762,Z283,Z283⟩,⟨(R u8 Z1220 8),Z5296,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2053 8),Z5844,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2787,(R (R Z7179 u16 16) u30 30),Z2787,Z2787⟩⟩,⟨⟨(R Z559 u76 76),Z4248,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u28 Z1415 28),Z5410,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u43 Z2247 43),Z6336,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2970 u42 42),(R Z7345 u16 16),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z960,Z4480,Z960,Z960⟩,⟨Z1659,Z5596,Z1659,Z1659⟩,⟨(R u113 Z2506 113),Z6806,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7536 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,(R (R Z7811 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1136,Z5210,Z1136,Z1136⟩,⟨Z1959,Z5769,Z1959,Z1959⟩,⟨Z2681,(R Z7005 u30 30),Z2681,Z2681⟩⟩,⟨⟨Z344,Z3817,Z344,Z344⟩,⟨(R Z1301 u93 93),Z5320,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u8 Z2069 8),Z5870,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2834,(R (R Z7226 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4322,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u28 Z1435 28),Z5444,(R u28 Z1435 28),(R u28 Z1435 28)⟩,⟨(R u45 Z2309 45),Z6484,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u106 Z2992 106),Z7399,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u28 Z997 28),Z4562,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1754,Z5627,Z1754,Z1754⟩,⟨(R u49 Z2524 49),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3232 u64 64),(R Z7597 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1153 23),Z5243,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1986,Z5793,Z1986,Z1986⟩,⟨Z2742,(R Z7062 u16 16),Z2742,Z2742⟩⟩,⟨⟨(R u8 Z372 8),Z3868,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1338,Z5353,Z1338,Z1338⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6044,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2864 u64 64),(R (R Z7289 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),Z4358,(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨Z1572,Z5474,Z1572,Z1572⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6715 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u107 Z3044 107),Z7432,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1021,Z4610,Z1021,Z1021⟩,⟨(R u43 Z1802 43),Z5650,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2557 113),Z6905,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3321,(R (R Z7642 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3684,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1171 23),Z5272,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2028,Z5816,Z2028,Z2028⟩,⟨Z2771,Z7115,Z2771,Z2771⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4190,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u28 Z1361 28),Z5385,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u43 Z2222 43),Z6140,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2890 u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z906,Z4449,Z906,Z906⟩,⟨(R u23 Z1590 23),Z5499,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6770 u16 16) u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3108 45),Z7484,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z4666,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1861,Z5679,Z1861,Z1861⟩,⟨Z2628,Z6934,Z2628,Z2628⟩,⟨Z3434,(R (R Z7684 u64 64) u128 128),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40575 ok40575)
