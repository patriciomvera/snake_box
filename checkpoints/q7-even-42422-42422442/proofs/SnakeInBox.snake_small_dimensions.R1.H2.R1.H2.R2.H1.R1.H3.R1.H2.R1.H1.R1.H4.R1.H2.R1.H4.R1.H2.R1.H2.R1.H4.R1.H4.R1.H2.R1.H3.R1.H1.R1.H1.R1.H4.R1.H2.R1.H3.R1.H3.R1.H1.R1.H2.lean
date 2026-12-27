import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s16470 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 127555698163816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16443138213) (lf 15638012073) (lf 116561319460922)) (node (lf 15944059559941) (lf 5302198343) (lf 1958079) (lf 83571205439512)) (node (lf 10268893319) (lf 14027448525) (lf 3391821) (lf 756691602709479454)) (node (lf 30239321546759) (lf 104576584825608356753915930) (lf 878294296514854936) (lf 109957605818426))) (node (node (node (lf 13221798021) (lf 1098979475557613610) (lf 13221798021) (lf 13221798021)) (lf 9076653869361651925142) (lf 1958123) (lf 13087014976)) (node (lf 87420906365067) (lf 99135754527527676485877768) (lf 3522833) (lf 954846689523875864)) (node (lf 7969714099905612644488) (lf 64327135043605) (lf 3490139) (lf 86867861569566)) (node (lf 57727649128485) (lf 8389369933) (lf 10939219996) (lf 116554675683392))) (node (node (lf 22541666164743) (lf 35738356244511) (lf 7852564565) (lf 684626312090026000)) (node (lf 720655664502898824) (lf 1679437) (lf 3440927) (lf 86867861291036)) (node (lf 1279072873654468620) (lf 974919) (lf 3244397) (lf 954855485616898088)) (node (lf 3288686607) (lf 1892547) (lf 107212987383838) (lf 114359947386960))) (node (node (lf 110512261177481) (lf 1597507) (lf 206716105818200) (lf 819734303461523472)) (node (lf 10182981044251920580612) (lf 131405532684431) (lf 3391803) (lf 8321974300)) (node (lf 10805772432) (lf 6510288921) (lf 3416479) (lf 100063880151094)) (node (lf 4362477585) (lf 15638257831) (lf 100066497396790) (lf 101164599607310)))) (node (node (node (node (lf 1138823) (lf 828753601907441700) (lf 1138823) (lf 1138823)) (lf 2007189) (lf 16040943787) (lf 13087014970)) (node (lf 112709673787531) (lf 15503794375) (lf 3252619) (lf 711652312329994264)) (node (lf 10671546503) (lf 14027432137) (lf 3539279) (lf 819741997492781086)) (node (lf 100616656707719) (lf 2056403) (lf 83567380529176) (lf 113256140750906))) (node (node (node (lf 2617319431) (lf 130854232637488) (lf 2617319431) (lf 2617319431)) (lf 12416639145) (lf 1958097) (lf 13087244352)) (node (lf 113810124955787) (lf 8560262142083443769540) (lf 3326229) (lf 918817891968090136)) (node (lf 7969822190145161560200) (lf 9003002018649834406084) (lf 3408225) (lf 918821193724297246)) (node (lf 1044936279962468516) (lf 794719) (lf 4496818204) (lf 109959485063240))) (node (node (lf 40133852274697) (lf 4228341815) (lf 134706416615636) (lf 954842291477118992)) (node (lf 936836693155233928) (lf 100344827939109294114947140) (lf 3178789) (lf 92365419511836)) (node (lf 10551960982613777399822) (lf 1777863) (lf 3277173) (lf 954855485616947240)) (node (lf 4228259855) (lf 7315726437) (lf 89620801650718) (lf 14161477680))) (node (node (lf 1006739467) (lf 1614019) (lf 2056315) (lf 79171280125968)) (node (lf 10268876933) (lf 1071971074416623758) (lf 3375425) (lf 116553870213148)) (node (lf 417827) (lf 14564368585) (lf 3383707) (lf 918834385984782390)) (node (lf 63225878470707) (lf 15503777959) (lf 100062001020963) (lf 101165808386068)))) (node (node (node (node (lf 7158066364012550996100) (lf 1044936279626416164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11437512784544503578662) (lf 1941613) (lf 113262784528448)) (node (lf 1171471) (lf 44535120453701) (lf 3326211) (lf 819738698957897752)) (node (lf 1261021641035644936) (lf 696403) (lf 3490133) (lf 819742001921966110)) (node (lf 1035920284480454790) (lf 2056347) (lf 954870333587488792) (lf 954873077803057216))) (node (node (node (lf 11208302727) (lf 1098986073566904388) (lf 11208302727) (lf 11208302727)) (lf 101717040758936) (lf 130857723298000) (lf 113262784675918)) (node (lf 26939175854093) (lf 8560262142083443769480) (lf 3490073) (lf 83571205734424)) (node (lf 3959660571) (lf 9003002017000365523092) (lf 3539297) (lf 819747495050919976)) (node (lf 1400875) (lf 12986944728738600517712) (lf 113262784528412) (lf 113258019946574))) (node (node (lf 84122371432583) (lf 12819292319) (lf 974903) (lf 711647910256951312)) (node (lf 7748434236364146507923) (lf 8707854109071898132620) (lf 3162419) (lf 927841584031383580)) (node (lf 720663361889681550) (lf 2023575) (lf 3424633) (lf 100059853570102)) (node (lf 4228210703) (lf 15638241477) (lf 107212987924510) (lf 828753600028393480))) (node (node (lf 10403029131) (lf 46734412161093) (lf 8255266875) (lf 79173159223312)) (node (lf 2080579607) (lf 53331750412365) (lf 3506497) (lf 109959484866588)) (node (lf 1466531) (lf 761931) (lf 107212047613968) (lf 954863183003811894)) (node (lf 12282388627) (lf 7047258185) (lf 4295442467) (lf 101166211137574)))) (node (node (node (node (lf 4630618117) (lf 1071947978161651750) (lf 4630618117) (lf 4630618117)) (lf 105015777091751) (lf 1941733) (lf 116561319460928)) (node (lf 5301739535) (lf 57729259970569) (lf 3244301) (lf 819738703387082776)) (node (lf 119307817394325) (lf 1728707) (lf 3424599) (lf 86869740568606)) (node (lf 57727112241189) (lf 6510321693) (lf 107212987154460) (lf 112156629106752))) (node (node (lf 13356032135) (lf 94905178124557991190806554) (lf 8389566579) (lf 116561319559252)) (node (lf 10035389090457605750792) (lf 13893214411) (lf 3490077) (lf 86865311154204)) (node (lf 10671579283) (lf 680007) (lf 3309923) (lf 92363272175656)) (node (lf 128654337392778) (lf 106994141370981130044981282) (lf 10939531292) (lf 10738098224))) (node (node (lf 92918464454789) (lf 21475369022) (lf 2023607) (lf 756683908678221840)) (node (lf 15944596496389) (lf 100948774286038799349235726) (lf 3408183) (lf 4295442460)) (node (lf 855771350710796430) (lf 729173) (lf 3539321) (lf 900819985864589366)) (node (lf 11142112670088564097038) (lf 7449944167) (lf 92365419733032) (lf 101165808336910))) (node (node (lf 7453250302387237781643) (lf 117111478853765) (lf 1711436586065756252) (lf 83566776254488)) (node (lf 2080563207) (lf 53331750412305) (lf 3375433) (lf 113256140750876)) (node (lf 1351813) (lf 679963) (lf 79171279937552) (lf 113254932676666)) (node (lf 1466533) (lf 15638257865) (lf 109964249595962) (lf 12349341744))))) (node (node (node (node (node (lf 1106053) (lf 130854233047150) (lf 1106053) (lf 1106053)) (lf 1515685) (lf 1049465172316979368) (lf 6442926115)) (node (lf 42333143965709) (lf 4899528711) (lf 137455464202430) (lf 711652307900809240)) (node (lf 12282175639) (lf 14027448521) (lf 3359055) (lf 756691603112132638)) (node (lf 3691307015) (lf 1810635) (lf 878301993096364056) (lf 954875276826345530))) (node (node (node (lf 7231862348606289805445) (lf 855781789896425520) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 9076626847213796245654) (lf 1958119) (lf 8322023459)) (node (lf 113809185431691) (lf 99135754527527676485861384) (lf 3178773) (lf 83569326637080)) (node (lf 7969822190145161576596) (lf 102762974726248130400632900) (lf 3539291) (lf 86869740617758)) (node (lf 57727649128457) (lf 6241755165) (lf 13086703644) (lf 116556554731584))) (node (node (lf 40133852209159) (lf 4362592311) (lf 13724936101522781798484) (lf 819734300642738192)) (node (lf 7674566190327676371080) (lf 59928551710733) (lf 3473695) (lf 86869740339228)) (node (lf 1302559) (lf 581655) (lf 3342701) (lf 92365419659304)) (node (lf 7449485355) (lf 1925315) (lf 89620801388574) (lf 747687703667327012))) (node (node (lf 110512261243017) (lf 565315) (lf 1693418338862825560) (lf 819734305340571664)) (node (lf 10182981046450943836164) (lf 1071971074416656582) (lf 3440955) (lf 109955995140124)) (node (lf 303139) (lf 729161) (lf 3441021) (lf 7822320307239519846454)) (node (lf 35737416572945) (lf 16040911047) (lf 107214598045750) (lf 1071957875914293262)))) (node (node (node (node (lf 1597575) (lf 101166076002340) (lf 1597575) (lf 1597575)) (lf 1098979476094877844) (lf 16846250155) (lf 13087244346)) (node (lf 112709673787525) (lf 13490512007) (lf 3260675) (lf 756688304174596120)) (node (lf 12282224791) (lf 14027432081) (lf 3375445) (lf 819741997895434270)) (node (lf 127005875314855) (lf 1728667) (lf 107212584779800) (lf 116554675683386))) (node (node (node (lf 4764803079) (lf 134152767569968) (lf 4764803079) (lf 4764803079)) (lf 12416639129) (lf 1941737) (lf 109964249792584)) (node (lf 927820697673220230) (lf 7969930299079227113608) (lf 3375385) (lf 927825091357048856)) (node (lf 1269787) (lf 8117540287063797563540) (lf 3440993) (lf 954849988864278558)) (node (lf 1044928033423917192) (lf 778319) (lf 13086752796) (lf 954875277631717452))) (node (node (lf 40134926016521) (lf 34638576148511) (lf 2023543) (lf 79171279880208)) (node (lf 936836693155217544) (lf 100344237589254090412032012) (lf 3260709) (lf 92367298560028)) (node (lf 10551960982613777367054) (lf 2023641) (lf 3252619) (lf 92365419708456)) (node (lf 7449600049) (lf 7852597349) (lf 86867861594142) (lf 114361557999696))) (node (node (lf 2885787659) (lf 1630403) (lf 8389615731) (lf 79173159174160)) (node (lf 14295441557) (lf 1071970524325265550) (lf 3408193) (lf 6442975260)) (node (lf 1351843) (lf 14564368537) (lf 13086703651) (lf 7822347328837284118582)) (node (lf 11289668611578869858322) (lf 1908841) (lf 100062001127478) (lf 855765297221992468)))) (node (node (node (node (lf 872488965) (lf 765703199339659302) (lf 872488965) (lf 872488965)) (lf 11437512784544503578646) (lf 68726792478797) (lf 116553870213155)) (node (lf 1140973575) (lf 57729259987013) (lf 3350935) (lf 819738699360550936)) (node (lf 1261056275853262868) (lf 680003) (lf 3539285) (lf 86865714036766)) (node (lf 1035927981061849222) (lf 6510321749) (lf 83569326448664) (lf 109957605818432))) (node (node (lf 11208351879) (lf 11585104751532957909018) (lf 7852679219) (lf 113262784905294)) (node (lf 26939175854089) (lf 8560262142083443753096) (lf 3375389) (lf 954846690329395224)) (node (lf 2080595987) (lf 729159) (lf 3162467) (lf 819747495453573160)) (node (lf 3959775243) (lf 1585320401457348696) (lf 116559171977244) (lf 116556554829908))) (node (node (lf 92918464454791) (lf 12819284126) (lf 2023667) (lf 711647912404434960)) (node (lf 1220629) (lf 8707854107422429315212) (lf 3309875) (lf 954863182198259740)) (node (lf 855771900802187414) (lf 1108004269683425430) (lf 3449251) (lf 954863182198292534)) (node (lf 7449600043) (lf 15906676933) (lf 107213658472488) (lf 101164196954120))) (node (node (lf 11476787339) (lf 97926681079912863791333380) (lf 2056435) (lf 954842292282884112)) (node (lf 1677910023) (lf 44535523155985) (lf 3522881) (lf 954875276826345500)) (node (lf 1315073083908046852) (lf 1007709) (lf 878301992559493136) (lf 100063880413238)) (node (lf 16308953267) (lf 7047258153) (lf 10939269178) (lf 855775199403425830)))) (node (node (node (node (lf 2483200005) (lf 855785095410728998) (lf 2483200005) (lf 2483200005)) (lf 105015642841255) (lf 1941709) (lf 6442975267)) (node (lf 2080497675) (lf 99135754527527676485877828) (lf 3293453) (lf 83567179153432)) (node (lf 101715094446217) (lf 1990867) (lf 3359067) (lf 900806791725056030)) (node (lf 26940786663433) (lf 6241820749) (lf 107213658325020) (lf 112158508154944))) (node (node (lf 7305658333200028598407) (lf 1564735) (lf 7852679253) (lf 8322285603)) (node (lf 88520417992845) (lf 13758980235) (lf 3522845) (lf 86865713807388)) (node (lf 10671579275) (lf 974931) (lf 3342691) (lf 900812289283145768)) (node (lf 129753781928076) (lf 1892581) (lf 13087014940) (lf 12349341779))) (node (node (lf 92919001325701) (lf 175926223028272) (lf 7986913385) (lf 819734300911386640)) (node (lf 46731190542357) (lf 100949364644900102929465358) (lf 3424567) (lf 113254932627484)) (node (lf 88521357598865) (lf 5973385241) (lf 3187075) (lf 918834384642506806)) (node (lf 11142328850567661928462) (lf 7047274535) (lf 107213658783784) (lf 747675606690611214))) (node (node (lf 1155085) (lf 8412634141899923931268) (lf 1711436586065690716) (lf 83567178907672)) (node (lf 3691241495) (lf 53331750395977) (lf 3408201) (lf 116554675683356)) (node (lf 1876133) (lf 1007691) (lf 79171280199696) (lf 116553870213178)) (node (lf 1466517) (lf 15638257833) (lf 112163272884282) (lf 114359947362352))))) (node (node (node (node (node (lf 1138821) (lf 134152767930484) (lf 1138821) (lf 1138821)) (lf 1515669) (lf 7315742795) (lf 10939531322)) (node (lf 42333143932933) (lf 6912794631) (lf 3162371) (lf 711652308303462424)) (node (lf 10671546515) (lf 114912858284177) (lf 3440975) (lf 756691605259616286)) (node (lf 6912663591) (lf 2056413) (lf 107212584730648) (lf 112156629106746))) (node (node (node (lf 1105927) (lf 104465953177648) (lf 1105927) (lf 1105927)) (lf 9076653869361651826838) (lf 1958095) (lf 10939760704)) (node (lf 87420906365063) (lf 110514274869385) (lf 3277077) (lf 83571205685272)) (node (lf 7969822186296669536392) (lf 102762089264516544363790356) (lf 3318163) (lf 900806793335734302)) (node (lf 10920940892388331929608) (lf 8389369885) (lf 4295254044) (lf 8322285632))) (node (node (lf 40133852209157) (lf 35738356211743) (lf 16443662549) (lf 79168729743376)) (node (lf 936828446616682632) (lf 59928820162573) (lf 3490079) (lf 92362869375004)) (node (lf 10551960965571011592206) (lf 974871) (lf 3285391) (lf 92367298707496)) (node (lf 4228259879) (lf 1990851) (lf 107212987432990) (lf 855775194236043302))) (node (node (lf 7379382255801213173892) (lf 581699) (lf 206716105719896) (lf 79169132642320)) (node (lf 10182981046451145187332) (lf 936862535504150670) (lf 3506491) (lf 112155286831132)) (node (lf 319523) (lf 5973286937) (lf 3506557) (lf 900819987475267638)) (node (lf 1466419) (lf 16040911015) (lf 927848737836482614) (lf 1098979473678565390)))) (node (node (node (node (lf 1597579) (lf 855774093315014692) (lf 1597579) (lf 1597579)) (lf 1499191) (lf 15772246187) (lf 109964249595968)) (node (lf 13758505101) (lf 13893165191) (lf 3293443) (lf 756688304577249304)) (node (lf 12282159239) (lf 14027399313) (lf 3391829) (lf 7822239229252087496734)) (node (lf 819747502366670982) (lf 2056395) (lf 918817891967852568) (lf 8322285626))) (node (node (node (lf 4764852231) (lf 1098982770468175920) (lf 4764852231) (lf 4764852231)) (lf 101717107875993) (lf 1941713) (lf 112163273048140)) (node (lf 1187857) (lf 8560226109437932765320) (lf 3408153) (lf 954846689523925016)) (node (lf 2080612379) (lf 9003002018649834406036) (lf 3490145) (lf 954849990743326750)) (node (lf 1044936279962468488) (lf 778271) (lf 109964249595932) (lf 112158508318796))) (node (node (lf 40134926082057) (lf 4228341791) (lf 974963) (lf 79173158928400)) (node (lf 1543675923) (lf 8117504253868195217548) (lf 3457321) (lf 100059450884124)) (node (lf 86441664369572064459407374) (lf 1777815) (lf 3375481) (lf 92367298756648)) (node (lf 7449485327) (lf 7852630117) (lf 107212987695134) (lf 7674485120582419595272))) (node (node (lf 5033271307) (lf 1663171) (lf 8389615723) (lf 954842291477413904)) (node (lf 1237015) (lf 1712209) (lf 3440961) (lf 8322023452)) (node (lf 1368227) (lf 14564270233) (lf 13086752803) (lf 927841585239539766)) (node (lf 11289920813158002606098) (lf 7047274569) (lf 107214598307894) (lf 855785094202769428)))) (node (node (node (node (lf 1409359877) (lf 101166210220070) (lf 1409359877) (lf 1409359877)) (lf 11437512780695877238806) (lf 1639370194860933196) (lf 116559171977280)) (node (lf 2080514063) (lf 57729796874311) (lf 3490055) (lf 7822239225953552613400)) (node (lf 1261056275853262856) (lf 679955) (lf 3359063) (lf 954849988058759198)) (node (lf 1384489) (lf 6510321741) (lf 83569326710808) (lf 109959484866624))) (node (node (lf 13355835527) (lf 11585104751532957843482) (lf 9224480056519836713138) (lf 116554675683363)) (node (lf 44533509398537) (lf 1663051) (lf 3391773) (lf 954846692208443416)) (node (lf 2080595979) (lf 974937) (lf 3228003) (lf 819747497601056808)) (node (lf 7181131819) (lf 1585320401457348688) (lf 116561319460892) (lf 747675609039421454))) (node (node (lf 110511187370119) (lf 175926223028272) (lf 16577880247) (lf 711647914283483152)) (node (lf 15944596496403) (lf 8707854109071898083468) (lf 3326259) (lf 100062001020956)) (node (lf 855771900802187406) (lf 6510288981) (lf 3473785) (lf 100062001053750)) (node (lf 7449436175) (lf 15369543845) (lf 92369916002344) (lf 1044936277747367944))) (node (node (lf 11476885643) (lf 117111747322053) (lf 2056427) (lf 79173159485456)) (node (lf 3691192343) (lf 53331750412361) (lf 3547567) (lf 112156629106716)) (node (lf 1315106069256880132) (lf 761883) (lf 107212047859728) (lf 109955995140154)) (node (lf 1515699) (lf 7047028777) (lf 4496818234) (lf 93469226172458)))) (node (node (node (node (lf 4630683653) (lf 1044936279760633894) (lf 4630683653) (lf 4630683653)) (lf 7010591510958326464662) (lf 1957999) (lf 10939531328)) (node (lf 2080497671) (lf 99135164195684672269221896) (lf 3375377) (lf 918817891968040984)) (node (lf 119307817394313) (lf 1728659) (lf 3391835) (lf 918821190502973470)) (node (lf 57727649128487) (lf 8389369941) (lf 100066497314844) (lf 113256140750912))) (node (node (lf 1122313) (lf 35738356244535) (lf 8389566565) (lf 8322285635)) (node (lf 88520417992841) (lf 13893197963) (lf 3359007) (lf 900806791724777500)) (node (lf 10478164980977407000588) (lf 679959) (lf 3260777) (lf 918826688061063208)) (node (lf 3288686631) (lf 1925349) (lf 10939760668) (lf 104464342736958))) (node (node (lf 92919001391241) (lf 175926223028272) (lf 1693418338862825560) (lf 819734301314039824)) (node (lf 46731190509573) (lf 100949364644900102929432590) (lf 3506487) (lf 116553870163996)) (node (lf 10805821592) (lf 6510288969) (lf 3375485) (lf 954863182198341686)) (node (lf 4362477609) (lf 16577798375) (lf 100066497347638) (lf 828753600431046670))) (node (node (lf 15944059559947) (lf 8412670170696942895236) (lf 1711436585663037532) (lf 954846689523630104)) (node (lf 3691175943) (lf 53331750395921) (lf 3424585) (lf 116556554731548)) (node (lf 1368103) (lf 614427) (lf 107212048171024) (lf 6442975290)) (node (lf 2007219) (lf 15638241481) (lf 113262784528442) (lf 104465953980478))))) (node (node (node (node (node (lf 1597573) (lf 1098982773421408318) (lf 1597573) (lf 1597573)) (lf 2007225) (lf 7315742763) (lf 6442999866)) (node (lf 9887797105876965343236) (lf 13893181639) (lf 3227907) (lf 7822131139562495524888)) (node (lf 12282159251) (lf 14027448465) (lf 3457359) (lf 756691607138664478)) (node (lf 6912532487) (lf 1810587) (lf 83567178965016) (lf 954876376337989690))) (node (node (node (lf 1006706695) (lf 127555697705008) (lf 1006706695) (lf 1006706695)) (lf 9076653868811560468630) (lf 1958121) (lf 8322048064)) (node (lf 113810124972175) (lf 128106595131529) (lf 3293461) (lf 900803493190172696)) (node (lf 7969822190145161576584) (lf 102762974726248130400632852) (lf 3375457) (lf 900806795214782494)) (node (lf 828755251310133384) (lf 14832804045) (lf 10939269148) (lf 954873078608461896))) (node (node (lf 22541666230281) (lf 4362592287) (lf 16443547861) (lf 79169132396560)) (node (lf 936836693155233932) (lf 59928551661581) (lf 3522847) (lf 92363272028188)) (node (lf 10551960982613777399830) (lf 103367511432038938879508502) (lf 3482023) (lf 918826688061112360)) (node (lf 3288653839) (lf 8929278100447367282850) (lf 86867861331998) (lf 1071947978161938470))) (node (node (lf 7379454317793297612932) (lf 614467) (lf 206715971502168) (lf 954842291477364752)) (node (lf 10268876947) (lf 1071971074416656526) (lf 3522875) (lf 113254932676636)) (node (lf 352291) (lf 729113) (lf 3539325) (lf 7822338321638029361206)) (node (lf 32439284424723) (lf 16577781927) (lf 954870335600754742) (lf 7674728318260832927758)))) (node (node (node (node (lf 1597587) (lf 855785095276511268) (lf 1597587) (lf 1597587)) (lf 11437260579116744491030) (lf 9224444023324234301610) (lf 112163272884288)) (node (lf 918813498284261508) (lf 8486430125394151096454) (lf 3318163) (lf 756688306724732952)) (node (lf 1253401) (lf 941365585509941392) (lf 3424597) (lf 819742000042917918)) (node (lf 1035927981128999074) (lf 1663131) (lf 927848735823216664) (lf 918844280247222336))) (node (node (node (lf 79187223900077411688054791) (lf 1098982775032021054) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12416524441) (lf 1908945) (lf 954876383787122766)) (node (lf 9346855575561) (lf 8560262138234951729288) (lf 3424537) (lf 83569326686232)) (node (lf 1946378251) (lf 9002984002601856041108) (lf 3514795) (lf 86869740879902)) (node (lf 1044936279962452104) (lf 12986944728738600517712) (lf 112163272884252) (lf 954876377143345230))) (node (node (lf 79790579942186610048679940) (lf 4228309023) (lf 974951) (lf 711647909854298128)) (node (lf 3422724115) (lf 8707800064226900869260) (lf 3359023) (lf 100059853537308)) (node (lf 105014166282383) (lf 1630359) (lf 3408249) (lf 92367299018792)) (node (lf 7449436199) (lf 7315693637) (lf 89620801880094) (lf 1044923083607834632))) (node (node (lf 9597722763) (lf 1613893) (lf 8389615675) (lf 79171280175120)) (node (lf 1677910035) (lf 44535523156041) (lf 3473729) (lf 109957605818396)) (node (lf 1400995) (lf 761939) (lf 878285499884830736) (lf 927841587118587958)) (node (lf 11289920815357025861650) (lf 7047274537) (lf 107214598537270) (lf 91270202916902)))) (node (node (node (node (lf 1409392645) (lf 855775192826642470) (lf 1409392645) (lf 1409392645)) (lf 11437512784544503480342) (lf 1941739) (lf 116553870237760)) (node (lf 43432789811215) (lf 57729259986953) (lf 3178761) (lf 819738701508034584)) (node (lf 1261056275853246472) (lf 1745107) (lf 3408215) (lf 86867861520414)) (node (lf 26940786663461) (lf 8389402717) (lf 107212585041944) (lf 954875276826345536))) (node (node (lf 11208417415) (lf 11585104749883086422042) (lf 2007157) (lf 116554675683395)) (node (lf 10035389090457605750796) (lf 5302231115) (lf 3440925) (lf 83571205996568)) (node (lf 3959676955) (lf 729111) (lf 3260771) (lf 819747499480105000)) (node (lf 15771984011) (lf 1585320401457315920) (lf 6442737692) (lf 91270203203622))) (node (node (lf 84122371432581) (lf 175926223028272) (lf 2023655) (lf 756683906128085008)) (node (lf 46731190509587) (lf 100949364644900102929465414) (lf 3359031) (lf 100063880069148)) (node (lf 855771900802154638) (lf 5973385289) (lf 3506553) (lf 100063880101942)) (node (lf 7449403407) (lf 1892455) (lf 107213658521640) (lf 936825693676109836))) (node (node (lf 13624500363) (lf 125907840344261) (lf 1711436586065756268) (lf 819738698689249304)) (node (lf 2080563219) (lf 44535523123217) (lf 3178821) (lf 112158508154908)) (node (lf 1384613) (lf 680011) (lf 107212047908880) (lf 112155286831162)) (node (lf 12416606357) (lf 13282128667113555558440) (lf 13086752826) (lf 101166479573034)))) (node (node (node (node (lf 13221568645) (lf 1071957877524906022) (lf 13221568645) (lf 13221568645)) (lf 9076653869361651925158) (lf 7449960527) (lf 6442999872)) (node (lf 5301854223) (lf 99135754527523827993837576) (lf 3457297) (lf 927825091356999704)) (node (lf 6789122479188201341064) (lf 1744981) (lf 3440987) (lf 954849988058808350)) (node (lf 57727112241161) (lf 6241820701) (lf 107214597963804) (lf 113258019799104))) (node (node (lf 40133315338247) (lf 4362592315) (lf 8389566549) (lf 13087244384)) (node (lf 114909770817679) (lf 15772246155) (lf 3408159) (lf 954849988058529820)) (node (lf 1279072873654468628) (lf 974943) (lf 3178861) (lf 927833887450021928)) (node (lf 4228259883) (lf 1876163) (lf 13087244316) (lf 116011228725310))) (node (node (lf 110511187435657) (lf 21475369008) (lf 206716105818216) (lf 7822239221555506102288)) (node (lf 10182728842672787832836) (lf 131405666967751) (lf 3359035) (lf 6442926108)) (node (lf 10805821584) (lf 794713) (lf 3391869) (lf 100062001102902)) (node (lf 3288670225) (lf 15638257863) (lf 107214597996598) (lf 765690005200125966))) (node (node (lf 42333143932939) (lf 1630279) (lf 2023615) (lf 83569326391320)) (node (lf 10671562903) (lf 53331750363153) (lf 3490121) (lf 8322285596)) (node (lf 3691323431) (lf 1007643) (lf 107212584484888) (lf 8322023482)) (node (lf 12013838485) (lf 15638241449) (lf 116559171977274) (lf 114361558630480))))))
set_option maxRecDepth 524288 in
private def p16470 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe0228cc5210701145e28d8380892b14741c043478a320d1a248c517068d00be24a802e80031244000448b89160002243c487000122de07d8147875a051a445c36107630ea41d8427586d20e9c13a483981fe054a2a1c4511075124e1d68838886b0db4498440982da150a18ec16d09250a260b6828882df05bc204427d84d209f218dc31b0869034618e80d0832705b40c9419182da06420c7c16d031d06360b6818c86630c5c198432b862e0caa197c317065d09ee134827a851f09ac14741b982de06e2229c45311150ebe1b083a9022a22dc1d7495581ea085a4a9c4e1097d254613788d588220b3a444c3a5114514b62818564895f0ea4444852d0a5614bc2a98557095e24ca45ec3a91179118e46a8462929f0284052801092670d9c02683f5126512f62b484bd106925361c084f90ad2146a1d9c3a90765252e096883492930c3402f8121069e0ac24a3c45108c12516237887e89630d9c02683f5022a12c4232455f8ac2157c23c49438a9e11724a0c22b01d623ba49fc3ad01e2051a49ec39f01b6228a49dc2f5124924e611f825a926f034c19444fd8aa613f249ac8b7022112ee27a84ba9233114448c493392520452498c0ff02b6017c090492f88a211923f7c17f0fdd0c961888324925b0e7c06d888291d30eb4474492b875a097427484ed0ad2154c25e8551028e24a61a28464924f21d4275492585020a8247ac117093922061d188f48a4b0e7c440448d800214942464923873204b445dc3ad11752486078811290f30eb4225834510f2088248fc047022912d62948561096a050248ec8e30241246e03d813c906b0eb441a4287850e22ba288c2ab069e0482281c52f0a21128627a84a0822f15a42814111822e0cdc088491981ea242e0bf890b042e135c2744917916a13b248ac337066a085a13ac31704e9244e04182f3016d218e18b886292230fd41b1804b05020bdc150490f8a622436279825e92170774121825490330ea444788c68fb7204c3ed81d5103123461d488d091970d6c46549098752231c296852f09e2241e0ee825e920b05fc10b48d191a2231a481c1dd04b9240606d813e91ff03c447ec24711670eb445948fb845621aa196c3170659087e10f855e90db0904078825910da1432455c3ad03c20254455825a91f3221c27548f791aa118247ac083027923ce296852f09e2237a10fc5610a9d087610e8351043d23c625c852f0ac92306460845c91df040c476c36b024523ae188843f064d22761d28367087e2272474c4c5028d239e0f0825e91cb0ea446d88c691c7034c09f48e186d622b246fc23f04b12376041814091b714b429784f111b3091c12c48d780be215246ac8510a9d014602b8051002121fe1d4835f072e21fa26cc21304661364270c56109c1135e2b484d691a7153c23045158ad214541a348d1911a0972279c4f509e5141e2a38506919f0ea4463852d0a5e13c4466c24304b1232e06d8112906b093c41a48c985720b8a463c35f07320eca462c23d04b10cb6075832c91870c1c17448c186820a8245fc35d05fe0ec245ec3991111227e27484f10ad214bc25e852d113e051a45dc88901e214c40a384c789ea131a26dc55309b522e61cc83611112044c45bc52b116b154c25748b390de051a458c4e909e215a429784bd0a5a051c1ba83b2915f10941714895875204dc1d885270ad203c41268894912f225c25e447388ea11cc1e3488b863611cc21a44c5898a222c12d48ad862e0e9c1964329862e0cb213ac275065122ae278887b029122a603d8140914f050403d80c0914b14bc29648a3826204fa256c8750959228609680f110d2051a44fc3370765227606d88818622220244dc46f08f122662108423078d225e2b48526912b12f40a34893827602840a8488386b60c444414891906e223e12c888d8a5a222e29784f091130d841d948878ac2157a286c3ad048204dc0a344fb8a1a158427d450f8aa6143a442c31106aa0c9c429883691070c9c089850d0ac212b2440c3270a1e154c25b813e90ff11e41d9884d909a157a43ec103024521ee29784c490f308ec0a34877909e04fa43ac561096921ce296852f0aad21c6122883f10df0964436c4bd0ad213a2435c10308b20882434c13f10cf12f42b484b290cb04ec0a94863874e09d419543e986ce04521f3c3e907ce0d4a258c5570a5e12c2264c4d10991150e1f0854290c312942a284ca8a930da41a94417882e0f1a2a1c03303251216242800089a3156c268453f80720d4a29dc5450a91124e019819087c7124c2a142e18772124c29d403584d600d417083e3051d0436086822483d7033c0f5402184d200841ea827a894f09a401083d504f9123e07082d5891e129a167c2d507060b3a24dc525093514d629f84148913122429a83b890bf127442ec5690979216e12e85510aa613b242cc84102b20ace09d801085130a241458192855b0acc1a482ac90af0db4092485586da049a429c52910a315842864079827601e2427c4b5109b1584294484b856e0b2a175c2bd05d5212620082b0908f08bc0758124908b0a1c1744409881206e2421c4bd0ad212aa094c1310465047e094834d023d2106082813902b120fe1d6812d107120f603182ae90770d9c2304839848a20d241bc3a906aa0e4c1d9483581f6051a419c39505fa0b2a1d7c361075d) (q (ReplayFast.packedGroup 6 0x135c10b416782ce05a411c418d831a063c01b83e680ef01dc0dc428b851615224f4c0530312069a4f3c35911d5277e1a6834b044616d44ef41a9812e0b62018c1a9006206ba4f2c34b090525e61d689788f4f0d641b187a693c716d402849e185e2115a173c30705cd277e0c4801090a70bec1388853076100c6018819293bb0fd4151421f843e0cd24edc1371155276647c825a898b025412384c50295275e24882d893ab04dc12088e89087090407889b910860fa2239c36708c90fee1fd83ff08e527261148177034d270e135831906a5048e1a581228b6b05c40b682228b3f017c4e489c28b3b16cc2da801088cf167c2ce8010820f041c14d445f81d6274a19ac45f066a119a4bcc13712f1049e081805d045a049a4e9c22f12c927461d0827111ed23761d188dc939f0d9c48f495786ba255a455c2471155234e1aa88d292df0d9c497494986ce252215ec39912dd01e615e807892bf042c4af49cd83ca08dc0d881f90375272e26281488a930c5c2a449b5856e26d24e4c3c1077e26fc20149c784d20dac075832a938b024401e80c0937f0c344df49c384d209ac1b682ae93830d140a3483d86da09a41358401107926f622c89bc937f09a4135805f06da0aaa25ac30704da09ac4574211872612d410849bd82060d4a23ec10b0449028e05182bd05c911de23b837308f926ee1da8897029107be21981ee937304dc49f49b78406088210cc21b0432082a264c4c902c5260e019818c815f00c40c8404f87c20642013c0af004e013a13dc07302dd08461aa898284030804110420f87ca0c72010c211068a083a00fc02104f6007c0d749b585020bd416c4079815201e2153c2a707a2007c13e499b86ba0bd41d8438f86ba0e3a4b5c35d04e5253e019826491070ccc1a183b1112e051a431c399111e0eca424c01f07a20a9c13d484190ea220a3f9c24902fe1fca28ec3e512d5115e1ca83b084cb064c22b83e50905038e00a893f02960de409681350266009c1a380e304ca15a20b2c16502d208521d7c3ed02250e3e1cb83b086ef0ddc16c40b381660b621a7c30d10910a36420834f02b221641c7828d05c90d3e1a7810905ca0af400842e985d20b9c1a7838f02b10c561b4886285670fac2324105820a253c082815702aa042415942d580b2014c008406f80de02aa14bc3610765044e17d839706c20ea41d78113002a0a5c02182990a2a0ddc18a82cb0592104c28e82d5133526ce09684bd106d21ce2a18873117926c6078854692a7075c10b42ad80c20ab209cc9530465041609c810502a526be0be8216935b0c3406548b1827222c24d5c529117926a617882b705b523de21f88f6934f04b449f49a586ce01244a448f791ee0c8a4d1c42501550ab6200830d05590f7e1af835906ce1aca1eec3df07ba0d4a4d0c0f50225267e2308873076126761b38521116a11941a2811292bb0d6421f839d12b9266e071807f0919266609883a50281265e12280fb0a8b151412c499589aa0f8c20a48c9884a23222a3c0db0a8d264e21f846093230f840c9498f887e11e24c6c30b0189262e4428887097d0d6e06d835a897b12f42934989886e14842a1498786020b9a4c2c56110e620da4c1c3930761260609b897f849a05224bec137049a24fa4bdc12d028d0a3e147835288c7118c191497988de145a4bbc52108c925d604a814892e70c8415144e78466139c2b34971914a0eca4b7c12d027d25b615b851682470d4409142d785020b5a45fc39306aa0bec13888be87a709f41e982d092d700cc0c9496987ea24ba4b3c09905b114d628f8534880b101428b48c180960fd44604551812215424b2c05d023d258e1a4834f024925860768144916f092c09b88b689f703c409684fa92bf09440a9495d91ee0c9a4acc10b08b20944110436586ca10dc198826f12b20a724adc45904a2120a27dc0950289124628384c288ab0d14230431b88aa07cc18d429385261172158c31105620ab413f826f09222144191410789f60c8a068c10701a125661a18114926f10dc49b495784e2234a4a4c0f5022924c6208843091a70e4c21f883710a7214c19148c787320ecc096852710ba051245fc32510a2220e29483b081a307c4068435b86b610fc1ce8327110621441a288d291730df416c48b1820a0342450c48d0a39227e14b8514912b22d429083671252232a442c3a51135211e05e805910b104360c4810c8ad312142514561887e150a2adc52704e50b5e15b82d68aa70e64445455185720b922a5c43701a60cba2a3c3a9117115161d488b08a730eb445045378752227a299c36d129114be1b0889486070e4c442428786060a1a291c3a9117d13d61d488c683d705a40f543b786d6211a0a4c3ad029109ce1d483b683db05a40f641ef82d207ba0bac26304e5058e0b1817485b30eac16c432786220c9a191c31106450ed61d483b4829b0eb40a64145875a05120a5c3ad02950b761d582dc85af0eac16b42db87560b6a0b9c16302e5139e27a84e68a3314bc28c402f8a5e00ba25cc52f097113fe29784fe890f152c243449f8a8e127a266c54709990d1e2a983468a43154c2a844958ac21252280c5610a01145e2b4851689bf15a426f44cf8ad2133a252c5450949147e2ad851e890b156c24243b98a6e0ee228fc5330771147629c83b88703148c1c0451b8a3e) (ReplayFast.packedGroup 6 0x47c09189e28a77229450e4525887e2512286c3971175137615a82d0898b1d6445b8774875f25bc21c843d075d124e1ac899288870d8c4b443f784b6249c0a040b1816205021e9c3d305990a560d781a7020226420e3c05b01d2047a071c3eb0669007607181c7003a1dcc438801d0dfd071e00e80e30f1a090409b886d04b21adc274822b10ba1ff40a48481100607343fc40e381c60d7c0e3852504820d7c00e83ad0926114407d88b709ba285c4ea84c110ba10cc29084db0a4e119410b883704e60ecc1e5819d07b6110c1b7853b068e14f414a83f68927007436b41c7898a13d4293885d025a091c0a48091107e071c00e88d103ba027c04a87370ede198c183805d0191071e00e81c709ea149c42e883f0a1a1a620e3c24710de0d7c00e8493003a149c29884d709e6071c36b449387660dd449f84930d31038e071854509ea14c4279852710ba04b41158247029209743fe8481039a200a2a2c22b12820074370813704821ff424088030dfa0e4c41b85370a4e097442e8a1481c7038c1af801d0a1a1a94292c24110c5131600e86e081bf037c0a440e386be0074071801d10da1a02071c6a501e2091c2a240cd873a00b621f889a803b00b42b380cd003a04b443880e301a603ac3b88359087e1492071c567005a0074438812d01c61dc41ac843f098a118446c8558898b0d1447e40e3819a159c016801d10e204b426280e30e6a117c4558660898b10dc12389f104b1038e066836b0ace00b400e8871025a0ca41c18247115607744e586610122027c173876c803b00b42b380cd021e1b5400e86fb019a159c01686d508a203ec071845f098a192a071c6d50d9203ec122890a805b03344a085670b6e0e9407180d3142612dc016850f13ce1e2a071c3a5025a08ac4a0810f0fd2038c11d88b304b203dc07c84e909d613b442e88750a4205240a0845500d2005c21f80e10c6e18d42b440e38456250447d87fd03fa038c4f545b7819a25042b386fb073a10fc47c86de891f033c247458d87da2282071c43f1009033606680e3025a21c42b388ff0d2d159e1af85668a1b091c49140e3819a038c33f80f106ce1b542db8451048a211449083e901e222cc1ba89ec81c7038c1af8a110a6213cc29384d710ba03340e3867681c703341af8a110a56149c42e84d701c603c445a8115007a091c321814b0122027c06483070da1038e1af80f1116a045449083ad08a209144c280e2819b0334286858d06ce03c4508852b116a045401e852710ba21b412384c502961914048809f01920c1c36d458d90da1b7a2b3c8db142114364ff80cc89a30e9443a8887028211ec16182c50f821252066c679025a0e940668359087e143450888d3128a14a413784d110ea221c0a0847700f6104445582cf06161902286c43f025a1a8c4d68566819b04b4066835f1422149c298885d09be13cc2868a07074a04b41af8a110a5221d40a0807b0a4e217412388ab02921904048830b018d14361af8a110a4e217429484d1048211bc2c644d1874a04b41af8a110a5221d40a0807b0a4e217434e80830c82091c0a48091013e031c183869e819b0e94096820d0d4626b4237802d0282284c00b80cd01c2128c268850c89cb1464272450d825a11bc0168a13019a0e944fe88f909d210e426f81ed0465033606680cf0a1925464a8847681c7059407146798cfe0d7c50885270a62217426f84f3141219e2506c0d31339098e2938529110e2832016c87509d612cc26f885d025a281a00ec43f073a0d6418883ad08a2091407d894711ee25742a68263003a217426b85150926052c0b2802c90fb08ac43e448f891e134a2c6c88710ea0eb409683a50282284c0a3814908f601a400b833d01ee03e424a80e104ce0b0c251858d09092816285885d10f1235643a8887028211dc03d88d48c871314321456788de22142ae856710ba137c2798a04943f11a423d42d785de0b5a286c1390a1928761af8a10942704b45094a1b873a279a50cc39d113528560e6814893b30e5c50885270a6e217426f8a0490f711bc4ec847889bb114407d821309ba229443d8a14942f251c2a6855710ba229450ac49306ea0eca509c3a5027d28461cb83b2933f0d7c4cf4a0f8a420cd2486c90d0ab1115619b845493e327c44594a0d8742145c161847a92ef0d144bb437b848e0522164c3a108f60dec1644a0b91e2050213cc279002127c6276833713e122ae09688aa941304dc503c24108de28160a4825b1407070411a4a01825a091c0a349ff825a23fa46cc4f311b127f6120825893f7078c12e41c788a2091407d81c6932f0d7c4cb49f984e227e242fc2b710bd24ae1fa892a93f30d641cd8322854b040c22c822b0a920a9442b49f7820608b409249f5813e0b624f9c10300c608b442b4965845a2592231c35908c523e6120889b11f20962425c2f3109527c6290845493df0d14286485f85e60b6209ac0f1098904ce42e897c81bf217c05b402d805a04cc09a848b094a037a4f4c22902ee27a24f6c0f106ce0eb412c88b309d213ac276837f10ba221c4c780e2908b091425588b510ba135c27681c78296085c0e3825c898b07842624305860a2112173c42505cd27ae3d082410f1526b635782410d45139e123824d0ef90ef61de8419037206ea204c4e7113508e60d38409035d063e02f89ac82d3))) (q (ReplayFast.packedGroup 6 0x7fc36c8359087e0e7415884bf0a9e14a422e899b0dce0ae40a641ff84560c2c2d583eb07ea1b1c02e81c713a6049c06581af01ce02240ff89de829b0d141738137012209340a642b188de0e742af42978526151c00e80c306b210fc1ce805f06da0a5c36781030242034c475850f0ac60ac214bc43f09a10a4e06181330496007433d812d06160d6421f839d0d5e2844131c8d30a5209bc46a40c3803a04cc14982630dd204b43d0839706be28442948875115214ac290852710ba0c2c14b8791075e1d7407d8443028a1d24048805d01850ebe1498263003a04cc3d086e906be2844096829704561e841af8a110a52221c43a852709be1dec4a2843706161ba43d0839711521dec237888908f6034c208811f059e015c13e83d50673273410542978a5221d41b683810671098e00e813312820ebc14b84bb06c60e9c1b5845f01d60ca425e874b0ebe12542288262897b10dc1b1812d003a2844293852b10ba283c1fa88350e6512ee09687590f260d7c25e8a10852f250400e85470d9e11441af845f052e098c36343af81d60c52158c89b0db10a4e125801d0d5a0074125867b025a1abc14986a706c62844293885d0b5204cc00e824b0cf61abc14986a706c628442948875056215643578437070222b2158c01d04961abc2ac834902660c2c00e824b0cf604b4357839705261a9c1b18a110a5221d4454852b09fa1484293885d086e0ebc15883f50d1a08a43ff82f511921aaa158c30b049600743538363056209bc18586a7007a0a7c1a18544875f0e9c1c083308563030c048892902890a4e099824b003a0c5406986af0cf60d7c508852910ea0af2131c54d09ae130a0c7c5d5002104ce099801d04c61e841ac843f0622151c1d2879904961abc1d6818f0ebe03ec2288293061a017c1b682b107d61174231854d04de145413f82aa852711443d083590f3227443c9418f86b2151c1d2812d003a092c357810305261e4c02f836d0242034c4758513031e12ec48d429386b210fc2a383a5003a09c4191850f0ac622143be426386be04cc00e83ad098a098c26e86e50eb61e5c07d8451062210fc4698a110a4e14ac1d785150a420a4c3c744dd86be137450884e7075f14a442888750a4e2174096839706be017c1b683af06720244069814511d603ec3ae44e786be28442958521072e139c21f8853128e1d62273c35f1422149c42e812d106a1d7226ec6e90b4a1b3c21f805f09a311442884263898a04cc00e82630f2e10fc4a2877684c70074081822b11ae169413189450ef6255c3ba426386be2844115801d087e1eec131877a898b04cc125801d0d5a10fc2ac44c381f6093c4824495888624bc3c983eb0a650e0606982bc867314a443a852710ba0e94096805f075e0484048896082670e04096801d075a04cc22f894106721e643be874b0ebe11bc45b84bf09821344290830d08861e4a19cc12d06be2844293885d106a0d7c508852b09fa1484294888710ea149c42e83a5025a0eb43ad87330ea211bc131899909a211ec19c833b0f720bb418682c708ca068c14e84c48267092c00e86a90d5e1a6c1af813314221eec1314381849600742a3867b06be2844295852106be0a5e22f894101d61b1c367892f08860fac29986e28497007412582970f49092e125830b0c8604b424a829706ce03c400e875f106a0e9425f84c110ea22d445486790229092e3218495052e00743cc875f074a04b41d6877d08de19dc45b824b061a0c1c25f84c3098e1e4c3ce84e10a0e0adc16b82350702070c3dc44958a360a5c00e8643025a1df444e87a1074e11bc18583a5075a139c3a582290f76198c25f808d0836137424a44e78efa139c29c89b901a6130418a8521116a24cc3c94679807a032a28dc297003a1e6400e82970c861df423783a5025a0d9c07883ad0cee0bb418683070f261e7415b82810cf21d2c11487bb085e25e428d88010aba0d1c22d88848cf30d9c25883f5009a0cec4a689248cef11bc09683ad09a212fc331c4e71371190e14b8547803a1baa14bc01d052e151c49185b7849a1dfa2b3c8350ec10a5e14b8547803a1bb41b38a110a4e217400e897d0db10ebe18688a9018504ce1af8133142214a409683af003a0eb42a386a90d3611bc18684d08a8f04cc14bc35f142214ac45a852910ea149c42e8397052d14f621b832e84c714a443a812d075a11bc1318998852f04b445485668267007436c8397003a19ec14b81330a4d0ebe1cb835f003a14f42db8a110a4e14a429585010a4222d4321866301e212bc2a387490f2e184c30b82290eba11441d788728cc71aa44ab86ac8c871a9c4d887908b6f1b942d2c6e912ae1b8a2acc9450d3515160a28091018d14f618f835f003a151429e85590b4a284429588b50a4e217409685670b5320d434945a586be28442948875025a0e5c4544559872e1b942d485a50cf61b3c17d80f1052e114429385290a56267c2808521116a0eba29ec39706be08a429e82fb0762149c294852b10ba21d429084fd116a156409688a9025a159c34683f508ca0d141a08145138a0a822b3c12d01e204544e281448ab31b1c257867a8a8b0e5c1af86e30d4e04b407888bd0a4e14a4295885d10ea22d40a28115012200f4453453d8d5212bc3a3451186da0e5c1af895d11ee267c069826f05da1442091c22b0206) (q (ReplayFast.packedGroup 6 0x171407f805d0a52221c31485ab110a10fc1db861884e70d7c139852710ba027c4c041c3817215dc2c7880b0c4209a4156860d05ea0b343078269055a183417a863304d20ab4306831f0ada098431485ab05ea0e3c294852b116a1404293846f07e20fb41b38131128a070c22d8439067a044a166c26904da0c2c2d586290aa6184429483a710ea0b3403d8998901702e42bb858f04d20ab4306862106ce202c17a828104d225ac294852b10ea221c27e829b0b5618a41cc888508de22244cc847b086e034c1638331074e183a405c60d101618822afc2510abd158623c8887128502e6310858f05f202e441e860d0c520e3c29488870b5609a4442852f8a4a10dc1ab8618817302b441a858f05f209a4135858b111614bc295803d009214843068401055e0da430c86290ac202e241ac3990b5514be2c5858f05f202b4445852b116a252405cc5e30b16003400580ab0a5e1714128810b02c2055a023c047013202e21aac35510a52046197861890170bd4319c6110b5518c629389e08c2318641c9813101b621dc2a945fd826e04c42cc44b9914a12e449e88370b7516c61b388c5122e26822c7c5fd0b62163c31883610c2218cc317c8f3142117960ae801c8b6316c431842b1892610fc158854e8b6318442d8831904d613d429884f30bfa23142f289bd06d618bc292863286af0dac1ab48058216270a400c35d1275105e20c84168fff03ac47647e9834e26440d747cd81ea11444b7889f12911eee0f089388f4f1e9c28e435781d60cba147c53f051d041e1ab827105de0a0408347b9825a0af443381468f4f213c46e478f81ea12b649e84ad1195037e04180de881f1084207477980ba057a0d0c81d034220522adc2b50ab51dbe01a81588e8f0d8407a891e83df033c0f7449b89ea14c427988e6810f126c043473789e6237a36dc8f111110b764af839112b50a4614082f705b90976148825c864b036c19246d186ce143a355c15d01110e8e1d1808310950d961b280d302211aa642e897a8d4f016c09246a5921e13d228cc46f062210fc28c856514311a761a0886713311a6602e8124843b091c4ba417182e205b410e4513856e144c16c46798f9a0a643f34063845e018c42a41db83be076a33bc935076519ce44788bc80e301c4047466d848e090c11f87088ccf040c07f82528a5b10fc442852d1435190e321866c825311bc094426384c6096a331c241111d192647984f48c8719cc32484f511e6199a2eac15f003916de44280d303ca10dc10545a98082228229dc0390321102620488c48a3706c40dd4457872e0d8413188c4881314ec27842f188de10220e1c2f108ae146c29341bd837a070c0e087f11006083c3ec43e187c20c722d2c0cf01c1159e21981ec8abf042c262839102b10f461e884028ab702441734559813e091c0a4888313ad155e080815b014a05422a8c3a3074a1eb22a6c35f118d0e8609689ba84f30e840418841133101ce03981b881a3034413c832e8a8f09944a7810902b10cb61b5832c83b705fc0ed454580d2021a299c80b10220674404428f87ce0a3a28ec39505fa0ed228dc3ab072a25b2289c8f51225143e11f8862898b11642414245848a03ec248c12d11d102d6120813706be210c49f84c510ba02d42ad440d916e225c50e437187320eca0a5c1370482052204bc14b0a4e025a180c35506010cce1af87a680ef103403b41a986c6230204bc09705f2143c139837506e20ccc0a484910351144617f896a8a1f0be41da814b0a4d141e1bf89c08297045c42e8097029605241a188b88977223413943fd845e12ea1fcc3fd07f1139e11481ae89bb091c48140b983be02e21fcc3f9078d13461438778898b03c44ea43d5884a0f52261c411143d015602a8856897b213423d430187260c8a15cc2b906020b4225dc06310ad125614e803d02490f5615c8986868304dc1a043af85720c044574341812a25fa193c2b9050d071e11781c68547114c44c429788a2130a149c24d0ea10a4627888a512d5092e125825884c725c4278424b916625dc27641ff8896120a0a2c8e3065104ce0b8816d044d048e44b84f4823f14dc12c40c984521472061c22903ba1d0a051c0f11401022600e80890f4a007404480a30ec2030c3d189b30dd9028e00e808904961ac406187a30f4a1bb441b852b09fa14a4428822b0206235c3ca80c90f36148443a852710ba04b41c983590c520c2c099832701a6274c43e811f0e9a0d2401e83f508ba0d0443c82a103e20bd409180a30f3d04ce18581030456235c3ca812d06b20af4069813313a60fd43a641338456034c190887d023e0d2401e82a3053e0bd41a1879f0aa20512064c359117e0bec13880d313a6047c3a6803d13b9030e00e80890f4a1bb41cc835f0766149c42e812d0ace022400e824b0d621bb41cc835f076614ac290852910ea149c42e812d06d6040c093874d01861e541fa8465068a16dc0a340c3873204b402f891c811304cc00e80c3011203241858359087e0e743be88850aca140c191826f035b02340a6c41b059d0326185812d087e0e741318836811304cc14985470186007414b86e3061616ac2d3843f073a0eb40a686cf01f611440ff83eb07ea1b1c02e822f13a6032c06481ad038e039c0448033002107fe1ac831108ba118c2a685570a2a229414883b0829b) (ReplayFast.packedGroup 6 0x1d8c45180d30869025e1cc823f10c609641ae84eb09e21d8c43a88a511460ed406982f9086a197a040c39f0102037409e404d82ee08bc0d34045813e0dea021c22f0d31002e1f5843f0669001e00580070b1e011404485f7028618240ae85a309ea149c42e883f0bbe0c6413589bd06da010a022c0070bee002c2c785750c120be402640438bf20bd41cc809f048e0e82005c00700161822006c45101ea1452005c09706be001c2c7826904d6002c2c2800d008600f402283b30a56036c21b80ef0c020da4157832f07d62832077c0070b0a163c006825d01b70d7c0038045076614ac290826b128e20ec22a85df0896042c2a48601125a168a022c3990b45010e2d1835f04d20e6427a86770a56034c06d8521116a18041f483690a7a1152006c5f90bee161400683eb0b460bd44b5852b116a148449985d306be09a4088803d0532010c41d89470896177c085822904a206bc10088308087168c1cc82f50b0a25ac294885106be044414c83250c0214ac45a85211266174c01e83eb04d210dc021833101a626842ef822902ee06ba021c45b07320bd44b5852910a20d7c14c83250c02010c02283f107da14ac45a88870a02149c08b856b04c20e9c30585fb08720b2415b89b50596044c209806901de2282006c5a305ea25ac295852104d2225419a899d0c0210dc069800d0661044617a896b0a5622d429084fd07d2044422a80db0c020d94006c3a70bf60adc0e1400b812e001c2d184f50a5614841cc80ff06be09a41e183c5001a0efc00581d508c2251c22585df138602e41b686010bf2214c2fd822b016611240dc80ab0fca20840e0882a83ab001c2d184f50a56148407f835f03aa119422589c306d6180412ec43f0c15075621b845b09ea14ac290826906ae1804249860a838714c42798527022e19cc12f81cb03920b6a0a4c5430a96268205ac43f08ed025e00385c080cf04b40a4405f80be215a032c35d05ae045c318404d848e025a023c2430ce500b61cc8900801f034c21b81d4800f0134023858f005a09cc0338007026213d41cc85290a6221d4279813f118a034c00780650bce26fc0e1400f84d20cbc21b89450bdd001e1af8007001e00340058467047a097405a857e84bb20f44df859b0ae20be425d89fa80cf019c2dd41e3873a0a82033c02d04d204c412e8067073e17b42cb823d107a26fc2ed857d03c60954275887511ba0504316807b06120532150c35908de10fc2b04067826217b42cb8639047a20f44df85db0afa078c12a84eb10ea2374033862c84bb09cc13482a10c7209742f642a1826212b444e80f50bdd09ce1b6836900ca16ec2f685970f1e18e2032c007001e003400580650afe119c05ac4570b7d019627a85290a6221d427988c50b0624f42f3402d84d2019413980b506d200b4150859103860ab4484858085431b44016c007001e0034005857f0b3a0e4c25c8565005a16fa05ac6490afe1164402815d0b3202d4044857084e716ec22c81310b2e09cc1b48639113a18fa139c80510da1732032c31904d6019212ec5b1118a034c2768989065d075636d8884839f06b432141c3863209ac27a85290a6221d4279893d118a06b42b780650ae506b627a808f8a6213cc3dd406586da26f2026c047009a16b4324862a809b011c03281ad00ca023c2c78047072a0adc17a804d0bfa15642cc404d86ba2784293811705ae10744da8091078600341e0800b0abe06e4026408f808e019404781ad86ba143a047c58f008e019404782f50ae208fc0f0825c811f0d74134850f016616ba032c26900ca18b404780b3861606b2047c58f008e15f404c808f09d2045c148841d0afa0f0c00683c1001606e405581e113b617342af81930fbe073c3ed408f8f7615f2033c3a7138d01962c7804705820bbc033857d061e023c0328299013209a4006800b01561f9a032c58f05820c3c177808f0afa09a4003800d001602cc03280ab013219e2059c2ef050202cc1b185050a1213f4279829d04e218e405c88c50bd902ce17782b70502259a047c57d05de0adc1b18281011e0a8427c811712cd023e17782810afa0adc1608007001a16ec047813101062374259811701661f5a05cc31904d60dac4de406785de0adc14080670b9a27d428484c7013e052a033c0b902b6165c03382ef056e0a0416b82d9083a02440e1855f0bd9070e228823d118a03d427484d712a502e603382ef056e0a0416b82d9078600340dc81d5039a1fd2033c7370a1101360c982ef056e0a0416b82cd05b1011e310835f0b1e01342bb82f90172175c41a83b10a62128403380470b15019e02685770172175c2c7862106be0be441a83b10a5613f4488860d0a4214a4134831904d60db44de85e3125e251c1f582a90612183c2d584370a0221d4134813111020e8c06983211021013631080b90b1e09a41e083bf038609cc201804d0c5214bc4a2404d8bae18341fa80070016162c033815d009a1f3a139c1c30b8a167c35541c3838618342cf830d0b1618341af826904d618a41cb85250c320da4155803d128a152c33b41c38bae0bd41fa8629071e14a429588870a4213f422188010bc601342c585ab02b62504442843f0c3102e62c780b90aee070c2c582730c410b360eb81cd03aa204a139c269055a183417a835f04e620d41d8427384d20ab430682f504e6)))) (q (q (ReplayFast.packedGroup 6 0xe601c895b0abe0e241f3831c8073094407f83e5041e06440ac8039071626f2017c0fd0306024c01f8283005d02162ae885d09be280c0334077825216dc444404780ee021404b8687048e04b40ae86b30112011c321809503c20bf406f409780ee057404281350e560d9c287871480ef021403b86a1047e1acc04b82d909e901de04280770c86078412f84e909d613c426f8875110e229427a878b0f66049c098823f111222141d2846f11ba068a03bc0770f16011c27a86730a4e14c411d811709e6097c0e481cb13521e1c2128307014e0ba203bc367039e01dc085825108b208fc098850f04b21ecc27484eb074a11bc26f8875110e046c11a823308f601ec0d881e50822088410181ba839f0ab409341a3834611ea042c6ad010a1e840ae82f0810b1e8402386ad0ef604c41cc83a906ce185c30987a3128a28742378439087a149c294852b09ae137c43a88870a4222d44cc888908f601ec161808500fe03542088413139a145c19e833b039e1d74085825108b208841148465022a1d241f785a8839f092410b8183030a22820d6c09907560d9c4d282f7050212ac08b83770019068e06a830e824f18d431b878b00521eca04bc6b3012e1a8201dc15b024e0d244b2822d00ba040c44981c701ce04144ef80110436029401d411b82620502014c45101ea0e94098846f118a08f42d884d909d213ac27680d901aa07a426b84df10ea221c29088b5042e08d44cc888508f625bc4a4802900d610f420382ca80ef1d4c03b87708197068c497405783e20b52023c26b008e031c02b408f88220a9202bc5b30dd2032c08d835f035a094437e80570c86023c50841ad86be1ba437e86bf026e090423789d882371ba433e83610c5e1bf2065c6e90da6102437e4057827a015a063c047019609ac10981ad018e073a065c26b008e084c153841b0f4628742948875133201ec18440c7861602340ad81d50196046c06342a7808e01dc1568047042601dc087813107321e8c23784f5128a149c294843d09be21d44438889028211ec00b824904f308d4119840705921692063c41b061602cc0ad8435018d075620d80ff061602cc046815b059d06b6135804704260a9c13c8643035a075438f4279883608340878131011a0c2413c82f50e590b3e46b80c7818e0b3a184c20d021e04c43d182f588de13d4293852909be21d444389cd024208ec47d42a780ee0ab438f840d0f45031e06580c7054e09ec21841d583aa13d2091c123116d0b3e25381ba8547093413bc5270a52137c43a88870241084e109804704d60bd41b0850f117a149c42e897d0a5622d42908529110e21d426f845902620e6438f810b04a21e8c0a0846f128a11ec03d8437082209dc11489cd044109de30a87a308de18643a489330f220c24167827704a2273422982a3098a10c423a83f8861f0f342378131025208d42b381b513290bd610683990d5a08fc1ef83b305b3149c29484df10ea221c09086b485a306cc45042738ad21692109c04700ee025c13988bd0a52221c29384df09ae03d409883990c26185c124887308a2085c109818503d21e8c237847b046a06d416c4097855a1ab203bc0970eb9011e36e804704d61dec03b87150c0217fc27a853109e6233c3a9825100ae239c321421d835e022e1ff83fb1132131202bc15b0616041402b808b019501de3bd8247025a0e6427a85370a4e14a4481885d10ea1d0410e80670c86024402e812d11522632023c6dd008e09ac350877b09ea14c427982f504be19cc11d810b03c207743218741061605dc20d808d037601dc1688385070e131413d815885eb1dec27a852710ba028c38a42f186c21c7c07888c70112025432142e58a520dc2023c6a10ea61b74023877a827304dc126813912f909b611f812084d71e5c3d5835f0f06143c3794135811204d4321412182522214444812113310546136815080cb1cfc3a1873d00ca1cea0a8c26b000e0c1c172407580ea0542177c3e707ba036a175c2dd041e055a16dc0a905d5040609882f080ab040402a42d9879a14d216bc54108290b3601482cb87b62282164c41507c612a215bc3f512e606a2157c46d080a11ea149c90d08c9093e33682930492093c389429385261c2a156c23d103105d611786a680330f3c00c81748557111c19442a982620e945058884854b01ec28d42a1826221a41a0421f843e221214cc269135509e633184f484e70d8411e88628243033c00b848f0acd00de1f3803680a3014409042418dba090435f4269874a11a41c28875110e04fc49b847884c311bc09884e504690976115812481930f94064831c8403105c0dd41d5912e0d020e1c12d139506e629088b51265068621f89f8804f0bf413c40138026009a0cec3671341041e1cd8106833711d42074199872a0d520cbc3990aa104f625a8006823f03ac152411380c20d3a088c98b116d00de0c980370a7d03be07787d1102a068c40e40ef81de066c0ce87d481df1f4c0cf882681b703bc06d853281df068440440db832e066441340b18e5610fc3974097873204c436880db0cbe025c38682410a6e13d412d85270a52217443a80b10295025e36880db0cbe1a540988399047e1eec0f084f107ee22940418523012e1d9c3b183270ed5036e34a81310732036c3868241023d036e11f839904b2218c275835d10ea) (q (ReplayFast.packedGroup 6 0xa9401887e9035e1dc400183eb08020c4421f827d0eca02cc3b481a1020e142c3b6814b0ea902d600282f90ca61cbc38781dd08a21c140bb822f00ba0a940d7872b07d6078c38b401981820eb40968247048a17a42f58773074a070c24883f704b6026c04e8337067a0d1407b84e909d613b443a8851110e148409f82af002e122c24284a509ee038421f898f016a1174191846b0792163400c40c1800a1cbc17c80050e1e1144121825709da1484249872b06d60c5c054865304a60a940ba87048173098415a82e6816f0014397820d04be09b438b40a99156001438b80ad02be0be40548005047e078417c80ad02be2504395839f0e5e02c443d40a98e2e08fc38782530f7e1ff411782070e0a201c3f980b106d60632040c0e703e222c203fc17f0e8500260fa88b0800b001417c8649093601fc01d89090012195a03fc49b09ea14c4279852910ea0e64037815b00e208bc4e981c701a6039c02e80ff02b6224c09e816b0022155c052812b12360302038c4f50a6213cc46689090e6101be466865a801305dc128822b01fe1164112818b021a23ec0f981330011008621b88e0800b008417c822b04a221ac0f9817100ee116401d80ff000a05dc086818b001301bc2138425035e001c02d885904f60022037c22b00ee062c1288459021a05dc43581f303e205c401d895b05ba157c1c6847500e60024054806f06920474171842f035d01be07f8805024d00e623a838501720dac07582aa8013001c0378200800b08ac128886b03e607c40f2817100ee116401d80ff061200e41a4836b06da097c2758875000a108c172820f032205ec0ac800300120ef4095807b00e20504160839f074a088a002c4ef093e13ac43a830912b6157c1c28469071a11d40488073063a00cc1dd83c101020bb42168005075e0b6c0cb801102f206ec03d811b016e19a2002c091015601bc03f800504fa0b4a040c09105c602ac037807f000a0aea03fc4e909de137c24f807f026208fc119407f8cd21e24489878480c71fdc3ec827b100500860108755061e1dca010c02105f201fc17c88c509da1484228815b01fe020402e845f02ee08bc0318333056606ba040c8c509d6221c43a84e909be08f4098815b010207743a7846f054e08d410181bc81032314276852109d6221c43a84e909be08f40ad87f9040a080c21a82a70f52110c3a7407f88a2056c3c688cd09da1484249878b062e117c1b58743031a0bd201bc471036a08d2010c2d508a2090c46684e909d6135c26f8875110e0c1c01086690af215ec33a82b1025222244cc827903ce005c03f827280430be40f0808102ee08bc12188250ff2053c3f087c9119a13a426b80ff090211fc41481d7122a008440a82c703ca00dc21b8119041502060f0824308a2233427484d7060e13b429084eb110e21d426f84cf05f205a409888dd04f218ec31e874f0f5a05fc221891500421ea4163829303ce07a4193843707de0fcc3d882750132088c0ed81d90102107c168427982620e9423782b104f105a60f088cd09da148427484d7048611443c68743092605fc221878b122a1e041b580eb058e0c5421b8785065205a41c182870f110b563aa86610f7609b43b9416983c2090c228809912260b5424e834302d10c260f081dd0cb10c1e0c1830685f30be417ec1430bc9031621480c485f30bf4106831909ea149c29484df10ea221c17c868906121a0a17cc35f0a1e094422c810b0266161417c890905921a2a17cc1610c820b740f08429084a1fec17c869e8633083435b86a3061f09b446f430b83e6022c02bc10d0216015c0d78847112509b627484eb09be21d444380cd04d90c26292826c85fb0bf42ca85930d6e1a8c34b813108de2314228823d09d213ac15884d709be21d44438235046622244cc82a700d6079c00b817701c21a3c251817f090a0c1e07e821684f322244cc888508f6005c21e827885fb13d429884f304b208fc466869085eb07743f742f3819a0fac2ae81e310ba27ba178c88701990ba642d894685770aec1e94093812601da163c451121a118200cc2c700310b962118421084a001c1e342d986ce1f320a4c36702910b561798512801b0d9c0064209862a082413a425d82060972051c0a30e310b3e3368258859701ec15c42ab85560f1a152c0eb06d608bc1524295852a010a028c0ff02b6224c028408b88b2042c128813301150876114817713d2088442381f304390b26114817713d208840f882c9108e224c16a42c9835e109c1fd895a84d7106413542a782620e94237808f933208d4047847a854b010c0bb805d052904061d28100811b0234062429f8c861e9c0634283857a1ee443a833705c909ae0bd81ba8483020c28e87a70a520df42808832828b0e1c0958144844f09bc14f400f862a003c13a4223818e1eca109c3ab12d908463bc89f683ef053c3f841d5890e122407e8285068d073e0c688148347088c0b6c35307ce14ea0b5c16d02d6069a01dc103045611642da825100ee056c0ab82eb014e001c01d414b90ba25e42ad814a82eb05fc0c68816807f21d4270803e826b0bf40418210824f037c008403187760ffc01840df81d205d204bc10b04a2116403b81f7044d015e09982290442015c0d7409383ea089a03bc45904a211f203ac16f04f601d201cc0ff0072089201fc88700ed) (ReplayFast.packedGroup 6 0xa005c00b00061b44014400b805213d429884f30006097c339800b02160104305890903c206fc0e587450cd608a4026880300ea1fda020c0290006002c1b380410a1e0162031c1770452082a02cc003021e057400e867309ea14c4279825f121206fc0e481cb0e0208a403140418006043c1ad8047005219cc27a853109e6097c0058529110e0e641b380590a1e010202cc00b08b2000c339823b021604cc0ab886505ba10942138045000e0bac0c480588083043c085831708b2058409e804d008a05b41b481dd039601942af83e10081019621184250852083c057808d00c901064ad855f08d202fc498847a805300a40208029000621b40058459021e18fc397823f0216096427584ed10ea148445a893d008e01a4037804480d3094411480690ff901be18b874f02da24cc1b487a88083000c43681310016083408783a508de01040ae85c90b8e172c11f88df09d213ac27684df10ea221c2908129046a222408d888503ca06c40da80d500f610dc21e843908a607b426a82e1089e0a9c135847304060b941ec88028083002c22c825102160102034c04d02c10166064817700ae02aa026c45902160944099821c808b042c128845901250106005823f11be13a427584df10ea221c09482a703ca26da014c003021e00a4023835b0f1900a63c68003021e00a40ae801d0e2d00a6020823b074a0c5c00584590006043c0a1810b0c0a1824026825f09d613b443a88870a4222d401480450e8624cc3c08369051605140b6895f02b2025c0b080a101a10116085845902ee08a43fc822106160582020c3a50016000c12c84e909d6217444389a700521c5c005820d00060944020843d009a209410287eb01b20112026c6090c0a042c128845903c2077433482c90e85011641281f50406208c40684c903d5010641780c3105900a621b8447088a11e4234871712b61814172400b8006002c1b3850f001604c400180290ee617a42f5823f074a11bc46f84e909d613b426f8875110e148445a8129046a04fc44280cf0ace10cc0d981b501b210f426984d5091a0b8401280f307ae113c1f4819308e600f402083eb00321cd2014c00306ce114407a88c5047a13a427684d70a4222d410b8165125e25240be819f07d600f400c80030bb200a43a7401982ee06aa005c00b09ea14c4279800304be19cc11d80190a5622d42908529110e21d41cc836703c2072c0e481c5008a05dc33687570bbe1774037805300b2000c087835b008e05dc0268205040e01a41c28469072211d4194847b069a10440ac8073037602ec0a94069929e151c095814502820d2c03d8067818a120a02cc239035e109c3f1404d809a06ac0fa820708a6019a029c03d00b2014c08a810501da211a033c3eb016e112c239404d834e1fc405e87dc808b01c40054019919e002e3aa8003001605dc07a8451119a090c27484ed09ae148445a821708e625240be83eb007a06aa005c0f508a2233412184e909ae01fc10b400583fe1192001c06905f20114117800309ea149c42e8005048e019c048812d028e0d1429585210a5221d41af8177001601740a8816b009a06bc1f5845d086e006422c83fb063602da00cc3810431002e0438005801608fc00184f50a6213cc00582ad0a5221d4443852709be006417c80b10732228c0698851000a1eec054808513e608ac2e885cf0caa1c9c396845902ee01744e481af07f602cc21b831b043202da059c301033209bc05987288163000c00582ad09ea149c294888710ea137c002866d00321c42005c0b1000a02d417c800309ea14c4279852b0a421c640818177001502de1fd83ff05ca120a005c22f04be0784327805d076e06bc0058714816b001400184f50a6213cc46687088163000c00289090e0102a64818706808b011405481dd00060d7c002850f0e0102a63528002810f00142ea4085845a0dac10888ee80d3000c27a853109e60014167404591ca000e054800505f2000c1068103045611642da8069010e04b42ea80450c7e07743a7817713d201740d381af076e062c1f583fb07fe10043d987a906660e7c213842b098a086c04280b1086e086418d80e901ce0f1c00882bf036e066a058c323140a118a042c26f04e202cc3d6404585f208ac08180b100ba0edc123812d016a11bc0228085019901161d2812d075a05dc01f84bf028e019c022833d0122070405c87ae816b0e943c58359087e05dc0d783eb08021e0405a832308c6142c1a286a8816b09bc13880b30f0902c610681dd061e1d0a04fc22706ad021e00282f90ca61cbc38b83a503ba04c411f870502ee01740d783b707d6100439580b103c61c94066852d02020cfc226856501ae03740f685190a060aa4269806d13f2021a034c2f9020608ac1068005016e04b42ea824700d202d43a7805d076e1ecc1cf82f90e9e017409689cb04b6024404f84eb0f6221d409f80d312c6109446140b593960954048809f09d21ec442e8425028e0c1419b892b0f5101a6123812d05f20e9424883f71396096c07b80f9012201a427484eb09be21d44288887027e034c00b805f0032180c3038781090a027c251878901c206841ea87848033033409040038152001417c8019016a091c2ea80030ee6077422880fb107e1d3c2608177045e017426d89af034d000e1d2887103ba1cd40bb822f00ba))) (q (q (ReplayFast.packedGroup 6 0x3432386d90cf6058402886cf00670944085804505ba00cc0ab4051943a14ac45a85210a4e135c124896f12921d1c04b83eb007a1b1c012c17d0031003600286d908de21fc0348317143a14ac45a85210a4e135c2d585a7072e002433d800d0d9e042c022845900561b1c0b684af06d21b8a006c24912de252404b83eb007a05f40cf80190d8d00161cb80050be617dc012869b06b622f43bd852910ea00343a882510216011422c8051045200ac4ac81fd00a5014618b83970e7205b425783690ee900ae22c825102ee08a400ac05712b207cc05b400d804a1a6c45e852b116a148429384d706b61dec2f885f507520834228887312de252407a819d086e0fac01e801501aa0144332806b02ee06ac0be8097042a08ec0f784d300ce0de4097800d00561232033c177035622f4294888710ea0e5c03380cf0986253a035c69b041a0c5c1cb835f0e7208c4257817f01961dd41b481ce80a322f429588b5033a034c29089a50eea0da418a806b029100961cb8a1d0a5221d44288887004a1d44128803b11f619940fe806f00b21dec43f837f08d2050446e84c500f602d43bb4025943a14ac29080ff0bee17cc1af80250cca002402c89468013056c07f836b01d61ffc0048050804b114450e852b0a4214a444388750be217d41cb835f0752009402c877b10fe0c0c23b845d06220dfc235846d01ba035c1e4814111ba01f40ea82d6804b114450e852b0a4214a444388750be217d41af80eb004a1ce41fe877500de10dc43f847708ba0dfc235846d07920fb446e853480df03ac1b58357115a01ae13782410eed009650e852b0a4214a4280835f128e110c21b8775065a030c1c184d0800f1f74240881f039a2052002c13106be28744a285250a4e14a421b84df10ea221c002810f000e048411d80250eba00ec14f402581fe21d40988397062e0dac1ab8269028a20e40ac815b017626f408f80350989001e08783a9072e287429380a10a5221d444481310282005c26f84d7128a10f421c843708de02c4292835f08a2001c11d8167025208d40f385a500d6128c1838484800f0e5c098887502820ea400380c7053e0b0c0ad82490f7a02aa003c20d021e0ea41cb80a110ea22240988141002e137c237836b04d205142a38249006e059c094823503ce169403584a509160ee40c180fd050a1f1428a400587520e5c50e8527014214a443a88890262050400b888709be251421e843908de02c4292835f000e001411d825102ce0484094823501aa159c0d8840700d6134c26a848d05c2009407983d7089e061c14281930a2a1edc0a784810f6a1f1c0e687da800b001c292808d072e04c450e852910ea050403d888901a6149c26f846f016210444a28437000a042c022805300920bac027c04f0abe05641f280af01a1014e085816101820b74019c8650066268a027c0a5017e083c0278430809305dc013c2290671001650e852910ea2224069852b116a13f44a2835f0d26001432e80270eb60e9c18a80490eb100162f086930bc6287429488751112034c1cb81310282149c23780b1075200143998231095e1d6418a875b058a0b0c055830d0f9500161cb8131143a14a443a814100f614ac45a852108de02c42088945086e0d7c0bb81bb00a6033c03383eb00de09ec002400787520e5c50e8527014214a443a88890262050400b852b116a148426f84d7128a10f421c846f016214941af820d08a2001c11d8167025208d40f3840700d6029c2d284a3094a147c24284cb07ae0614142802501fa02e40b181930a2a1a340bb87c2814f25bc4a482cd012d028613383130155001e2288525011a2874294887511120e5c0988141002e14ac45a8521128a10f421c84370a4e0d7c1d480a112de252400383eb007a0584053823101c9029e50e852910ea0e5c0538153069a042414c82650031029e0608391129e0062050c4df026211bc2c48587049200dc094823503ce16940d984a30a3e12141eb8185050a009407e851503261f12003c397026228742948875028201ec44480d30a5622d4290852709be11bc0588411128a10dc4b7894907d600f4067823100ce029c4c180a1014a001c4e680ef1162082c0bc818e81cb09243fe4067872e050403d80d102b20d341a8829900cd03461c881450696019a067c875028201ec0bb81ab0376033c2a38269069a01bc0ac40cf872204ec0a2816f13c9006e087819502ee08bc40787ed003603944308172819303ac1b583a7062a22b41958793086e081c137836305ee0a0423c81250aca00f427f829c818b0dac1d38315115a0cac3ca820704de0a0424a40c381d60dac1ab88ad04de0e8c3bb40c182aa055c1a68144817b0fd412540bb8d9e19743ae802701d60dac456875a817311440c08216816b10a41ac843f12a20c8a059c1430d55012602482ff06c902c625e8a1c815711bc098851681531c8c00186c2808f011c37e40a38cca000c32240998e36000c35e408981121a1204bc45112a9024e17884ea812308140fd8220811b011c3744087873a263a03fc67100961e52039c75f02fe1d2a038c0710db209243674071847e090c366406f881601ca034c43f0dd10196044871280b31dec21f877e809b000c32880830e39010621b82a88053026442f400b87ea1582001c041005213d4293885d00060d9c005850f0146) (ReplayFast.packedGroup 6 0x1e9400281610066003633786eb0efa04c4357889d0f421d7c124800d1332237403d8799001e0e9c20d8793057206b43ce400d8ebe03d422884b3096e135c0038073042d001600086eb0efa04c43d286af113a1e8418b846f074a188430e800504a2042c022845900561d2c175816d06d21e4c1fa821f086e06e425b8563133211ec03d8411009d001600086af0efa1bac3d2875f08a2092407a80050f2612c43a58177000e04c423783a509c612dc2b1808e800f03d42288521116a136c4b78949042e0fac01e8024800b00043d2877d0dd61abc3af8249026222743d0831706d200140398231031a206c0fb8006800b0184089840105120062000c001000a000c370823f06be003400b864d002a02a409b89970dae08ac00986f1017a1b2c0bb805d035e0fac12540138006265c36b81030456017c0758012802f08fc00187bb03c213c413188a507260e5428886fd0dee08243784015801a000400280030dc208fc2df85bd0012004e44886fc801b000400280030dc208fc1af83a90d0221b412c88910d8613a427684f1008e137c29088b5114a0ecc1ba837306de0e5411986f703ca082437882d912661b5c365822912b1000600286ed0efe00340548015005a1d841158103021e093409883990c46189c1af83b30506149c294852b01a6217426f887509fa0d044c08147006e0504338809b013a0d0c07b801700be121c24280010f2a126424b84a30a8a03840cc827105f610ec220829d05360b841f78012805b048c3bf4015800a1dfc00680a9049a1bb449186b0801b0014376800d002a1d8401d86710456011407f845904a2024400e879505fe1dfc098862911f607f401887a3026a1e6c0fc83990c4a0d7c1d985270a5214ac26f88750a4213f409f814100f6106c016874d00fe0ada016c22b04a2116408688fb03e603fc05b84e70376273402d846910b209ec4ad401d88b203fc1b689f300aa05b40c8838907ca256a00ac005002a19c43bf824908a2003407f86ed02620e64311862706be0ecc3d385270a5214ac3cd84d709be21d429084fd006e04fc0a080d3002e01ec03e801d0f46035c016874d128e24bc183843b08820fbc450402d81a6092426f80370a42135c311862706be0ff43ca8451060e1194230800107960fb421d82e0803b0d7c1d382090f2a0bfc062879f08360ae200ac00d000a1bb43bf813102b60e641af83b30a5214ac43a8521027e034c21a89d30f2a110c3a6400d800a1ac4376877f02620e641af83b30a5214ac43a88b5027e050401680d300f6011c006867102c223743cd83150f2a12bc4d2874d0ec205dc08582dd083601d40dd400d862e0d7c1d9852b116a148429384d70efe1894314800d0ec2042c022845900561d340b684af06d21e52006c4510492252407a896f007a085c1f5817d033e00643a64005801a00141cb835f143a149c294852b0a622174443852109e600d400a801c807303ac1b5817700ba021414a401d919a000c35c86cd09ba007412381030d8a057c0bb805d09ce0edc1f586dd087e263c283845c806b287429884f300060bf446f86b880630944115817108b203fc18b836b06ae05b408f80278316094447d81f308b203fc18b836b007226f414780df12b600d416f828c801b287429884f3000a003400ac8f31439003646680030b461684366890704a2116412f86c503c205dc114801501450016002800d0db21aec2378137049a21fc50e850d00d2149c33d831706d603ac42e84df116e051c11986cf01da07941158459010a068a006c005072e2874293852909be21d4013810f001a00c423781310a4a266413b80b100f608ec1278411139a23ea018c005004e003450e852b0a421c4c3a8822b020600c40af86650ffe025402c84550a9900c650e852910ea001438982bd072e04b40a0801701a6009c0068751020608ac2f885f50a5613f4290888710a20d7c056805f0eea00c439c83f5009201643bd887f08ee0c040cc845d08d611b41e78345089e153424484990a890126081845904560c5c1b589bd04ba068c13f803d03fa027a018c751143a14ac290805d02ee0214273805901c500360878a1d0a5221d429384df10ba0e5c1d4820d001a093c2378131081a251429280a1111226640948167046a02c438f85c30b8a10dc21c843d00f6005c0f285a50362101c208832d08a6128c1c1851f033609ac1eb83c6804f287429488750a4e137c42e839702ba00c4028846f128a1494444899901620234069807b08220124029802712fa0e5c0268703062a12bc04c405385461a12013c17701a610dc0988027049e248c3854049872e11bc0588411143a14a443a899900f622240698525011a251421b813102ba149c26f83a90166022438580490e0612bc38d82750e3a0b14161830d0f8202aa028c71300ca1a6c27d86648063287429588b50a4214a444388750a4e137c26b885d072e0ea4106824f04a61ef4006846f026210344a280a1111226640558167055e1a1421c843d01aa036403680a6801b252c3894005800a1b642378a1d10fe149c295843700d2135c08b8521062e0034323805101fe0cb41ab836b07060e141c383a700621b3c128811f137a1dbc26240318dca08342288249003e1b1c0bf8443042e1b8c1a1828700521b9a00fc0eb02ee08bc1db83fd0062212400f4051800a)) (q (ReplayFast.packedGroup 5 0x24081822b08b2002c002800300021bfc36486df03ba08fc12b84eb110e033437d831706d6250400a816d00ee057a004c00b0002001400380030dfe16e42dd86d50d921b7c038845102fe240c15884e909da1bec26b81170a420dac0758297122a085c4a384430d820d0c21b86ef00120cb4456864b07061bd414380290df1002e0008005000e002c1178459020616d400186ff0b761b7c11f800d0c96276c0f086c104a20114048801d004e096c04986fa801b000c36f8177045e00ec02e86c10072139c17986fa8017000c37f86d50dbe01c422882b10df60dac075801b0cce010c1fe864b0dde07841b182e9086e0d5c456801e800f00040028003000e002c22c86ff0cfe1b2436f81dd047e21b412b86c109d613b40858045110e148445a80cd0df624cc18b86ef06d205b2005c0030cfe1b5436480711231001e0028003000e08a422c800102ee16e42dd867f0dbe08fc43686c104a225640f9808b00ae20940f0864a800f001400080030cfe1b5436f807111be001c276400580021e94002800b0cde1df423786eb074a003439083410d3a0a8425f808301a6221c3cc898f110a00843d0400d8dd61df4098846f074a188430e80ff001a094411580450102116447d809103ca07f40fc801d00621e4c19987a1087e021c15481010aba15942b1807b0106137c08b84ff0a0614843cc8237064606c40e881d304de0a443ce8079001e1d2c0d482ed0299003e086801100b6008a006c77d0dd61d7c2288249001a01cc3a581df05621e84009800f0f25004e22183f50096155426681a4801f04c423783a504121e6446e808309660aa426b8437042e0cb419e838304260a1c3ce400d8efa1d7c12484510dd604c4237861b0c3e05dc117803f0a9e00343d0843f06b214b404382a90202117406980dd01ae15742b2807d03d20ff426f8793006e0fc41f6802f11410036075836b0efa11bc37583a5001a0e9c20d88ad019210dc3ce82cb055100363cc801f010601041ab400b800a00043d286eb0efa04c423783a5001a1c84126800f0ebe08ac22c810300261d2c00a87a1087e0d6429680870202034c2ae81e500be217443c800b0f250056081822b062e0dac075816d0346017c0fe81f906ae0bbc1e880da80271df4007875f04561c8412686eb026211bc1d2817700ba00e401f84e70f4212fc1f5843f06b2051c1a28560801f1c8437588b70222130421f84db0f420a5c3a5822f00710036310861d007600243af87a108a20ac2002c0010f4a0014390877d0d5e25f426088b5097e221c237813903ca1bac12683a50a72034c07880b3110a19bc0068437139e018c3a540058002) (ReplayFast.packedGroup 0 0xe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16470 : (runProg 6 (evenMask 217) (s16470,get4 s16470 0) p16470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 18] [40] 0 0 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6293 := (m.poolC false [17, 18] [40] 0 0 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6389 := (m.poolC false [18, 54] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h60 h64 h78 h87 h88 h93 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u90 := (R (R (R u94 (R (R Z1568 u78 78) u93 93) 94) u96 96) u126 126)
  have u86 := (R (R (R u94 (R (R Z1569 u78 78) u93 93) 94) u96 96) u126 126)
  have u22 := (R u86 Z1095 86)
  have u26 := (R u90 Z1307 90)
  have good : Claims4 f s16470 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7357 u16 16) u28 28),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u90 Z1342 90),(R u120 Z2673 120),(R Z4532 u93 93)⟩,⟨Z258,(R u43 Z1789 43),(R u128 (R u127 Z3246 127) 128),(R (R Z4919 u78 78) u126 126)⟩,⟨(R u107 Z547 107),(R u120 Z2078 120),Z3672,(R Z5197 u93 93)⟩,⟨Z944,(R u45 Z2312 45),Z4060,(R (R Z5720 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7595 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1409,(R u127 (R u120 Z2815 120) 127),(R (R Z4572 u96 96) u112 112)⟩,⟨Z328,Z1862,Z3399,(R Z5006 u93 93)⟩,⟨Z613,Z2175,Z3739,(R (R Z5272 u96 96) u112 112)⟩,⟨Z1002,(R u45 Z2337 45),(R (R Z4146 u78 78) u93 93),(R (R Z5774 u96 96) u112 112)⟩⟩,⟨⟨Z149,Z1575,(R u60 Z2960 60),(R Z4740 u93 93)⟩,⟨(R Z400 u88 88),Z1943,Z3463,(R (R Z5068 u78 78) u112 112)⟩,⟨(R (R Z695 u16 16) u30 30),(R u43 Z2222 43),Z3813,(R Z5367 u93 93)⟩,⟨(R u23 Z1151 23),(R u113 Z2513 113),(R Z4212 u93 93),(R Z6269 u16 16)⟩⟩,⟨⟨Z186,Z1678,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z4844 u112 112)⟩,⟨(R Z483 u26 26),Z2041,Z3591,(R (R (R Z5146 u78 78) u93 93) u126 126)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R u43 Z2249 43),Z3875,(R (R Z5670 u96 96) u126 126)⟩,⟨(R u23 Z1209 23),(R u113 Z2605 113),(R Z4474 u96 96),(R (R Z7108 u28 28) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7401 u28 28),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u94 (R u90 Z1352 90) 94),(R u113 Z2720 113),(R (R Z4536 u93 93) u112 112)⟩,⟨Z277,(R u107 Z1818 107),Z3322,(R Z4935 u126 126)⟩,⟨(R u107 Z556 107),(R u120 Z2087 120),Z3688,(R Z5247 u93 93)⟩,⟨Z970,(R u109 Z2323 109),(R Z4083 u96 96),(R (R Z5733 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7649 u28 28) u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u90 Z1441 90),(R u128 (R u120 Z2874 120) 128),(R (R Z4584 u96 96) u126 126)⟩,⟨Z341,Z1884,Z3420,(R Z5013 u96 96)⟩,⟨Z617,Z2202,Z3759,(R Z5290 u126 126)⟩,⟨(R Z1037 u88 88),(R u45 (R u43 Z2383 43) 45),(R (R Z4151 u78 78) u96 96),(R (R Z5809 u112 112) u126 126)⟩⟩,⟨⟨Z159,(R u23 Z1583 23),(R (R Z2993 u124 124) u126 126),(R Z4762 u78 78)⟩,⟨(R Z404 u88 88),Z1964,Z3488,(R (R Z5083 u78 78) u112 112)⟩,⟨(R Z748 u16 16),(R u107 Z2228 107),Z3847,(R Z5376 u96 96)⟩,⟨(R u23 Z1156 23),(R u49 Z2523 49),(R Z4234 u112 112),(R (R Z6454 u28 28) u88 88)⟩⟩,⟨⟨(R u1 Z195 1),(R u113 (R u65 Z1714 65) 113),Z3105,(R (R Z4854 u93 93) u112 112)⟩,⟨(R u90 Z499 90),(R Z2047 u111 111),Z3614,(R (R Z5151 u78 78) u96 96)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u107 Z2270 107),Z3881,(R Z5682 u112 112)⟩,⟨Z1267,(R u113 Z2617 113),(R Z4493 u112 112),(R (R Z7178 u16 16) u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7448 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1382 u28 28),Z2734,(R Z4564 u96 96)⟩,⟨Z300,Z1838,Z3327,(R Z4991 u93 93)⟩,⟨(R (R Z586 u16 16) u28 28),(R u45 (R u43 Z2103 43) 45),Z3713,(R Z5256 u126 126)⟩,⟨(R Z985 u87 87),(R u109 Z2327 109),Z4100,(R Z5755 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7752 u28 28),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1464 u96 96) u124 124),(R u120 (R Z2889 u88 88) 120),(R Z4656 u112 112)⟩,⟨Z356,Z1888,Z3437,(R (R Z5019 u96 96) u126 126)⟩,⟨(R u45 Z628 45),Z2206,Z3764,(R Z5352 u93 93)⟩,⟨Z1042,(R Z2457 u16 16),(R Z4164 u78 78),(R (R Z5845 u112 112) u126 126)⟩⟩,⟨⟨Z172,(R u127 Z1617 127),(R u60 (R u43 Z3009 43) 60),(R Z4774 u96 96)⟩,⟨Z455,Z1993,Z3553,(R Z5131 u78 78)⟩,⟨(R Z772 u111 111),(R u107 Z2240 107),Z3860,(R (R Z5653 u93 93) u96 96)⟩,⟨(R u23 Z1162 23),(R u113 Z2551 113),(R Z4248 u126 126),(R Z6796 u28 28)⟩⟩,⟨⟨(R u65 Z225 65),Z1742,(R u45 Z3125 45),(R (R Z4866 u96 96) u126 126)⟩,⟨(R u43 Z519 43),Z2051,Z3618,(R (R Z5163 u78 78) u126 126)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2299 45),(R Z3980 u78 78),(R Z5693 u112 112)⟩,⟨(R u90 Z1283 90),(R u60 Z2642 60),(R (R Z4513 u93 93) u96 96),(R (R Z7310 u16 16) u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7509 u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1391,(R u120 (R u86 Z2773 86) 120),(R Z4568 u96 96)⟩,⟨(R u23 Z310 23),Z1853,Z3375,(R Z5000 u126 126)⟩,⟨Z604,(R u109 (R u107 Z2139 107) 109),Z3719,(R (R Z5266 u93 93) u126 126)⟩,⟨Z993,(R u45 Z2333 45),(R Z4124 u78 78),(R (R Z5763 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z130 65),Z1492,(R u60 Z2947 60),(R Z4676 u112 112)⟩,⟨(R Z378 u16 16),(R u109 Z1918 109),Z3456,(R (R Z5062 u78 78) u93 93)⟩,⟨(R u109 Z657 109),(R u43 Z2216 43),Z3773,(R (R Z5363 u93 93) u96 96)⟩,⟨(R (R Z1094 u87 87) u93 93),(R u49 Z2505 49),(R (R Z4170 u78 78) u112 112),(R (R Z6245 u16 16) u88 88)⟩⟩,⟨⟨Z179,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R u127 (R u107 Z3044 107) 127),(R Z4794 u112 112)⟩,⟨Z470,Z2018,Z3574,(R (R (R Z5138 u78 78) u93 93) u96 96)⟩,⟨(R Z776 u111 111),(R u60 (R u43 Z2245 43) 60),Z3864,(R Z5663 u96 96)⟩,⟨(R u23 Z1169 23),(R u49 Z2576 49),(R Z4295 u112 112),(R (R Z7058 u16 16) u28 28)⟩⟩,⟨⟨Z244,Z1772,(R (R Z3181 u30 30) u64 64),(R (R Z4910 u78 78) u93 93)⟩,⟨(R u43 Z530 43),Z2058,Z3652,(R (R Z5173 u78 78) u112 112)⟩,⟨(R u90 (R u86 Z926 86) 90),(R u45 Z2308 45),(R Z4029 u112 112),(R (R Z5710 u93 93) u96 96)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R u120 Z2660 120),(R Z4520 u93 93),(R (R (R Z7333 u16 16) u28 28) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7359 u16 16) u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u94 (R u90 Z1344 90) 94),(R Z2678 u124 124),(R (R Z4533 u93 93) u112 112)⟩,⟨Z262,(R u43 Z1793 43),(R u127 (R Z3263 u111 111) 127),(R Z4926 u93 93)⟩,⟨(R u107 Z548 107),(R u120 Z2081 120),Z3680,(R Z5198 u96 96)⟩,⟨(R u23 Z953 23),(R u109 Z2315 109),Z4076,(R Z5726 u93 93)⟩⟩,⟨⟨⟨Z87,(R Z7635 u88 88),Z87,Z87⟩,Z1410,(R u127 (R u120 Z2818 120) 127),(R (R Z4581 u96 96) u126 126)⟩,⟨Z330,Z1863,Z3412,(R (R Z5007 u93 93) u112 112)⟩,⟨Z614,Z2176,Z3741,(R (R Z5275 u96 96) u126 126)⟩,⟨Z1008,(R u45 Z2338 45),(R (R Z4148 u78 78) u93 93),(R (R Z5777 u96 96) u126 126)⟩⟩,⟨⟨Z150,(R u23 Z1577 23),(R Z2971 u26 26),(R Z4756 u78 78)⟩,⟨Z401,Z1953,Z3464,(R (R Z5071 u78 78) u126 126)⟩,⟨Z724,(R u43 Z2223 43),Z3817,(R (R Z5368 u93 93) u112 112)⟩,⟨(R u23 Z1152 23),(R u113 Z2516 113),(R Z4214 u96 96),Z6293⟩⟩,⟨⟨Z187,(R u49 (R u1 Z1688 1) 49),(R u60 (R Z3076 u28 28) 60),(R Z4847 u126 126)⟩,⟨(R Z484 u26 26),(R Z2043 u111 111),Z3593,(R (R Z5148 u78 78) u96 96)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u60 (R u43 Z2250 43) 60),Z3876,Z5674⟩,⟨Z1218,(R u113 Z2613 113),(R Z4476 u96 96),(R Z7134 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7424 u28 28) u88 88),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u90 Z1357 90),(R u113 Z2725 113),(R (R Z4548 u93 93) u126 126)⟩,⟨Z286,(R u107 Z1819 107),Z3323,(R Z4941 u93 93)⟩,⟨(R u107 Z557 107),(R u120 Z2091 120),Z3707,(R Z5248 u96 96)⟩,⟨Z971,(R u109 Z2324 109),(R Z4084 u96 96),(R (R Z5738 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7650 u28 28) u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u90 Z1442 90),(R u128 (R u120 Z2877 120) 128),(R Z4604 u112 112)⟩,⟨(R Z349 u87 87),Z1885,Z3432,(R Z5014 u96 96)⟩,⟨Z618,Z2203,Z3760,(R Z5298 u112 112)⟩,⟨(R Z1038 u88 88),(R u45 (R u43 Z2393 43) 45),(R (R Z4152 u78 78) u96 96),(R Z5823 u112 112)⟩⟩,⟨⟨Z160,Z1584,Z2999,(R (R Z4763 u78 78) u112 112)⟩,⟨(R Z405 u88 88),Z1965,Z3493,(R (R Z5086 u78 78) u126 126)⟩,⟨(R Z749 u16 16),(R u107 Z2229 107),Z3854,(R (R Z5377 u96 96) u112 112)⟩,⟨(R u23 Z1157 23),(R u49 Z2524 49),(R Z4235 u112 112),(R Z6545 u28 28)⟩⟩,⟨⟨(R u1 Z200 1),(R u113 (R u65 Z1720 65) 113),(R u45 Z3111 45),(R (R Z4857 u93 93) u126 126)⟩,⟨(R u90 Z501 90),(R Z2048 u111 111),Z3615,(R (R (R Z5152 u78 78) u96 96) u112 112)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u107 Z2272 107),(R Z3930 u93 93),Z5687⟩,⟨(R Z1275 u26 26),Z2628,(R Z4495 u112 112),(R Z7230 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7489 u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1383 u28 28),Z2742,(R Z4565 u96 96)⟩,⟨(R u23 Z306 23),Z1840,Z3328,(R Z4992 u96 96)⟩,⟨(R (R Z588 u16 16) u28 28),(R u45 (R u43 Z2113 43) 45),Z3715,(R (R Z5258 u93 93) u96 96)⟩,⟨(R Z988 u87 87),(R u45 Z2330 45),(R Z4101 u112 112),(R (R Z5756 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1489 u30 30),(R u49 Z2902 49),(R Z4668 u126 126)⟩,⟨Z359,Z1889,Z3451,(R Z5042 u112 112)⟩,⟨(R u45 Z631 45),(R u43 Z2212 43),Z3765,(R Z5353 u96 96)⟩,⟨(R u23 Z1056 23),(R (R Z2458 u16 16) u64 64),(R Z4166 u78 78),(R (R Z5855 u112 112) u126 126)⟩⟩,⟨⟨Z173,(R (R (R Z1619 u87 87) u93 93) u96 96),(R u127 (R u107 Z3037 107) 127),(R Z4779 u112 112)⟩,⟨Z459,Z1994,Z3560,(R Z5132 u78 78)⟩,⟨(R Z773 u111 111),(R (R u107 Z2241 107) u111 111),Z3861,(R Z5657 u93 93)⟩,⟨(R u23 Z1163 23),(R u113 Z2554 113),(R Z4272 u93 93),(R (R Z6819 u28 28) u88 88)⟩⟩,⟨⟨(R u65 Z232 65),Z1754,(R u127 (R u109 Z3143 109) 127),(R Z4889 u112 112)⟩,⟨(R u43 Z521 43),Z2053,Z3619,(R Z5166 u78 78)⟩,⟨(R (R Z904 u22 22) u26 26),(R u45 Z2300 45),Z4004,(R (R Z5700 u112 112) u126 126)⟩,⟨(R u90 Z1284 90),(R u60 Z2643 60),(R (R Z4514 u93 93) u96 96),(R Z7312 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7523 u28 28),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1397,(R u120 (R u86 Z2776 86) 120),(R (R Z4569 u96 96) u112 112)⟩,⟨(R u23 Z314 23),Z1858,Z3378,(R (R Z5002 u93 93) u96 96)⟩,⟨Z605,(R u109 (R u107 Z2140 107) 109),Z3733,(R Z5268 u96 96)⟩,⟨Z995,(R u45 Z2334 45),(R Z4128 u78 78),(R (R Z5766 u96 96) u126 126)⟩⟩,⟨⟨Z139,Z1572,(R u60 Z2949 60),(R (R Z4701 u112 112) u126 126)⟩,⟨Z381,(R u109 Z1925 109),Z3458,(R (R Z5063 u78 78) u96 96)⟩,⟨(R u109 Z659 109),(R u43 Z2217 43),Z3774,(R Z5364 u93 93)⟩,⟨(R (R u86 Z1144 86) u88 88),(R u113 Z2506 113),(R (R Z4172 u78 78) u112 112),(R (R Z6253 u16 16) u28 28)⟩⟩,⟨⟨Z181,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u60 Z3054 60),(R Z4838 u93 93)⟩,⟨Z472,Z2020,Z3575,(R (R Z5141 u78 78) u93 93)⟩,⟨Z808,(R u43 Z2246 43),Z3866,(R Z5664 u96 96)⟩,⟨(R u23 Z1173 23),(R u49 Z2579 49),(R Z4296 u112 112),(R Z7083 u88 88)⟩⟩,⟨⟨Z247,Z1780,(R (R Z3182 u30 30) u64 64),(R (R Z4911 u78 78) u96 96)⟩,⟨(R u43 Z531 43),Z2060,Z3653,(R (R Z5178 u78 78) u112 112)⟩,⟨(R u90 (R u86 Z927 86) 90),(R u45 Z2309 45),(R Z4031 u112 112),(R (R Z5711 u93 93) u96 96)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R u120 Z2661 120),(R Z4524 u93 93),(R (R Z7337 u16 16) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7360 u16 16) u28 28),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u94 (R u90 Z1345 90) 94),(R u49 Z2687 49),(R (R Z4534 u93 93) u112 112)⟩,⟨Z265,(R u43 Z1804 43),Z3317,(R Z4927 u96 96)⟩,⟨(R u107 Z551 107),Z2082,Z3683,(R Z5203 u112 112)⟩,⟨(R u23 Z954 23),(R u109 Z2316 109),(R Z4080 u93 93),(R (R Z5727 u93 93) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z7644 u28 28) u88 88),Z88,Z88⟩,Z1411,(R u127 (R u120 Z2821 120) 127),(R (R Z4582 u96 96) u126 126)⟩,⟨Z331,Z1867,Z3417,(R (R Z5010 u93 93) u126 126)⟩,⟨Z615,Z2177,Z3756,(R Z5280 u112 112)⟩,⟨(R Z1014 u28 28),(R u45 Z2339 45),(R (R Z4149 u78 78) u96 96),(R (R (R Z5781 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z156,Z1578,(R u90 Z2982 90),(R (R Z4757 u78 78) u93 93)⟩,⟨(R Z402 u88 88),Z1959,Z3465,(R (R Z5077 u78 78) u93 93)⟩,⟨(R Z746 u16 16),(R u43 Z2224 43),Z3823,(R (R Z5371 u93 93) u126 126)⟩,⟨(R u23 Z1153 23),(R u113 Z2518 113),(R Z4216 u96 96),Z6369⟩⟩,⟨⟨Z189,(R u49 (R u1 Z1694 1) 49),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z4849 u93 93) u96 96)⟩,⟨(R Z485 u26 26),(R Z2044 u111 111),Z3595,(R (R Z5149 u78 78) u96 96)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u43 Z2251 43),Z3878,(R Z5675 u112 112)⟩,⟨Z1254,(R u113 Z2614 113),Z4488,(R Z7135 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7426 u88 88),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1360,(R u113 Z2726 113),(R Z4556 u96 96)⟩,⟨(R u86 Z289 86),(R u107 Z1828 107),Z3325,(R Z4942 u96 96)⟩,⟨(R u107 Z558 107),(R u120 Z2094 120),Z3708,Z5252⟩,⟨(R Z983 u87 87),(R u109 Z2325 109),Z4089,(R (R (R Z5745 u93 93) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7665 u88 88),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1447,(R u128 (R u120 Z2880 120) 128),(R Z4632 u112 112)⟩,⟨Z353,Z1886,Z3433,(R Z5015 u96 96)⟩,⟨(R u45 Z622 45),Z2204,Z3762,(R Z5301 u126 126)⟩,⟨(R Z1040 u88 88),(R u45 (R u43 Z2395 43) 45),(R Z4156 u78 78),(R (R Z5830 u112 112) u126 126)⟩⟩,⟨⟨Z161,(R u23 Z1586 23),(R u60 (R u43 Z3002 43) 60),(R (R Z4766 u78 78) u126 126)⟩,⟨(R u1 Z408 1),Z1991,Z3512,(R (R Z5127 u78 78) u93 93)⟩,⟨Z750,(R u107 Z2230 107),Z3858,(R (R Z5380 u96 96) u126 126)⟩,⟨(R u23 Z1158 23),(R u49 Z2527 49),(R Z4236 u112 112),Z6742⟩⟩,⟨⟨(R u1 Z201 1),(R u113 (R u65 Z1723 65) 113),(R u45 Z3113 45),(R Z4862 u96 96)⟩,⟨Z512,Z2049,Z3616,(R (R (R Z5155 u78 78) u96 96) u126 126)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u107 Z2277 107),(R Z3934 u96 96),(R Z5688 u112 112)⟩,⟨(R Z1278 u26 26),(R u60 Z2636 60),(R Z4496 u112 112),(R Z7249 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7502 u28 28) u88 88),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1384 u28 28),(R (R Z2757 u22 22) u56 56),(R Z4566 u96 96)⟩,⟨(R u23 Z308 23),Z1843,Z3347,Z4996⟩,⟨(R (R Z590 u16 16) u28 28),(R u45 (R u43 Z2115 43) 45),Z3716,(R Z5262 u93 93)⟩,⟨Z989,(R u45 Z2331 45),(R Z4103 u112 112),(R (R Z5759 u96 96) u126 126)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1490 u30 30),Z2942,(R Z4673 u112 112)⟩,⟨Z372,Z1890,Z3452,(R Z5045 u126 126)⟩,⟨(R u45 Z633 45),(R u43 Z2213 43),Z3769,(R Z5358 u112 112)⟩,⟨(R u23 Z1057 23),(R (R Z2459 u16 16) u64 64),(R Z4168 u78 78),Z6113⟩⟩,⟨⟨Z176,(R (R (R Z1646 u16 16) u28 28) u30 30),(R u107 Z3041 107),(R Z4782 u126 126)⟩,⟨Z460,Z1995,Z3561,(R (R Z5133 u78 78) u112 112)⟩,⟨(R Z774 u111 111),(R u43 Z2243 43),Z3862,(R (R Z5658 u93 93) u112 112)⟩,⟨(R u23 Z1164 23),(R u113 Z2558 113),(R Z4274 u96 96),(R Z6843 u28 28)⟩⟩,⟨⟨(R u65 Z237 65),Z1768,(R u127 (R u109 Z3145 109) 127),(R (R Z4896 u112 112) u126 126)⟩,⟨(R u43 Z522 43),Z2054,Z3620,(R (R Z5167 u78 78) u112 112)⟩,⟨(R (R Z908 u22 22) u26 26),(R u45 Z2301 45),(R Z4008 u93 93),(R (R Z5708 u93 93) u96 96)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R u60 Z2648 60),(R (R Z4515 u93 93) u96 96),(R (R Z7320 u16 16) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z7526 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1407,Z2787,(R (R Z4570 u96 96) u112 112)⟩,⟨(R u23 Z317 23),Z1859,Z3392,(R Z5004 u93 93)⟩,⟨Z609,(R u109 (R u107 Z2141 107) 109),Z3735,(R Z5269 u96 96)⟩,⟨Z996,(R u45 Z2335 45),(R Z4142 u78 78),(R (R Z5769 u96 96) u112 112)⟩⟩,⟨⟨Z141,Z1573,(R u60 Z2957 60),(R (R Z4703 u112 112) u126 126)⟩,⟨Z384,(R u109 Z1931 109),Z3460,(R Z5064 u78 78)⟩,⟨(R Z693 u16 16),(R u43 Z2218 43),Z3797,(R Z5365 u93 93)⟩,⟨(R u23 Z1149 23),(R u113 Z2507 113),(R (R Z4182 u78 78) u126 126),(R Z6261 u16 16)⟩⟩,⟨⟨Z184,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R u60 Z3073 60) u64 64),(R Z4839 u96 96)⟩,⟨Z477,Z2021,Z3578,(R (R Z5142 u78 78) u93 93)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R u43 Z2247 43),Z3873,(R Z5666 u96 96)⟩,⟨(R u23 Z1206 23),(R u113 Z2603 113),(R Z4470 u93 93),(R Z7085 u28 28)⟩⟩,⟨⟨Z249,Z1781,(R (R Z3184 u30 30) u64 64),(R Z4915 u78 78)⟩,⟨(R u43 Z532 43),Z2064,Z3654,(R (R Z5181 u78 78) u126 126)⟩,⟨Z936,(R u45 Z2310 45),(R Z4032 u112 112),(R (R (R Z5712 u93 93) u96 96) u112 112)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R u120 Z2666 120),(R Z4528 u93 93),(R (R Z7354 u16 16) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z7375 u16 16),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u94 (R u90 Z1346 90) 94),(R u49 Z2688 49),(R (R Z4535 u93 93) u112 112)⟩,⟨(R Z270 u22 22),(R u107 Z1815 107),Z3321,Z4931⟩,⟨(R u107 Z554 107),(R u120 Z2085 120),Z3684,(R Z5206 u126 126)⟩,⟨(R u23 Z955 23),(R u109 Z2317 109),(R Z4081 u96 96),(R Z5732 u93 93)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7647 u28 28) u88 88),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1412,(R u128 (R u120 Z2871 120) 128),(R (R Z4583 u96 96) u126 126)⟩,⟨Z335,Z1879,Z3418,(R Z5012 u96 96)⟩,⟨Z616,Z2178,Z3758,(R Z5283 u126 126)⟩,⟨(R Z1036 u88 88),(R u109 Z2360 109),(R (R Z4150 u78 78) u96 96),(R Z5802 u112 112)⟩⟩,⟨⟨Z158,(R u23 Z1580 23),(R u90 Z2992 90),(R (R Z4758 u78 78) u96 96)⟩,⟨(R Z403 u88 88),Z1962,Z3467,(R (R Z5078 u78 78) u96 96)⟩,⟨(R Z747 u16 16),(R u43 Z2225 43),Z3830,(R Z5374 u96 96)⟩,⟨(R u23 Z1154 23),(R u113 Z2521 113),(R Z4233 u112 112),Z6389⟩⟩,⟨⟨Z191,(R u49 (R u1 Z1697 1) 49),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z4853 u93 93)⟩,⟨(R u90 Z488 90),(R Z2046 u111 111),Z3596,(R (R Z5150 u78 78) u96 96)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u60 (R u43 Z2252 43) 60),Z3879,Z5681⟩,⟨Z1266,(R u113 Z2616 113),Z4492,Z7152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7445 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1381 u28 28),Z2731,(R Z4560 u96 96)⟩,⟨(R Z295 u78 78),Z1833,Z3326,(R Z4947 u112 112)⟩,⟨Z565,(R Z2097 u112 112),Z3710,(R Z5253 u112 112)⟩,⟨(R Z984 u87 87),(R u109 Z2326 109),Z4096,(R Z5753 u96 96)⟩⟩,⟨⟨⟨Z113,(R Z7746 u28 28),Z113,Z113⟩,(R u90 Z1453 90),(R u128 (R u120 Z2883 120) 128),Z4652⟩,⟨Z354,Z1887,Z3434,(R (R Z5016 u96 96) u112 112)⟩,⟨(R u45 Z627 45),Z2205,Z3763,(R (R Z5305 u112 112) u126 126)⟩,⟨(R Z1041 u88 88),(R Z2456 u64 64),(R Z4160 u78 78),(R Z5838 u112 112)⟩⟩,⟨⟨Z162,(R u23 Z1589 23),(R u60 (R u43 Z3007 43) 60),(R Z4773 u93 93)⟩,⟨(R u1 Z414 1),Z1992,Z3536,(R (R Z5128 u78 78) u96 96)⟩,⟨Z758,(R u107 Z2239 107),Z3859,(R (R Z5410 u112 112) u126 126)⟩,⟨(R u23 Z1161 23),(R u49 Z2528 49),(R Z4246 u126 126),(R Z6774 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),Z1731,(R u45 Z3115 45),(R (R Z4863 u96 96) u112 112)⟩,⟨(R u43 Z516 43),Z2050,Z3617,(R (R Z5160 u78 78) u112 112)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2298 45),Z3976,(R Z5691 u126 126)⟩,⟨(R Z1279 u26 26),(R u60 Z2637 60),(R Z4508 u126 126),(R (R Z7308 u16 16) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7504 u88 88),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1385 u28 28),(R u120 (R u86 Z2764 86) 120),(R Z4567 u96 96)⟩,⟨Z309,Z1847,Z3351,(R Z4997 u112 112)⟩,⟨(R (R Z591 u16 16) u28 28),(R u109 (R u107 Z2129 107) 109),Z3718,(R (R Z5263 u93 93) u112 112)⟩,⟨Z990,(R u45 Z2332 45),(R Z4104 u112 112),(R Z5762 u96 96)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1491 u30 30),Z2946,(R Z4675 u112 112)⟩,⟨(R Z377 u16 16),(R u45 Z1892 45),Z3454,(R (R Z5049 u112 112) u126 126)⟩,⟨(R u45 Z634 45),(R u43 Z2214 43),Z3771,(R Z5361 u126 126)⟩,⟨(R u86 Z1078 86),(R (R Z2460 u16 16) u64 64),(R (R Z4169 u78 78) u112 112),(R Z6237 u16 16)⟩⟩,⟨⟨Z178,(R (R (R Z1647 u28 28) u30 30) u64 64),(R u127 (R u107 Z3042 107) 127),(R Z4788 u93 93)⟩,⟨Z466,Z2017,Z3572,(R (R Z5136 u78 78) u126 126)⟩,⟨(R Z775 u111 111),(R u43 Z2244 43),Z3863,(R (R Z5661 u93 93) u126 126)⟩,⟨(R u23 Z1167 23),Z2575,(R Z4276 u96 96),(R Z6976 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),Z1769,(R (R Z3180 u30 30) u64 64),(R Z4909 u78 78)⟩,⟨(R u43 Z525 43),Z2056,Z3632,(R (R Z5170 u78 78) u126 126)⟩,⟨(R u90 (R u86 Z920 86) 90),(R u45 Z2306 45),(R Z4012 u96 96),(R (R Z5709 u93 93) u96 96)⟩,⟨(R u90 Z1336 90),(R Z2651 u56 56),(R (R Z4516 u93 93) u96 96),(R (R Z7322 u16 16) u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7528 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1408,(R u23 Z2803 23),(R (R Z4571 u96 96) u112 112)⟩,⟨(R u23 Z320 23),Z1861,Z3395,(R Z5005 u93 93)⟩,⟨Z612,Z2155,Z3737,(R Z5271 u96 96)⟩,⟨Z999,(R u45 Z2336 45),(R Z4144 u78 78),(R (R Z5772 u96 96) u126 126)⟩⟩,⟨⟨Z148,(R u23 Z1574 23),(R u60 Z2958 60),(R (R Z4704 u112 112) u126 126)⟩,⟨Z388,(R u109 Z1936 109),Z3462,(R Z5067 u78 78)⟩,⟨(R (R Z694 u16 16) u30 30),(R u43 Z2220 43),Z3810,(R Z5366 u93 93)⟩,⟨(R u23 Z1150 23),(R u113 Z2509 113),(R (R Z4184 u78 78) u126 126),(R Z6262 u16 16)⟩⟩,⟨⟨Z185,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64),Z4843⟩,⟨(R Z480 u26 26),Z2028,Z3589,(R (R (R Z5143 u78 78) u93 93) u112 112)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R u60 (R u43 Z2248 43) 60),Z3874,(R (R Z5667 u96 96) u112 112)⟩,⟨(R u23 Z1207 23),(R u113 Z2604 113),(R Z4472 u93 93),(R Z7095 u88 88)⟩⟩,⟨⟨Z256,Z1784,(R u128 (R u127 Z3244 127) 128),(R (R Z4916 u78 78) u112 112)⟩,⟨(R u107 Z545 107),Z2067,Z3658,(R (R (R Z5185 u78 78) u112 112) u126 126)⟩,⟨(R u23 Z941 23),(R u45 Z2311 45),(R Z4052 u78 78),(R (R (R Z5715 u93 93) u96 96) u126 126)⟩,⟨(R u90 Z1341 90),(R u120 Z2667 120),(R Z4530 u93 93),(R (R Z7356 u16 16) u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16470 ok16470)
