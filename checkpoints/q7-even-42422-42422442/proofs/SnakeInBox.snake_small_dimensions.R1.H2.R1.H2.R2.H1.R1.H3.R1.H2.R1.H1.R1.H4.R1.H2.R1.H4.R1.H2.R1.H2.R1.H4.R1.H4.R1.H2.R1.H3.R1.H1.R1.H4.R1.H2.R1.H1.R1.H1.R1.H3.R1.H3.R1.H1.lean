import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s22218 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900822190994817082) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 954873080219074632) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377215173) (lf 1153051257985663012) (lf 125908377215173) (lf 125908377215173)) (lf 130307833233580)) (node (node (lf 84122371432581) (lf 8264961079325340647440) (lf 84122371432581) (lf 84122371432581)) (node (lf 59927477723149) (lf 846777894142705672) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071971074416623758) (lf 1098982774628925490) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3227907)) (node (node (lf 10035389090457605734408) (lf 6715389548831227346974) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8929061901273685835922) (lf 90169483231246) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 6510288921) (lf 3195205)) (node (node (lf 972878684850651272) (lf 954857687056285740) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575917) (lf 104465416306736) (lf 4362575917) (lf 4362575917)) (lf 1925283) (lf 878296495001272336))) (node (node (node (lf 7158066364012550996100) (lf 105564055994432) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 14228062292) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166948361) (lf 6936768498711723900970) (lf 48933166948361) (lf 48933166948361)) (lf 16443654372)) (node (node (lf 9597722763) (lf 123154966773776) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 828743704692031500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085524113) (lf 17181868216) (lf 123709085524113) (lf 123709085524113)) (lf 3490065)) (node (node (lf 10134659219) (lf 7822320294045380313118) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 104463537258516) (lf 135802102669491) (lf 135802102669491)) (lf 104576584825608356753915930) (lf 3424597)) (node (node (lf 14832607381) (lf 109963377180726) (lf 14832607381) (lf 14832607381)) (node (lf 12953575611) (lf 15839199340) (lf 12953575611) (lf 12953575611)) (lf 16443613413) (lf 1008895936929988632))) (node (node (node (lf 11074117765) (lf 14228676692) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380184383522) (lf 134154580000816) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262142083443769540) (lf 1153029268155433002) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 206716307161192)) (node (node (lf 9731940491) (lf 8264916047727113371672) (lf 9731940491) (lf 9731940491)) (node (lf 16040419471) (lf 6936714439023520940044) (lf 16040419471) (lf 16040419471)) (node (lf 134704470204565) (lf 1153049061915164752) (lf 134704470204565) (lf 134704470204565)) (lf 3162407)) (node (node (lf 14295441557) (lf 102265856147496) (lf 14295441557) (lf 14295441557)) (node (lf 101717040758936) (lf 91270471270436) (lf 101717040758936) (lf 101717040758936)) (lf 761941) (lf 3539297)) (node (node (lf 104464276209806) (lf 900822185156345914) (lf 104464276209806) (lf 104464276209806)) (node (lf 1564855) (lf 16376463464) (lf 1564855) (lf 1564855)) (lf 1908841) (lf 10940039198))) (node (node (node (lf 11208417415) (lf 6346391609265000529936) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416811) (lf 96766150443016) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344237589254090412032012) (lf 7674692308155511570480) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1711434935858593852)) (node (node (lf 13892722831) (lf 8265006119719660945432) (lf 13892722831) (lf 13892722831)) (node (lf 12953460905) (lf 846777894411141132) (lf 12953460905) (lf 12953460905)) (lf 1777863) (lf 3424567)) (node (node (lf 12282159239) (lf 100067101294636) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 12349390886) (lf 138001394393267) (lf 138001394393267)) (lf 1153045214430691536) (lf 3408249)) (node (node (lf 774711505958748292) (lf 7822320312737077985344) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 141300197728441) (lf 1098975077107892260) (lf 141300197728441) (lf 141300197728441)) (lf 16846266603) (lf 11544059948)))) (node (node (node (node (lf 1138821) (lf 1008908582051905594) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 13825065036) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026930679425286276) (lf 1153014974235623462) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1648378493627318350)) (node (node (lf 110512261111941) (lf 8264979093723850162192) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739125925) (lf 8560136001704948105224) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 140753864376370) (lf 53331750412365) (lf 53331750412365)) (lf 3350935)) (node (node (lf 114908697059465) (lf 774706005379743774) (lf 114908697059465) (lf 114908697059465)) (node (lf 4093943829) (lf 16375726094) (lf 4093943829) (lf 4093943829)) (lf 15101272277) (lf 3424585)) (node (node (lf 1269907) (lf 7379535399074901999670) (lf 1269907) (lf 1269907)) (node (lf 106115557187757) (lf 16376004656) (lf 106115557187757) (lf 106115557187757)) (lf 8929278100447367282850) (lf 1008913528579162128))) (node (node (node (lf 4630585349) (lf 954873085252239432) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289445) (lf 14161330214) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135164195684672269221896) (lf 6936777505910978658346) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16443539668)) (node (node (lf 11476787339) (lf 6715326495137909162008) (lf 11476787339) (lf 11476787339)) (node (lf 11879669903) (lf 93467883945996) (lf 11879669903) (lf 11879669903)) (node (lf 1008921229322158224) (lf 7674728343549600366652) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3408153)) (node (node (lf 7748434236364146507923) (lf 113260301500446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 130851816718356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810587) (lf 3359063)) (node (node (lf 120958896783508) (lf 12214435894) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115691372703) (lf 107764756545596) (lf 106115691372703) (lf 106115691372703)) (lf 16443547813) (lf 10201096216))) (node (node (node (lf 13221798021) (lf 15033720928) (lf 13221798021) (lf 13221798021)) (node (lf 12550774955) (lf 134155988697171) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769480) (lf 1153051258388316202) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2056315)) (node (node (lf 11610988677) (lf 7379517368183718068248) (lf 11610988677) (lf 11610988677)) (node (lf 1071961176731369638) (lf 1153012773467504652) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 9003002017000365523092) (lf 3326247)) (node (node (lf 1237015) (lf 900812289551695912) (lf 1237015) (lf 1237015)) (node (lf 34638710399019) (lf 12349374500) (lf 34638710399019) (lf 34638710399019)) (lf 1810645) (lf 3342691)) (node (node (lf 319523) (lf 109963645616186) (lf 319523) (lf 319523)) (node (lf 35738356260913) (lf 2097396) (lf 35738356260913) (lf 35738356260913)) (lf 13282128667113555558440) (lf 878301994170105896))) (node (node (node (lf 13745036271623) (lf 7379409277394614468624) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538124898317) (lf 127552476479496) (lf 33538124898317) (lf 33538124898317)) (node (lf 100948774286038799349235726) (lf 1153024870511509552) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17249001711)) (node (node (lf 13892837519) (lf 7822320290746845429784) (lf 13892837519) (lf 13892837519)) (node (lf 97318390276241) (lf 140749837533196) (lf 97318390276241) (lf 97318390276241)) (lf 1728663) (lf 3440955)) (node (node (lf 1261056275853262856) (lf 102266124582956) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9224227824150620029098) (lf 96768432144426) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 106994141370981130044981282) (lf 3506553)) (node (node (lf 1026915284114751620) (lf 7822347334334842257472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027620231151800) (lf 1062950678135930916) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040943819) (lf 837769597188259894)))) (node (node (node (node (lf 1138823) (lf 107215269232704) (lf 1138823) (lf 1138823)) (node (lf 57727649128457) (lf 983116) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 7010609516003201613862) (lf 13893181639) (lf 13893181639)) (lf 1958119)) (node (node (lf 110512261243017) (lf 105562780467216) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915728511117) (lf 1153035862943596552) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412305) (lf 134153036562492) (lf 53331750412305) (lf 53331750412305)) (lf 3211529)) (node (node (lf 114910844559501) (lf 819742001653530654) (lf 114910844559501) (lf 114910844559501)) (node (lf 1499191) (lf 8560136005003482988558) (lf 1499191) (lf 1499191)) (lf 15101272217) (lf 3359055)) (node (node (lf 10671579275) (lf 102266795671606) (lf 10671579275) (lf 10671579275)) (node (lf 105565801365676) (lf 104465550524466) (lf 105565801365676) (lf 105565801365676)) (lf 7047258149) (lf 878294296514854936))) (node (node (node (lf 2483200005) (lf 109964249989192) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222793) (lf 12617146428) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595147973) (lf 134152768012330) (lf 128106595147973) (lf 128106595147973)) (lf 8121147447)) (node (node (lf 7453250302387237781643) (lf 86871619387416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040468647) (lf 107761535320076) (lf 16040468647) (lf 16040468647)) (node (lf 1745107) (lf 8707908141265799938108) (lf 1745107) (lf 1745107)) (lf 3359007)) (node (node (lf 5704425491) (lf 123155906297886) (lf 5704425491) (lf 5704425491)) (node (lf 9076653868811560468630) (lf 828759098391920660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1663131) (lf 3490139)) (node (node (lf 1302559) (lf 116560447045686) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 130854501072956) (lf 12953575583) (lf 12953575583)) (lf 7047274535) (lf 107212585238552))) (node (node (node (lf 2617319431) (lf 123158389522528) (lf 2617319431) (lf 2617319431)) (node (lf 12550758539) (lf 6936606350433440595976) (lf 12550758539) (lf 12550758539)) (node (lf 7181279307) (lf 1098976177424842800) (lf 7181279307) (lf 7181279307)) (lf 2056435)) (node (node (lf 9961593089371192508422) (lf 819738703118647320) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1450033) (lf 1098971776962347020) (lf 1450033) (lf 1450033)) (lf 729111) (lf 3326251)) (node (node (lf 10268893331) (lf 8265096200508301541416) (lf 10268893331) (lf 10268893331)) (node (lf 94902964506261946789871642) (lf 127554355527716) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1843297) (lf 3342697)) (node (node (lf 1368227) (lf 12482871354) (lf 1368227) (lf 1368227)) (node (lf 175926223028272) (lf 6936741473815424745508) (lf 175926223028272) (lf 175926223028272)) (lf 1049465172316979368) (lf 13087604776))) (node (node (node (lf 40134926082057) (lf 6715389541134645952528) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055082509) (lf 8707601867903835865096) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300615) (lf 140753864359984) (lf 114912858300615) (lf 114912858300615)) (lf 140754267521214)) (node (node (lf 26939175854093) (lf 113259898847256) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 8707709956493916209164) (lf 1466419) (lf 1466419)) (lf 1108004269683425430) (lf 3350935)) (node (node (lf 101715094462601) (lf 8265042159511796252716) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227823600260169882) (lf 104465013653546) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1876163) (lf 3375485)) (node (node (lf 88859811120682653817520134) (lf 116561118134336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 7231970443788607258660) (lf 1614019) (lf 1614019)) (lf 7315742797) (lf 900819985864613942)))) (node (node (node (node (lf 1204363) (lf 12885426211) (lf 1204363) (lf 1204363)) (node (lf 101716705222823) (lf 1008919574282502222) (lf 101716705222823) (lf 101716705222823)) (node (lf 44535120453701) (lf 8560226090190170095654) (lf 44535120453701) (lf 44535120453701)) (lf 16443662515)) (node (node (lf 7379454317793297612932) (lf 113259361976336) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6936768500368374268044) (lf 78074720927756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750363153) (lf 134155989352552) (lf 53331750363153) (lf 53331750363153)) (lf 3293453)) (node (node (lf 936845489248256136) (lf 102265185058846) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11437512780695877238806) (lf 96766955749396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 761883) (lf 3490127)) (node (node (lf 10403094669) (lf 105565330604086) (lf 10403094669) (lf 10403094669)) (node (lf 35738356211743) (lf 12752191550) (lf 35738356211743) (lf 35738356211743)) (lf 15906709733) (lf 837759151089598488))) (node (node (node (lf 10000343173) (lf 1597516) (lf 10000343173) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 2097363) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147913) (lf 8707709972986590625834) (lf 128106595147913) (lf 128106595147913)) (lf 16577880247)) (node (node (lf 9887652990688889487364) (lf 6715389545532692463640) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11476983951) (lf 17181016076) (lf 11476983951) (lf 11476983951)) (node (lf 1744981) (lf 140753864474686) (lf 1744981) (lf 1744981)) (lf 3490079)) (node (node (lf 10182981044251920580612) (lf 819747496258879528) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115288604825) (lf 134152767832084) (lf 106115288604825) (lf 106115288604825)) (lf 6510321749) (lf 3440993)) (node (node (lf 10551960982613777367054) (lf 12214796342) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819325087) (lf 16376168516) (lf 12819325087) (lf 12819325087)) (lf 15638257831) (lf 878296495940796446))) (node (node (node (lf 11208302727) (lf 6715299469142098378768) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 1153002877594271752) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1062950678941237296) (lf 44535388921925) (lf 44535388921925)) (lf 208915397443676)) (node (node (lf 87420906365063) (lf 8264979098121896673304) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416572945) (lf 8707655913298387664908) (lf 35737416572945) (lf 35737416572945)) (lf 974919) (lf 3506485)) (node (node (lf 10671546515) (lf 11275272232) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559987) (lf 17181212708) (lf 105016045559987) (lf 105016045559987)) (lf 1585320401457348688) (lf 3342703)) (node (node (lf 3020234789) (lf 954865383637680186) (lf 3020234789) (lf 3020234789)) (node (lf 106115691389105) (lf 1153014974101405732) (lf 106115691389105) (lf 106115691389105)) (lf 7315742795) (lf 837764093187670060))) (node (node (node (lf 92918464454791) (lf 774698308798349328) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926672416781) (lf 8707628889501600137224) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405532717199) (lf 8707709977384637136946) (lf 131405532717199) (lf 131405532717199)) (lf 17248813248)) (node (node (lf 44531361882121) (lf 123155503644696) (lf 44531361882121) (lf 44531361882121)) (node (lf 837769598262853778) (lf 1099008060846604300) (lf 837769598262853778) (lf 837769598262853778)) (lf 8120901717) (lf 3506497)) (node (node (lf 972861642219094152) (lf 113261241024556) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575931) (lf 17181261866) (lf 4362575931) (lf 4362575931)) (lf 1892547) (lf 3506557)) (node (node (lf 127005875314855) (lf 109959216463944) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734412161093) (lf 1153024869706203172) (lf 46734412161093) (lf 46734412161093)) (lf 15906717924) (lf 1008906383028650038))))) (node (node (node (node (node (lf 90119) (lf 900827140340645946) (lf 90119) (lf 90119)) (node (lf 57727112241189) (lf 123158724870216) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 140753864261668) (lf 117111478853765) (lf 117111478853765)) (lf 15906668716)) (node (node (lf 92918464454789) (lf 100065222246416) (lf 92918464454789) (lf 92918464454789)) (node (lf 90673421184014633310388236) (lf 7010609499510527197192) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1071970524325265550) (lf 8560226096787239862322) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3252619)) (node (node (lf 79724190736521) (lf 6862963501421172195358) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094058533) (lf 93468018163726) (lf 4094058533) (lf 4094058533)) (lf 8120901705) (lf 3227973)) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 532541) (lf 107763951239216) (lf 532541) (lf 532541)) (lf 1990851) (lf 837759150552727568))) (node (node (node (lf 1089541) (lf 109964249628744) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 15033368672) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 8707655929791062081578) (lf 57729259970569) (lf 57729259970569)) (lf 16443654356)) (node (node (lf 10403029131) (lf 1008885489422041104) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 8707529812508821061644) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123159329751240) (lf 8560145037491505184828) (lf 123159329751240) (lf 123159329751240)) (lf 3522833)) (node (node (lf 12013707411) (lf 8265042151815214858270) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 107762072190996) (lf 105015777091751) (lf 105015777091751)) (lf 1810643) (lf 3473749)) (node (node (lf 14832607373) (lf 900819989085880374) (lf 14832607373) (lf 14832607373)) (node (lf 106115691405471) (lf 1999032) (lf 106115691405471) (lf 106115691405471)) (lf 15906676933) (lf 1008913529116033048))) (node (node (node (lf 13221601413) (lf 116559172272212) (lf 13221601413) (lf 13221601413)) (node (lf 10994736873683535806474) (lf 950373883201585212) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7969930299079227113608) (lf 8707908131370195288106) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 206716307161176)) (node (node (lf 11610988683) (lf 94568200896536) (lf 11610988683) (lf 11610988683)) (node (lf 12819161231) (lf 8707601870102859120652) (lf 12819161231) (lf 12819161231)) (node (lf 9003002018649834406084) (lf 1099008067020619880) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211559)) (node (node (lf 117108257235077) (lf 837761897721184296) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565532782744) (lf 93469494558756) (lf 105565532782744) (lf 105565532782744)) (lf 761933) (lf 3162467)) (node (node (lf 104464276177038) (lf 7600959380553625829434) (lf 104464276177038) (lf 104464276177038)) (node (lf 12819292319) (lf 17181769832) (lf 12819292319) (lf 12819292319)) (lf 66527500755017) (lf 13087522846))) (node (node (node (lf 13356032135) (lf 6715326490739862650896) (lf 13356032135) (lf 13356032135)) (node (lf 33538124898341) (lf 12349145096) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947084) (lf 8560136023695180660784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 208914457788476)) (node (node (lf 10671480971) (lf 105563317338136) (lf 10671480971) (lf 10671480971)) (node (lf 11879653521) (lf 936849886958714892) (lf 11879653521) (lf 11879653521)) (lf 2023641) (lf 3506487)) (node (node (lf 1253401) (lf 819749698234925100) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 103365233573926) (lf 103916399583387) (lf 103916399583387)) (lf 123709823844560) (lf 3424633)) (node (node (lf 1026915284316102818) (lf 8265042170506912530496) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 141300197728433) (lf 1153018272636338212) (lf 141300197728433) (lf 141300197728433)) (lf 15906726091) (lf 13087637548)))) (node (node (node (node (lf 1204357) (lf 1008913531397734458) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 14227767372) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276495052932) (lf 1153018272770555942) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040943823)) (node (node (lf 92919001391241) (lf 102264245534736) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915460059277) (lf 8707709954294892953608) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523155985) (lf 855787295641944124) (lf 44535523155985) (lf 44535523155985)) (lf 3514795)) (node (node (lf 114910844559503) (lf 6863008537417445982238) (lf 114910844559503) (lf 114910844559503)) (node (lf 169328817618980) (lf 17181032462) (lf 169328817618980) (lf 169328817618980)) (lf 14564368585) (lf 3457353)) (node (node (lf 1269899) (lf 837769591349788726) (lf 1269899) (lf 1269899)) (node (lf 12953559227) (lf 17181311024) (lf 12953559227) (lf 12953559227)) (lf 1876069) (lf 10939924496))) (node (node (node (lf 1409392645) (lf 1008916280780783688) (lf 1409392645) (lf 1409392645)) (node (lf 101716168319113) (lf 14161362986) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527523827993837576) (lf 8707664936990316838954) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 2023543)) (node (node (lf 13624270987) (lf 7084261376612771282968) (lf 13624270987) (lf 13624270987)) (node (lf 16040468651) (lf 96766418878476) (lf 16040468651) (lf 16040468651)) (node (lf 123159329702032) (lf 8560172059089269456956) (lf 123159329702032) (lf 123159329702032)) (lf 3424537)) (node (node (lf 1220629) (lf 8265096195010743402526) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 16375775252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1728715) (lf 3490135)) (node (node (lf 120958896783500) (lf 100063611813942) (lf 120958896783500) (lf 120958896783500)) (node (lf 12953575607) (lf 114361826410556) (lf 12953575607) (lf 12953575607)) (lf 15369543845) (lf 13087473688))) (node (node (node (lf 7231862348606289805445) (lf 15033172035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 134156258009196) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443753096) (lf 140753864310826) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1007731)) (node (node (lf 774698310208405636) (lf 819738700165857304) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071953479747289230) (lf 6494019602851450667020) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 729171) (lf 3162411)) (node (node (lf 2080579607) (lf 900812292504485928) (lf 2080579607) (lf 2080579607)) (node (lf 33539064487979) (lf 103365099356196) (lf 33539064487979) (lf 33539064487979)) (lf 794719) (lf 3178857)) (node (node (lf 352291) (lf 900822188109135930) (lf 352291) (lf 352291)) (node (lf 1441187619047702576) (lf 6936723459416915230756) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 128108474212521) (lf 837761900606865448))) (node (node (node (lf 22541666230281) (lf 8264852992934283558928) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723179) (lf 17180983304) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929465358) (lf 1153029268558086192) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17248936127)) (node (node (lf 7600770206283894702214) (lf 109961363914776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106114751766673) (lf 7231970430594467725324) (lf 106114751766673) (lf 106114751766673)) (lf 2023623) (lf 3506491)) (node (node (lf 1261056275853246472) (lf 837764096744439852) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9224227824150620029082) (lf 97867943788586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1892581) (lf 3539321)) (node (node (lf 1368103) (lf 8265069192104676802624) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151792) (lf 134152767963172) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16040943787) (lf 878304194132918326)))) (node (node (node (node (lf 1204359) (lf 954868685058244672) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 8265096221399022469198) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512007) (lf 7231970444888118886438) (lf 13490512007) (lf 13490512007)) (lf 1958095)) (node (node (lf 6198790635083801870468) (lf 109960827043856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103915460010125) (lf 1153049057083326472) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 140750106329148) (lf 53331750395977) (lf 53331750395977)) (lf 3293449)) (node (node (lf 114910844559497) (lf 7379535385880762466334) (lf 114910844559497) (lf 114910844559497)) (node (lf 34638307680295) (lf 90169885884436) (lf 34638307680295) (lf 34638307680295)) (lf 14564270233) (lf 3408207)) (node (node (lf 12550660251) (lf 837769594302578742) (lf 12550660251) (lf 12550660251)) (node (lf 1564735) (lf 16376021042) (lf 1564735) (lf 1564735)) (lf 7315693637) (lf 774708756306296856))) (node (node (node (lf 4630683653) (lf 113262784528460) (lf 4630683653) (lf 4630683653)) (node (lf 128105521225897) (lf 13154017348) (lf 128105521225897) (lf 128105521225897)) (node (lf 110514274869385) (lf 140749837778986) (lf 110514274869385) (lf 110514274869385)) (lf 7986896951)) (node (node (lf 1155085) (lf 711652312061558808) (lf 1155085) (lf 1155085)) (node (lf 12819243151) (lf 127552744914956) (lf 12819243151) (lf 12819243151)) (node (lf 1728707) (lf 1099008064067829820) (lf 1728707) (lf 1728707)) (lf 3408159)) (node (node (lf 1677893637) (lf 1008893186003435550) (lf 1677893637) (lf 1677893637)) (node (lf 106115288719529) (lf 1098975076034150420) (lf 106115288719529) (lf 106115288719529)) (lf 2056347) (lf 3318163)) (node (node (lf 10551960965571011592206) (lf 954863184614424630) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819325111) (lf 16376102972) (lf 12819325111) (lf 12819325111)) (lf 7449927719) (lf 774706000279396382))) (node (node (node (lf 2617368583) (lf 1335416) (lf 2617368583) (lf 2617368583)) (node (lf 15772115115) (lf 1152998479547695112) (lf 15772115115) (lf 15772115115)) (node (lf 5167996939) (lf 1153019372953288752) (lf 5167996939) (lf 5167996939)) (lf 2056427)) (node (node (lf 87420906365067) (lf 7379535382582227583000) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416605737) (lf 1153014972490792972) (lf 35737416605737) (lf 35737416605737)) (lf 680007) (lf 3391789)) (node (node (lf 10671562903) (lf 116559507521576) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550665770) (lf 129753378816036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12986944728738600517712) (lf 3178861)) (node (node (lf 1400995) (lf 113262180548666) (lf 1400995) (lf 1400995)) (node (lf 175926223011888) (lf 8560054952304818077732) (lf 175926223011888) (lf 175926223011888)) (lf 128108541313192) (lf 878301994438541356))) (node (node (node (lf 79791760605864921497911300) (lf 6862963493724590800912) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 1153011673687425032) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405666967755) (lf 1062950679075455026) (lf 131405666967755) (lf 131405666967755)) (lf 140753999085758)) (node (node (lf 26939175854089) (lf 8265096191712208519192) (lf 26939175854089) (lf 26939175854089)) (node (lf 3959873587) (lf 8781496932788888633356) (lf 3959873587) (lf 3959873587)) (lf 1777753) (lf 3375425)) (node (node (lf 101715094446217) (lf 109962706092076) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 127554758180906) (lf 1548349) (lf 1548349)) (lf 1876131) (lf 3391869)) (node (node (lf 12282306727) (lf 123158187999296) (lf 12282306727) (lf 12282306727)) (node (lf 1630403) (lf 8560136017098110894116) (lf 1630403) (lf 1630403)) (lf 7315693645) (lf 100066497495094)))) (node (node (node (node (lf 1335435) (lf 12886237248) (lf 1335435) (lf 1335435)) (node (lf 97318121824393) (lf 13825409102) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259986953) (lf 1153049059096592422) (lf 57729259986953) (lf 57729259986953)) (lf 16577880243)) (node (node (lf 2885787659) (lf 8265096187314162008080) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488486564) (lf 6936615359831718608908) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085573321) (lf 140753059119208) (lf 123709085573321) (lf 123709085573321)) (lf 3326221)) (node (node (lf 936845489248239752) (lf 837756400163045406) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015777091763) (lf 97866467393556) (lf 105015777091763) (lf 105015777091763)) (lf 1007691) (lf 3539279)) (node (node (lf 12684845205) (lf 900819986133090358) (lf 12684845205) (lf 12684845205)) (node (lf 34638576148511) (lf 13154844740) (lf 34638576148511) (lf 34638576148511)) (lf 16443580645) (lf 878304192119652376))) (node (node (node (lf 11074084997) (lf 13826023502) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034123400) (lf 116010826104868) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455598217) (lf 1098981674580410410) (lf 114912455598217) (lf 114912455598217)) (lf 2023655)) (node (node (lf 9887797105876965343236) (lf 6862963498122637312024) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040419495) (lf 6272631652368769122316) (lf 16040419495) (lf 16040419495)) (node (lf 12544200349672429731908) (lf 1153035866970128452) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3522847)) (node (node (lf 10268876947) (lf 100066832859176) (lf 10268876947) (lf 10268876947)) (node (lf 864792845495894168) (lf 140749837598740) (lf 864792845495894168) (lf 864792845495894168)) (lf 6510321741) (lf 3473761)) (node (node (lf 86441664369572064459407374) (lf 7822284280641524072506) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564859) (lf 17181474884) (lf 1564859) (lf 1564859)) (lf 16577781927) (lf 900809546275553310))) (node (node (node (lf 13355786375) (lf 7822104113566684741648) (lf 13355786375) (lf 13355786375)) (node (lf 26941055131685) (lf 90169080578056) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710789) (lf 134152768061488) (lf 59928551710789) (lf 59928551710789)) (lf 208915397443644)) (node (node (lf 9731956871) (lf 102264782405656) (lf 9731956871) (lf 9731956871)) (node (lf 11879686313) (lf 1098975075497279500) (lf 11879686313) (lf 11879686313)) (lf 581655) (lf 3522869)) (node (node (lf 12282159251) (lf 6863008545114027376684) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559979) (lf 93469628776486) (lf 105016045559979) (lf 105016045559979)) (lf 1585320401457315920) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 123157785346106) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744825) (lf 828759099465662500) (lf 141300197744825) (lf 141300197744825)) (lf 7315742763) (lf 878304193461829676))) (node (node (node (lf 110510650499207) (lf 6863008529720864587792) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538124849165) (lf 1153014972222357512) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071971074416656582) (lf 1098981675117281330) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3162371)) (node (node (lf 44533509398541) (lf 1008889887468552216) (lf 44533509398541) (lf 44533509398541)) (node (lf 1089973376620322978) (lf 1153051256375050252) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 5973385241) (lf 3522881)) (node (node (lf 972878684850667668) (lf 927836089292013612) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094124077) (lf 97868346441776) (lf 4094124077) (lf 4094124077)) (lf 1892515) (lf 3539325)) (node (node (lf 12282290311) (lf 113263120072776) (lf 12282290311) (lf 12282290311)) (node (lf 97926681079912863791333380) (lf 8560226089090658467876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130307833233580) (lf 1008913531129298998))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107214866579514) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1008916275747618888) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377182341) (lf 6567806593440074252326) (lf 125908377182341) (lf 125908377182341)) (lf 1957999)) (node (node (lf 92919001325701) (lf 819734305072136208) (lf 92919001325701) (lf 92919001325701)) (node (lf 103915460059301) (lf 7231970428395444469768) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 1153035865762168882) (lf 1712209) (lf 1712209)) (lf 3293443)) (node (node (lf 97316511015053) (lf 7379472335485979164702) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094058517) (lf 96766553096206) (lf 4094058517) (lf 4094058517)) (lf 5973286937) (lf 3342661)) (node (node (lf 3959676955) (lf 1008900882584829996) (lf 3959676955) (lf 3959676955)) (node (lf 4362575917) (lf 127555160834096) (lf 4362575917) (lf 4362575917)) (lf 1990819) (lf 878304191582781456))) (node (node (node (lf 872488965) (lf 927851487487967304) (lf 872488965) (lf 872488965)) (node (lf 101716705222821) (lf 14161182740) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874249) (lf 1098975077510545450) (lf 57729796874249) (lf 57729796874249)) (lf 134706416615636)) (node (node (lf 11476770955) (lf 9664659472) (lf 11476770955) (lf 11476770955)) (node (lf 11879669927) (lf 90169349013516) (lf 11879669927) (lf 11879669927)) (node (lf 114912791167120) (lf 8707718990081450033212) (lf 114912791167120) (lf 114912791167120)) (lf 3195157)) (node (node (lf 12013723795) (lf 109961766567966) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 114359142055956) (lf 101717107859607) (lf 101717107859607)) (lf 1810635) (lf 3490133)) (node (node (lf 103364428988556) (lf 954863182198439990) (lf 103364428988556) (lf 103364428988556)) (node (lf 12953575611) (lf 2097336) (lf 12953575611) (lf 12953575611)) (lf 15906676901) (lf 10200834072))) (node (node (node (lf 11074183301) (lf 116561319755860) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 134154580099132) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560226109437932765320) (lf 1153049059365027882) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1693419988264484952)) (node (node (lf 9731940485) (lf 774702706844860440) (lf 9731940485) (lf 9731940485)) (node (lf 16040386703) (lf 1153011673955860492) (lf 16040386703) (lf 16040386703)) (node (lf 8117540287063797563540) (lf 140753864851564) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3227943)) (node (node (lf 14295408773) (lf 8265006128515753967656) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 96768029491236) (lf 1531963) (lf 1531963)) (lf 15101305045) (lf 3228003)) (node (node (lf 855771350710796430) (lf 7822320309438543102010) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564831) (lf 16376496236) (lf 1564831) (lf 1564831)) (lf 66527500738601) (lf 89620801847326))) (node (node (node (lf 7305658333200028598407) (lf 6862900443329807499280) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 103363220307976) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806735) (lf 8707709976285125509168) (lf 61028331806735) (lf 61028331806735)) (lf 17249034479)) (node (node (lf 13892706443) (lf 864774699392434200) (lf 13892706443) (lf 13892706443)) (node (lf 12953460881) (lf 1062950676525318156) (lf 12953460881) (lf 12953460881)) (lf 1777815) (lf 3359035)) (node (node (lf 1261021641035644936) (lf 7379535393577343860780) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 138001394393259) (lf 16375922726) (lf 138001394393259) (lf 138001394393259)) (lf 140752589652184) (lf 3449251)) (node (node (lf 8412490009117514285188) (lf 109964048269376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695665) (lf 6936777502612443775012) (lf 141300197695665) (lf 141300197695665)) (lf 15906726059) (lf 94568939716652)))) (node (node (node (node (lf 1335429) (lf 12483584058) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 116556286296140) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 846777896155971622) (lf 1630279) (lf 1630279)) (lf 1958123)) (node (node (lf 110511187435657) (lf 864770298393133072) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915728511141) (lf 1153029265873731592) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412361) (lf 882808893406216252) (lf 53331750412361) (lf 53331750412361)) (lf 3547567)) (node (node (lf 97316510998665) (lf 7379517371482252951582) (lf 97316510998665) (lf 97316510998665)) (node (lf 169328817618964) (lf 6936723447322287325198) (lf 169328817618964) (lf 169328817618964)) (lf 14564368537) (lf 3391821)) (node (node (lf 1532059) (lf 7822257256844736544822) (lf 1532059) (lf 1532059)) (node (lf 12685107373) (lf 12349489202) (lf 12685107373) (lf 12685107373)) (lf 7315726437) (lf 13087408144))) (node (node (node (lf 2483134469) (lf 13423108168) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 14161428530) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485861384) (lf 846777896424407082) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8121147507)) (node (node (lf 11476885643) (lf 7379409281792660979736) (lf 11476885643) (lf 11476885643)) (node (lf 12819243175) (lf 12349177868) (lf 12819243175) (lf 12819243175)) (node (lf 696403) (lf 1098986073834946620) (lf 696403) (lf 696403)) (lf 3490073)) (node (node (lf 1677893651) (lf 116558836432926) (lf 1677893651) (lf 1677893651)) (node (lf 9076653869361651925142) (lf 17181081620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1728667) (lf 3359067)) (node (node (lf 990895282450497676) (lf 113261912113206) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12953575583) (lf 127555966140476) (lf 12953575583) (lf 12953575583)) (lf 9003074085041038983332) (lf 83570937061400))) (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 17181868243) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 828760199782613040) (lf 1663051) (lf 1663051)) (lf 1007723)) (node (node (lf 1171471) (lf 8264961083723387158552) (lf 1171471) (lf 1171471)) (node (lf 1071961176731369614) (lf 6936741460621285212172) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 729159) (lf 3244331)) (node (node (lf 3691192343) (lf 11274911784) (lf 3691192343) (lf 3691192343)) (node (lf 34638576115755) (lf 107763145932836) (lf 34638576115755) (lf 34638576115755)) (lf 778319) (lf 3211625)) (node (node (lf 417827) (lf 954865381221695546) (lf 417827) (lf 417827)) (node (lf 175926223028284) (lf 6494019616045590200356) (lf 175926223028284) (lf 175926223028284)) (lf 128108541542600) (lf 954870334661230632))) (node (node (node (lf 40133852274697) (lf 86871082516496) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964941) (lf 6272631650169745866760) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929432590) (lf 1099008063262523440) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140754267586798)) (node (node (lf 1187857) (lf 900803496411463704) (lf 1187857) (lf 1187857)) (node (lf 106114751733905) (lf 7674692288364302270476) (lf 106114751733905) (lf 106114751733905)) (lf 1630359) (lf 3522875)) (node (node (lf 84122774184073) (lf 105564659515436) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150619963546) (lf 12349423658) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1925349) (lf 3187075)) (node (node (lf 10846928731713944436742) (lf 113262583201856) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1153027620231119024) (lf 140749837729828) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15772246187) (lf 900819985864507427)))) (node (node (node (node (lf 1335431) (lf 1008911880586788928) (lf 1335431) (lf 1335431)) (node (lf 101716168335525) (lf 116562057658446) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486430125394151096454) (lf 8707709970787567370278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16577896691)) (node (node (lf 7379382255801213173892) (lf 900799098364952592) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304812884133) (lf 1153051256106614792) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388905489) (lf 134153573433412) (lf 44535388905489) (lf 44535388905489)) (lf 3178765)) (node (node (lf 792713258540826760) (lf 7822257243650597011486) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11437260579116744491030) (lf 91269397528596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 761931) (lf 3440975)) (node (node (lf 12550627475) (lf 864791189114060854) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244535) (lf 17181327410) (lf 35738356244535) (lf 35738356244535)) (lf 7315693605) (lf 878296495538143256))) (node (node (node (lf 4630814725) (lf 116561319460940) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289417) (lf 15839420524) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035271) (lf 7231970447087142141994) (lf 128107132035271) (lf 128107132035271)) (lf 7986798647)) (node (node (lf 42332338626571) (lf 92369177608216) (lf 42332338626571) (lf 42332338626571)) (node (lf 16040468623) (lf 129751768203276) (lf 16040468623) (lf 16040468623)) (node (lf 1990867) (lf 140753864458300) (lf 1990867) (lf 1990867)) (lf 3440927)) (node (node (lf 5704458261) (lf 10604183582) (lf 5704458261) (lf 5704458261)) (node (lf 106115288719513) (lf 1153018271562596372) (lf 106115288719513) (lf 106115288719513)) (lf 1126020867216195738) (lf 3375457)) (node (node (lf 10551960982613777399830) (lf 123157516910646) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911309471) (lf 17181409340) (lf 105015911309471) (lf 105015911309471)) (lf 16577798375) (lf 774708756708950046))) (node (node (node (lf 9597689991) (lf 1597560) (lf 9597689991) (lf 9597689991)) (node (lf 15771984011) (lf 78074452492296) (lf 15771984011) (lf 15771984011)) (node (lf 13893197963) (lf 846777896827060272) (lf 13893197963) (lf 13893197963)) (lf 2056379)) (node (node (lf 9731956875) (lf 837753098675372056) (lf 9731956875) (lf 9731956875)) (node (lf 26941055115281) (lf 828759097855049740) (lf 26941055115281) (lf 26941055115281)) (lf 974931) (lf 3391797)) (node (node (lf 10268893319) (lf 123156577386536) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 130852890460196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12986944728738600517712) (lf 3342701)) (node (node (lf 1466531) (lf 8265096210403906191418) (lf 1466531) (lf 1466531)) (node (lf 106115691421881) (lf 8707628904894762926116) (lf 106115691421881) (lf 106115691421881)) (lf 128108407095464) (lf 837764092583575587))) (node (node (node (lf 79791760605869319544422404) (lf 7379472327789397770256) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538393350157) (lf 1153012773199069192) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858267791) (lf 134152768077874) (lf 114912858267791) (lf 114912858267791)) (lf 137455464202430)) (node (node (lf 44531361898505) (lf 116558433779736) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816619585683) (lf 1153029266142167052) (lf 102816619585683) (lf 102816619585683)) (lf 6510288981) (lf 3408193)) (node (node (lf 119309428007049) (lf 900814491527741484) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575931) (lf 129753781469226) (lf 4362575931) (lf 4362575931)) (lf 1925351) (lf 3416479)) (node (node (lf 11342766215) (lf 12885884992) (lf 11342766215) (lf 11342766215)) (node (lf 1663171) (lf 8707709969688055742500) (lf 1663171) (lf 1663171)) (lf 7315497005) (lf 107214598144054)))) (node (node (node (node (lf 1597579) (lf 12885450816) (lf 1597579) (lf 1597579)) (node (lf 128104984289447) (lf 123159530176596) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874309) (lf 1153051258119880742) (lf 57729796874309) (lf 57729796874309)) (lf 16846315699)) (node (node (lf 2885804043) (lf 116557896908816) (lf 2885804043) (lf 2885804043)) (node (lf 8707655931444491223180) (lf 6051198665889813790732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858284177) (lf 134156257788012) (lf 114912858284177) (lf 114912858284177)) (lf 3293455)) (node (node (lf 1204243) (lf 105563719991326) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 12349243412) (lf 101717107957927) (lf 101717107957927)) (lf 614427) (lf 3375445)) (node (node (lf 12684845197) (lf 7822320307239519846454) (lf 12684845197) (lf 12684845197)) (node (lf 1432179320012849182) (lf 13960151120) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 15638241477) (lf 864780748853870616))) (node (node (node (lf 13221568645) (lf 1008922875703066708) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034107016) (lf 134154579902500) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906181) (lf 1153024870108856362) (lf 128107668906181) (lf 128107668906181)) (lf 2023607)) (node (node (lf 9887797121270128132100) (lf 774702703892070424) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819193999) (lf 6493992581253686394892) (lf 12819193999) (lf 12819193999)) (node (lf 102762089264516544363790356) (lf 140753864523844) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3178789)) (node (node (lf 14295408787) (lf 7379535391378320605224) (lf 14295408787) (lf 14295408787)) (node (lf 105565532897448) (lf 1098981673104015380) (lf 105565532897448) (lf 105565532897448)) (lf 794717) (lf 3490145)) (node (node (lf 87421510402190) (lf 8265006138411358617658) (lf 87421510402190) (lf 87421510402190)) (node (lf 12819325087) (lf 16376266832) (lf 12819325087) (lf 12819325087)) (lf 15503777959) (lf 1008895937332641822))) (node (node (node (lf 10134610055) (lf 83572547584016) (lf 10134610055) (lf 10134610055)) (node (lf 33538393350187) (lf 91268592222216) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928820162629) (lf 140749837828144) (lf 59928820162629) (lf 59928820162629)) (lf 208915397312572)) (node (node (lf 10671497359) (lf 837753101628162072) (lf 10671497359) (lf 10671497359)) (node (lf 12953460909) (lf 1153018271025725452) (lf 12953460909) (lf 12953460909)) (lf 974871) (lf 3359031)) (node (node (lf 10671546503) (lf 7822239236948668891180) (lf 10671546503) (lf 10671546503)) (node (lf 103916399648939) (lf 96768163708966) (lf 103916399648939) (lf 103916399648939)) (lf 141302345474257) (lf 3252619)) (node (node (lf 95119098552453) (lf 1008908579166224442) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744817) (lf 6936768495413189017636) (lf 141300197744817) (lf 141300197744817)) (lf 7449960491) (lf 954870334929666092))) (node (node (node (lf 92919001325703) (lf 7084369458605781860368) (lf 92919001325703) (lf 92919001325703)) (node (lf 59927477723173) (lf 6936768480020026228744) (lf 59927477723173) (lf 59927477723173)) (node (lf 936862535504150670) (lf 1153024870645727282) (lf 936862535504150670) (lf 936862535504150670)) (lf 3187075)) (node (node (lf 44533509398537) (lf 10201530392) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089971177395601554) (lf 140753864065036) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 6510288969) (lf 3547567)) (node (node (lf 7969822186296669536392) (lf 8265096202707324796972) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499771) (lf 12349472816) (lf 499771) (lf 499771)) (lf 1990891) (lf 3383707)) (node (node (lf 8486322021408760414342) (lf 8265096218100487585864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 8707908128071660404772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 130307833233580) (lf 12215148598))))) (node (node (node (node (node (lf 1106053) (lf 954870335869190202) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 13422755912) (lf 57727649128487) (lf 57727649128487)) (node (lf 954873085387358340) (lf 6936741474914936373286) (lf 954873085387358340) (lf 954873085387358340)) (lf 201218077835366)) (node (node (lf 110511187370117) (lf 7084387473004291375120) (lf 110511187370117) (lf 110511187370117)) (node (lf 95119232770189) (lf 7674692286165279014920) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 1153051258925187122) (lf 44535523156041) (lf 44535523156041)) (lf 3326211)) (node (node (lf 114908697059469) (lf 94568603549726) (lf 114908697059469) (lf 114908697059469)) (node (lf 3422855189) (lf 103363622961166) (lf 3422855189) (lf 3422855189)) (lf 8120901657) (lf 3408201)) (node (node (lf 1302683) (lf 11543707692) (lf 1302683) (lf 1302683)) (node (lf 499757) (lf 129754184122416) (lf 499757) (lf 499757)) (lf 1597603) (lf 878307490117713936))) (node (node (node (lf 2483101701) (lf 954873083104755784) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 950349691261059092) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485877828) (lf 1153018273038991402) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 134706416615636)) (node (node (lf 13624254603) (lf 6346391613663047041048) (lf 13624254603) (lf 13624254603)) (node (lf 12819243179) (lf 91268860657676) (lf 12819243179) (lf 12819243179)) (node (lf 123159329751184) (lf 1153025970828460092) (lf 123159329751184) (lf 123159329751184)) (lf 3375385)) (node (node (lf 12013756563) (lf 10603823134) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 129752305074196) (lf 135802102669479) (lf 135802102669479)) (lf 2056413) (lf 3539285)) (node (node (lf 120956615032972) (lf 1008906378532192310) (lf 120956615032972) (lf 120956615032972)) (node (lf 12953575607) (lf 104466221613116) (lf 12953575607) (lf 12953575607)) (lf 16443547845) (lf 10939990040))) (node (node (node (lf 13221666949) (lf 15033172003) (lf 13221666949) (lf 13221666949)) (node (lf 10994736881380117200906) (lf 950373883335802942) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262138234951729288) (lf 1099008062859870250) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 206716307046488)) (node (node (lf 11611021453) (lf 6863008534118911098904) (lf 11611021453) (lf 11611021453)) (node (lf 855780697633505422) (lf 6936723446222775697420) (lf 855780697633505422) (lf 855780697633505422)) (lf 9003002018649834406036) (lf 3309863)) (node (node (lf 954846693886673028) (lf 105564391079976) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638710399027) (lf 97867541135396) (lf 34638710399027) (lf 34638710399027)) (lf 1843421) (lf 3309923)) (node (node (lf 303139) (lf 8265042167208377647162) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 17181802604) (lf 1581121) (lf 1581121)) (lf 66527500509225) (lf 107212987891742))) (node (node (node (lf 1122313) (lf 7084261372214724771856) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 114358336749576) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 1098981674983063600) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17249034431)) (node (node (lf 10671480967) (lf 900803493458673688) (lf 10671480967) (lf 10671480967)) (node (lf 106114751766697) (lf 134152767766540) (lf 106114751766697) (lf 106114751766697)) (lf 1728711) (lf 3391803)) (node (node (lf 1261056275853262868) (lf 8264979109117012951084) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 7010609527555859234970) (lf 17181229094) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 876647) (lf 3473785)) (node (node (lf 1026913085091496068) (lf 12885524544) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 869299194305118384) (lf 1153019372147982372) (lf 869299194305118384) (lf 869299194305118384)) (lf 16846282987) (lf 107213927415852)))) (node (node (node (node (lf 1597573) (lf 13087752250) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 15033172044) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 140749837746214) (lf 5302198343) (lf 5302198343)) (lf 16040911055)) (node (node (lf 110512261177481) (lf 7822284257551779889168) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390243469) (lf 8560226073697495678984) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523123217) (lf 1044938479991849020) (lf 44535523123217) (lf 44535523123217)) (lf 3178761)) (node (node (lf 114908697043081) (lf 100066161770526) (lf 114908697043081) (lf 114908697043081)) (node (lf 169328817504276) (lf 7231970431693979353102) (lf 169328817504276) (lf 169328817504276)) (lf 15101272265) (lf 3490125)) (node (node (lf 10671579283) (lf 8264979114614571089974) (lf 10671579283) (lf 10671579283)) (node (lf 12953559213) (lf 103366038880306) (lf 12953559213) (lf 12953559213)) (lf 7047258181) (lf 107212048367632))) (node (node (node (lf 4630618117) (lf 13423370312) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 1728696) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614661) (lf 1062950678538584106) (lf 114912455614661) (lf 114912455614661)) (lf 8121147495)) (node (node (lf 13624500363) (lf 8264852997332330070040) (lf 13624500363) (lf 13624500363)) (node (lf 11879637135) (lf 103363488743436) (lf 11879637135) (lf 11879637135)) (node (lf 942163) (lf 8560226102284798001212) (lf 942163) (lf 942163)) (lf 3522841)) (node (node (lf 46730922074131) (lf 954849990474891294) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651826838) (lf 8707601874500905631764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2056395) (lf 3391835)) (node (node (lf 120958896734348) (lf 8265096208204882935862) (lf 120958896734348) (lf 120958896734348)) (node (lf 1581247) (lf 129754989428796) (lf 1581247) (lf 1581247)) (lf 7449944167) (lf 83570937323544))) (node (node (node (lf 1006706695) (lf 123156242038880) (lf 1006706695) (lf 1006706695)) (node (lf 102815948431499) (lf 76974940848136) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302231115) (lf 6936777509209513541680) (lf 5302231115) (lf 5302231115)) (lf 1007675)) (node (node (lf 43432789811215) (lf 100065759117336) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176731336846) (lf 8707628891700623392780) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 974937) (lf 3309867)) (node (node (lf 3691241495) (lf 113260972589096) (lf 3691241495) (lf 3691241495)) (node (lf 67623924949035) (lf 114360215797796) (lf 67623924949035) (lf 67623924949035)) (lf 778271) (lf 3309929)) (node (node (lf 1351843) (lf 1008908577555447866) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 828755800930730020) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 128108541542568) (lf 1008913530189774888))) (node (node (node (lf 40134926016521) (lf 92368640737296) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538393350181) (lf 6936714436824497684488) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644899552838074382) (lf 1153051258790969392) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140754267586750)) (node (node (lf 9346855575561) (lf 10201169944) (lf 9346855575561) (lf 9346855575561)) (node (lf 864788446778294416) (lf 8560136003903971360780) (lf 864788446778294416) (lf 864788446778294416)) (lf 2023575) (lf 3244351)) (node (node (lf 101715094462613) (lf 900814488574951468) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224218816401005428890) (lf 103365502009386) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1990885) (lf 3219847)) (node (node (lf 10847144904496058220550) (lf 8265096213702441074752) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 565315) (lf 7010609514903689986084) (lf 565315) (lf 565315)) (lf 1941613) (lf 900819991971561526)))) (node (node (node (node (lf 1597575) (lf 1008913531800387648) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 123159127523406) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 1153029267886997542) (lf 1646665) (lf 1646665)) (lf 16846332147)) (node (node (lf 7379454313395251101828) (lf 9664299024) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739076749) (lf 140753864032264) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395921) (lf 140750643200068) (lf 53331750395921) (lf 53331750395921)) (lf 3244301)) (node (node (lf 936845489248256140) (lf 8264979101420431556638) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11437512784544503578646) (lf 93468420816916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1007709) (lf 3457359)) (node (node (lf 12550627467) (lf 8265006136212335362102) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244511) (lf 12617973820) (lf 35738356244511) (lf 35738356244511)) (lf 6778560549) (lf 878301993096364056))) (node (node (node (lf 9463472261) (lf 123158389325900) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 1999059) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614601) (lf 8560136020396645777450) (lf 114912455614601) (lf 114912455614601)) (lf 2023667)) (node (node (lf 42334217707533) (lf 756688308335345688) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819194023) (lf 16375709708) (lf 12819194023) (lf 12819194023)) (node (lf 1728659) (lf 8560226103384309628990) (lf 1728659) (lf 1728659)) (lf 3473695)) (node (node (lf 5704425477) (lf 94569274638376) (lf 5704425477) (lf 5704425477)) (node (lf 101717107875993) (lf 1062950677062189076) (lf 101717107875993) (lf 101717107875993)) (lf 1810525) (lf 3408225)) (node (node (lf 10551960982613777399822) (lf 1008906380142968886) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819325111) (lf 16376119358) (lf 12819325111) (lf 12819325111)) (lf 15638257863) (lf 774706001822973982))) (node (node (node (lf 10134560903) (lf 6346364587667236257808) (lf 10134560903) (lf 10134560903)) (node (lf 8633913990596238000266) (lf 81372987424776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1053955576127045770) (lf 936849889374634032) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16846250171)) (node (node (lf 113809185431691) (lf 7822257240352062128152) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416605713) (lf 6936768482219049484300) (lf 35737416605713) (lf 35737416605713)) (lf 679959) (lf 3424565)) (node (node (lf 12282175639) (lf 1008898683561574440) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 16375906340) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1585320401457348696) (lf 3162479)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (node (lf 141300197744829) (lf 1098971778572959780) (lf 141300197744829) (lf 141300197744829)) (lf 7449976939) (lf 837764099630121004))) (node (node (node (lf 84122371432583) (lf 94567664025616) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477755949) (lf 6936741458422261956616) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405666967695) (lf 140749837844530) (lf 131405666967695) (lf 131405666967695)) (lf 17248821441)) (node (node (lf 26939175837705) (lf 954846691940007960) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213631667) (lf 1153049057351761932) (lf 133603213631667) (lf 133603213631667)) (lf 5973385289) (lf 3440961)) (node (node (lf 828746454143238280) (lf 11543347244) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738222026797) (lf 16375955498) (lf 35738222026797) (lf 35738222026797)) (lf 1990887) (lf 3441021)) (node (node (lf 100616656707719) (lf 13422395464) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613893) (lf 1098981674177757220) (lf 1613893) (lf 1613893)) (lf 13429720636300764741676) (lf 954870335600754742)))) (node (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (node (lf 101716168335497) (lf 1008922872817385556) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 828759099868315690) (lf 44535120437257) (lf 44535120437257)) (lf 134706416615636)) (node (node (lf 5033287691) (lf 954842293893496848) (lf 5033287691) (lf 5033287691)) (node (lf 8707709976289488486540) (lf 6493920523659648335884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573265) (lf 140753327554668) (lf 123709085573265) (lf 123709085573265)) (lf 3326223)) (node (node (lf 3422724115) (lf 900806791993557022) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 103364025614356) (lf 101717107957911) (lf 101717107957911)) (lf 1007643) (lf 3391829)) (node (node (lf 12684796045) (lf 8265042165009354391606) (lf 12684796045) (lf 12684796045)) (node (lf 106115691405495) (lf 15570763880) (lf 106115691405495) (lf 106115691405495)) (lf 15638241445) (lf 107212584878104))) (node (node (node (lf 10000375941) (lf 1008922877850550356) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 950373882396278832) (lf 1400875) (lf 1400875)) (node (lf 128107668971721) (lf 8707718980185845383210) (lf 128107668971721) (lf 128107668971721)) (lf 1693419988264484952)) (node (node (lf 9887797121270329483268) (lf 7600833261072361553944) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040583339) (lf 828752500785184780) (lf 16040583339) (lf 16040583339)) (node (lf 12544200349672429731860) (lf 8707908152260916215888) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3326245)) (node (node (lf 10268876933) (lf 837761894768394280) (lf 10268876933) (lf 10268876933)) (node (lf 105565532897432) (lf 140753864130580) (lf 105565532897432) (lf 105565532897432)) (lf 6241820749) (lf 3514795)) (node (node (lf 104464276209814) (lf 105565599039546) (lf 104464276209814) (lf 104464276209814)) (node (lf 12819292319) (lf 129757942218856) (lf 12819292319) (lf 12819292319)) (lf 9076870068535266164902) (lf 1008913529518686238))) (node (node (node (lf 13355835527) (lf 684626316250775568) (lf 13355835527) (lf 13355835527)) (node (lf 26941055131661) (lf 93467615510536) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 7010609521500759752752) (lf 59928551661581) (lf 59928551661581)) (lf 1711434935858593852)) (node (node (lf 113810124972175) (lf 864774696439644184) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686289) (lf 6936777489418304241676) (lf 11879686289) (lf 11879686289)) (lf 103367511432038938879508502) (lf 3408183)) (node (node (lf 12282224791) (lf 8264961094718503436332) (lf 12282224791) (lf 12282224791)) (node (lf 103916399648923) (lf 97867675353126) (lf 103916399648923) (lf 103916399648923)) (lf 141302345441489) (lf 3375481)) (node (node (lf 125905692598437) (lf 12483231802) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557171377) (lf 8707655926492527198244) (lf 106115557171377) (lf 106115557171377)) (lf 16040960235) (lf 1008913530458210348))) (node (node (node (lf 110511187370119) (lf 7822239221555506102288) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403915789) (lf 1153018270757289992) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071971074416656526) (lf 8707718984583891894322) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3195139)) (node (node (lf 10035389073414974177288) (lf 92369580261406) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1089973376418857106) (lf 81373390077966) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 8120967257) (lf 3178821)) (node (node (lf 972878684850667656) (lf 116559775957036) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094124077) (lf 103365904662576) (lf 4094124077) (lf 4094124077)) (lf 1925315) (lf 774708755769425936)) (node (node (lf 1384489) (lf 116561655005256) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 1099008062457217060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906717868) (lf 13087719478))))))
set_option maxRecDepth 524288 in
private def p22218 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12fa6c9cd931b09382e1db8d5c8d630e5c66f86f30dee1df43b286b10ec63614704c4d11c0f13743214e058eca13743b186429c0706d46b283d09c03023467b4dff99f2069a6feccf30ec137ee04080770041034e0c381bd01b2034c0848d8f02f135c62a584ff0a7a35c2694c4b11a5137e60b38d5919b11cf639e873f0ed21b9a080c10105a237de1d783e69beb151c6e1867709ca1592373c6310c851b7e18b83550dbe1dd43734df3895a13e42a084be9a83350418b46dd8efa1b7238fc71f0eea37c63b086429b3315246cc4d79895a14e46bc4def8c8635066a086dc8e531df439484de8c7718dc31d85889bdb370c1d88deb89de19ba693c4b11a4d364e35883791b2537a61818b489af714e46bd46fb8dfa1bea6f3c6f30d4e0f340b38d9d86e636726f2c153078a334a6cfc73d06f2367a38bc75b0e2d378e03681689bc318c466d4ddf81ee2e2a6eec39f1bb70e2c1f343a9830e0ea26ecc0a30041375e0af83bf19a5375607180209ba713bc6e8c3a319b936d637986f90efa1cfc358873d1b6a06d26cacd9502961d040da86bb8dfa1aea370c7650dc1373e39c8dcd8eca1aaa6e5c547098d359e6b381b49b3f367c1e64dc98de61be43be873f0d621cf40da85190aad0f2e37983ca9b8f0ee466e4d61877235826e2c5330cdd06060a6839b0301370e1d88cd29b5736ac35841818a02152c0c281810369370632986510b111ae635c8d9f079d36fe32a83bd0ce936f606f847c898f12c42634dbb82be334a261c4b10985177e39f873c8b33177c2cc4db982460be20c0c18102cd36de32a83909b6b13442ab4db38c2619d26d8c60d0c2216226d7c4ad026a12fa6d6c64f06f219726bec3831af936ae3be873487530ea40af81be9b530df432e40d982ba03620c8c19101a606f26d3c547035135de27d84ad1aed369666a8da3879a368639e8d9f8e7e1be26cec12b0351366e0c98cdd06d605640af82fc9b3305040d44d97876a057c66e4d958a02155a6c9c77d0de60f326c8c1850c9e153c0a782f307360d5437387750d6606d26c7c13f027600826c6c4110891362e678865c9b131dd43b94d8789f612b42a081351aed360e27d84ad0a72360a6c2c54f072e06140da4d83826a35e26c0c2f3061935fe392873f0ef21972383c71f0eea1c1a6bec65d19e23352390c7650e4135ee25684f51af312fc67a8cd49aef12fc0b38d758e3e1dd43544d73877619ba6b8c65d0aae33c667887729adf0e641e6854f0de61bd43be87750d621dcc668851f0cb935b639f86b89ad7190c6b4c73d0e7e1da26b3c3cd1acb1ac43be86f2865b055c31e832c9ac70e645cc4d6182a633720edc03503b5357e285854909891b0628381688b7b01cc360876d0d1d16ee2de85bb09e1357632a8d5b8c7a19ba031c1d10b7a018a6acc7691aaf1cfc3564cfd8b36173a2fec59d19fa17422ccc5990bf90a2e0e980a50516095a6aac1c7069a099c1204d538afa17ea10ec5990b7208742e746cb83aa1b2a2eec5dd013a090a6a8c1470a9206aa6a7c5b7088535361f7845f07fd352e0ea861905f918760ea861d05f934fe69f86bc9a9316843104d47882600826a2c50b09e1018e03181fc8983011c2604195832e06540104d43882e34ca6a0c77d0ebd19ee33d80048cff19fc0024ccb839e332a346c1690d1a1aba0f3c1cf0b3e079a3aac1cf03cd017e02f84f088170fc420541e1839e010414981e08cfb176c0e5867c8ea716a40f1c1cf03c519f604d845f0cf91b2e0918d228cfb17dc3a9867d0d96090a344c6890ea934fe3b686c08d8b073c02485ab03cd1a0e34186c49a7b09042ed86d10e9315a434487488483176c12045e38bf217862f085e30a6934ee0b0832e9a7316a469bc1cf1a6d07a60e781e89a6f01040f44d359a5e1a52699c3f1009216ac2044d31839e167c0f14d2f8eda1b2a696c5e50bf934ae67c81ac8d331ccc34c4d298a16349e2a484c69a4b1a5c381c75d0e05348e30c82fe9a43026c13680bc9a3f073c0f04d1d839e01242d581e49a3717b405782569a331a5405e47458d061d142b446038a8a14242b145ff8bfe15b43014d178396014c0f74d158efa1ac2689c6190c49123e689848f112e121c44c4d13912627dc24589fa9a2307540c4818d05fd123e24a848f1411343e02885b103dd343605785349a1702ac29a4d0987a2341e3b187650ded17562ea89249a0b1d6c3854d038a1e12842b140d981b233fa2eac8ff0b8e24d22e9c5d50ad6174a680c4b10a1213c267fc187037933f621e843109e1112e0c88020888b112c270844489830fc426085a7081533ee0e785ab03d1179e2f485e70a6933e60c4818b004133de289817e99eb1cdc679c7750e3d33c63ba873688c3113c2304cef969a08945c14719954a0894555468b8d161c62676c49b08221202675c411093611f2674c6550ce1339e31e86550cea0da6160836c86c7195430e82fe83031ac43be86a682ef06042728176815b0d8c056825686cf0da4299836699cb16bc2ee860899c705640c781c499c3166c2e64cdf86ea0f3266ec193037d336e179831699b3141c3214cd18732334266bc17902f6022c19e4cd58a9613d429c855699a7061c0df4cd1829e06d22a9c53b0a96125c28085528147028c667c0a70a6933362c0856d199701140f44cc982460bf2663c1c703b5) (q (ReplayFast.packedGroup 6 0x102a76ec3f50a693b6e71b8d6919a93b6629c831e9b5736ac66a4ed7830606ca76ac39b030a1cd468a81b49da7169469b4ed19ad238da767c65506d536ce3248db28a3b033c28e846a84a7094c1b64e85819e06ca35fc631029a3a12307c7050d7d182e307860b0b113b362ff8bae882b10542784ecb8ee2196273fc0cf1cfd3b26327872a89bf191c26f87688ddb0d54376877a9d8f1aec3b54ec58bbe155a761c6170c413b063b78e69828214347344ebf8caa19d275ec41108f53aee03e815502f11c2628d84628c8b1ccc38486449d7302340bb4eb789c613bc0bc4eb589de05ea759c40f08cd39ce29c84f509260fe47394eb181c6039c0104eaf881e1d8a756c7330c8d3aae04581768323054c0c880d91b1d3aa63188e149d4f054c67f473b8e2e1cea752c33d02fd3a8e1fb84469d430e6c0c281b49cb3055472c451d8a3a06ca6f0c39b1bc1034e0a980d28e5f1cbc3034e9f89d6120a74ec4b1098a069c0218e888d5f052c06786af02cd3a6e01c81a69d331c7c25f4e978086102274ac54703551a160af83bf037d17662ec86849d27188c5e24daf8a8236ba748c34507213a3e0a58763819e1d8a746c6550cdd3a2e38b86b69c0f381c0b34d759aea0592744c0a301953a1e31e83c10cdd3a1609a8df89d0700e404a47078e0e12ea6acce811ab238da23cc5e708f2115a740c14d02d139fe20784689cfb16842fd4e7b8a8e340a0adc16102b539e629c8cd519eb33d425d4e778a6619d273ac6dd1bc139ce25e8cf30e6e0c7a670c59b19c215de2bb86209ce303140d74e6f821e37fe2a38dfe9cdb05640104e6b8a02156a734c5491ccf13142638dfd8b4e1022314cdfd0975188e314856f0c45399627d85411be312fc6bb8cf309ba37c2731c5470ac5393e22784689b9314742344db58b22331a396c539063e33d425f412982b204a2342c6850e59106e20d87289afb07cc1974d3b83ee34ea6a6c1f3047534f669e816899f7012467d4d3d9b9a1ce42ad4d0f9a2a1cd42ad4645884e13643224467889e119a3bec04708111dd606e83b48d031a0434b476f807200f4262476d82c21d9602d84f082b7056c01047638a9a393a3aec1cb1a791c2e29e870a8eb314f46be47578a9637223a8c54b1b691d1e136867c8e87010467d41db8b2e076a39fc5931a991bf61048d0e8483072c12041b78a9e06da0f6c1c903d9156e2a5855a83df07240f742438396090a122c1cb0489091e0e5824687f70fbc1fd43fd87de0ff21ffc3ef07fd11a62a68468897712b425d45598a9615620ddc54f037506ce2a781b28373153c0dc446f8a9a11ba236c54d08d9119e2a6846688d7153423546ed8dfa1bb236dc6fd0db5148639f852089bf1cfc26f46a18e7e1a82340c75d0d0119fe3b7867e8e031dbc38046a58ede1a92399c7650ec51b5e3b286d68d0f1dd4343470d8eea1c3236ac7750da91b4e3ba86d28e571df439546e58efa1b92378c6f10eb11cc637887508e0b1bc4382469d8e661a72349c7330d2515a63b685688cf71db433d472f8eda1d5a2b4c7430ad11cb63a385688a431cc4290472b8e5a1482343c72f0a41137e39584de800b1a1c00246818d020012730c5b103e307240f845558b3618820dac14f0a9e06d218fc54b0aa9049630c8125063e0bf272fc1871cbb054c0df4e378c623362668c54f19a138762898e369b7307546dc4d5f8962357a2eec1cb0bb9348e0ea8d2286c707541b140ad83a602b2094c4b7025107960e781e483fb07440fe44c989621322262c4b10989115e1fa8456880f0fc4203440987e2102220ac3f30829095e0e9825685ff075417f430183aa0c0217ec1d505f90be60ea82f885f7075417d4cc983aa33221dac3b51c39346e0e98d1a9cb703140608e598042363c0a881789caf04ac0d34e558786057c0e24e538a7235da728c0d90182040c010815919fd393e0d9851d08d139362808cd50d1b1a343a04e4b81ba064c1dc81c09c9315dc2e74e47826a35da722c549018a05140d34e438a9206a40d58145027a3902215c5c70855390606080209c7f10442784e3d87ee110a718c7790e1f1cfc3874d738e221de2356c6551ae510ae0388507085613740b486ad0e7e1da4323475b8a0e01c42e38e308aaf152c2ab470b89fe38f2215c4b10a0e171c71f864509b61d9c3b4875b0e7e1c2c356842b02ca0fdc09584c49c7f141c03885c702d235643224e3d8ee6197271dc54f029606d2384c7650e1138e66e781648d571aac3b286f7079921d603888749c6338c40b44e3782a602340bc4e35878219d26dec411093a36f2719c6310c8912f625684bc9c07153c7014e3189ba1912342c0050e661a126cac54f1b2938be0a581669c5b01ac0b44e2b82ee38a60bc81570679389e221872589da05e2388c73f0e491a8e37e86a282d71df4388416582d613440b246af8d5e153423586fd0e3538966e686f69c471bec1e94d678a9e359a3b9c64306570cac3b94d65872e052c1e68d651b0933b63098cec9c43337c6d48e1f9b121bd2673c3b70326339c70e4df98a0e37e270ec15f032607126aec3b71ab9386e1bc8e198c9e35c270bc2c506860cba6aec6791ab9385627f8d6b19a90cae3ba876086530ca4277832a9c27052c6bb4e118e6e1dd43b98da98c9e36a2707c14102ae14340bd4e0d8a4e14a41b544bf895a) (ReplayFast.packedGroup 6 0x236247bc5c911ab01cc349874e91a71224459c44f08d50c563d683151d4119c629786708f5f057473646e381ba0702319c4f90a0623a2308c3891e1904de07481c0813f0ce40d08611013e04dc37186328e3f1c7c25d47ad829e3782371c63109f215043b946338a8e231c31946e18cee2f22319c4f90c62190c3b08cf30cee3bec3194635826a3c52319c5411b5e12ec46983f911a917660c484570a6904de30881a11216151c4638333026e245417986770aca138c311837d0bb20f54337865105f632122ecc1a918f6062417c43159ada1b8a09bc5470342231c4eb8611029e027c31882f3030a0e6c18b86e31ada06d204fca210672068430886230a8e231c48588f7013d04c60c481a8813f12b479087af0f5a237445982f3030a0e6c2a785410c9e0df41aa86e90dd61b9436b86e11ada14843b88d8106160c5418b81bb0cc204dc09886330c6a027c02985950bb11846199861113660ce446881350342242c6b446118cee0ccc0d0890b0c222c7c1d78f18963f151c2b284e307aa188c6e28547118e26342b284e30cde194432982fb1ded242e2a3818703520f8477c46118342151c30888c7831a0e2c0d448a9963e0c0c589461183420ce419986230c220ce419988a9118e23de09a8b2a91530ce4199864f06fa216c45488f707ca0f7c65a48f786fa0ce419988f711720e3c5d948f786fa151c12c88f7035206bc633818b03120be463d830717ee010414b81e9196615b41308257187523de1f08bc891532cf41ef838f16663c5c45c485b826a32f2308c90b1152193c1be8135167a0f7c1c78d7f1665068665c81a10c22216c19c833311e635dc7848f33121623dc4544f3386660ce442d86111aee3c24479812b1af232f44664f2f818e0a8a784c9af131a3bfe327837d1ae135de19c861111e60684311833310b636e409586311dfe053c4b38d770a7a1dcc6fc88d69aef27543ae837d1aed3bfe31888f312ce3bf649589151deb14f43b94c85990a24526f6c5210ef135fe78b89009aef0e6c77a4cbd829615046bb4cb98cee188c5e44c8585e6322256fcd7f097d259e3188f048b97095c16086530ce90b1625f8efd0619068619c885b1b8605640a380450c460ccc6dc82c503423b92162c33910b60ec40c381c11b8613bc0ac8147008a00fc56f80470072003c00684e50c22188c79183331b7204ac784837307c237b42b286490ca623cc12b82c512ce14f42a0897d0eba172a4b3c6610ef21ddc38886d7097e0c343ae870b1972312c318834d13191d764ea82f3135d0b161f08ded0c92370c272856506e60ec40c381c109de2b7c1998db90eba32144b382f30589259e4e785f512cd1d763858c8919722bf46018cbd189618b4317827f0b2a0fbc1a6875c990b257c2fa89a68c230ce442d83330c22264c46889b3190313ec47bc5411b5e1c8477f461190b60ce4095861113b23c5446e461185e6184236cc5f50cbd184632786230666216c6dc833902561844790837d0db223dc4978185073606041aa8a1f0dd219dc6e6854711ee159427981668db30df42a08d8118f61b641ea8711190212fc1cd84fb1165184619c83b1030e370c0e084ef02b2051c01f80450c222b7e173838f053206ac29382c10ce91846095833915be2314308898095bf0df419c8dc302b2051c022803f0072003c006833310b636e42e5461189f63cba2e5c2e1058a2b7c627827117c90b160c383b10382037407482e11b8613bc27283e1034215946f686730c220b146e082390b96123c2548c849e6336044ee4f2f9b023bf46d74f299e523cc47978c2104f62b2a798c25b04e209bc5664f2f84c6099456b4f299e522f7455e826917993ca67948abb04ea2f42796c25b04e609bc61c4f2b84c6099c6324f2984be09745604f27808a3c962d481e89e13061c7844f23801200640a34e138a72384a773cee702cd23ce27f88f29e43053c0a688b291e713e428388f2887f14fc25f4435887e10d427845b78b6e16d42784f1f8a7212fa78dc26304de309a14bc5a5052e07a2729c14d1ca53c0639c814d1e013c4e0a681669dcb2ecc7898b929ad3234448889b299932e9c1ed8bb494ab13e444fc53f1d31226e29f86311d3112f61fc84bc90ff190c42fcd69063d216e19c838b031a04ac19983a50caa3bbc1b68cc90246186c0a3866f0cea00e401f83e50cee06ac29b82c1022a188c42d887f113e2214772885e90b7045442d887f94aa03c65c480f1156d216e78d885b113621fc78ec5071dd93c6e732885c9e330b841f54f17870e13e42a084bf0e4e1c8436d8777061e09cc33049118a823b946bb814b12213c562a08ee49e270c0c5ab4f118a82150c5064f0f8a8e1592786c3a11e1709241b64f09837e06ac0ac8f07807e051a782c4f91e07150474c4f019b9a059a77fc7771b513bf638886d897730fe45dc4d8186fa360277dc50f0ac93be62b283d509ca06fa54ccd8915313bde0d483e107aa322465c834d18960a2c0d347738ee636a277acc8107aa31ea54cc65d06e606a252aca9914aa03dc5824ef38732053c3ab83cc9de3024419b815719ed3bbe0c68ece9ddb14f4768ced10aad3bae20181451abd3b7e76f84409dd31a242fb4875926e01ac43a4ee79b9a1ce466a4ee5829a35da771c009012935361708d4c9dc3332417e81ad0032002c0654edf807a))) (q (ReplayFast.packedGroup 6 0x1f7627a84f909ee214422088308fb704ac1f880991e760dcc1c787dd0fb6193c2a0865d0ef21c4425f84f90fcd3cee7ad800f0ae207a479d8f5d8afe15c42fc4f5b8b06007c17f8ee49e77003c2b882eb018e0e3c14f82a30eaa0ce40458f3b07cd3d662a186590cc6146c1b98463016606923f1c8390bea1f8a7abc38b031a0e9476740998a9202627aac5090a8a130a7a9c3f507e6127c070847c88830fc41f985790ae2143c25084410886023c2e74f519c2a38327a7c3f10b0615c42868e738c42130a396c4ff108220e43968e73090a3d2c4174f4d87e20fcc289844699ef068467b41d783ae383413e8e14985f3d246178273183d3d2612d826718b11e8e3d18be4906712cc1f988258c7a3d22411c8230912124c41248239066123441140998a1a02627a5c3f107e6023428984429e7b08a479e44c58a9213127a4c15709e13d1e06b845508f90d4e2a284c486a30d4c28f83509e8b04ac0a08df31259196e32d85170cc515962a385649e8713fc3964d0f9a1e06e27a0c1d503a60dba37ec1c90df93cfe0e982570afe008279ec59f0082079279dc2bd022907b669f81ec9e6f167c117803b03c9088e1118f369e7316e40fe47478b261d1a79bc5b900b207f279ac5db048517de2eb85f69e671a6405c4f318bb63bda790c09d048507c602881f09e3316bc2e44f1780a616cc0f74f15814203aa76cc4f51db13c360f78f098b923bf639886c88acb14442b240bb805e0fec69280ba9df3096c0138cc69def026c1214eed875a1b8a766c0c7034939c617283e69cdb39b44fb848d141131ce5f4830718e539b6244849313f5394e276843902f113f627e855a9ca31434040814302f1390e0a085490a1a131426385a71c8a069c0608409011a39640bc4e4195ae2f7413f8c6485130a246d540998282131201cc039013138367208e0d159a099c5604e0d84da3832720caf117ea099461c4e159c2a09a413d8bd49c2b2b3c1318ac29c1b09fc5e84df18082347a5ffc09f06812f5e5eb8bff04c22f826f0cd1b0bd602b429a4dd5810a01f40104dc5844e347a643c9dd05e626da5f3cc5317ce09cc6434dab8b4a078a6c8c5450a1215926bfc85d092e23ba6bbc4e51b8535ae29d831e9ad3140424c806d0ab633266e78e8098f717040d04c67808a01242624c4f8a92130a59ec7331c6d2c7e2a488c6941b141c0b349d9831a06aa216c3f70859261665e88bd19a6061c0e0814502ba37524c0c6210b4e13124aec0d91c850fae1d883ea925f00fc02184c4922315240a28e7080f301e406d81149217061c0d548f399f2390a225ccbd038607040ae844a9197035406d8020917b15246698cbd030e13940ae81c1034e1314050804300410a5e0c58189010601e401041af80820a5a0d2c1a50a5206ba42cc64f0cb9210e32c80b70e111d7628085568cc3031472843af832607020d0c4e509da111a0accdab0369027e0ac875d0672027c4798843034214e409a8df083431d7442181590672027c47983330342233c46d85390cc106860d083af108605643ae8e150c563a320d0c623075e1d74421853902b20ce404f88f303420ccc1f083e5031a231c0d28e0d05e2242c42c80c71196190c3b086d519e6362425d8911117a0e1c633830b04e61e82488c45d0cc60e1c461490b863e1ce439988d98c86232e31888ce90b33aa4465849710b1235e2be862490870ce404f81590eba0ccc42188f3074a0ec478486311dfa0c5477688d6915323644548307060a2d2a46ccb1b171e0c245a348c185820712421c339013e0564479875d03420ccc311853d1656155c5e487370e720f846c48733176636a43218387061218c44ae8b57131a19540c6836d050e0692330c6310ee505663308333034226cc460815913b20df4179884307260f546644843997a0be45c783e1172905660c38843108a0e2c4638dd1074605640d2852702ba0dac0e0836d05fa2834054856f0afa008406489810c020e1c2fa8bae9183198419981a10c4626cc49788af13b20e2c0c688c70a4e2834460839306da09244c083870bea3b32460c3a5176d22be1be8d908cc30ce40d0875d0cc222bc6bd8623031a0e2c46381a50a4e2ecc184838716ae23141d2828706d922be0d08c7a8db7031472046618eba14e427a81a106720ccc31188fd026a36bc39387210db61ddc3308e53132519861be864f1b022cf4187866107be0e3c599827312c51d7604f81a106720ccc3ae89b711f622bc50f8135122122be50f84fb026a213c42881870c4636bc39386db1e620e2c6e883a302b2069459e815d03820e1c05089850192008241ec387031f17d43d04129831e04a23d1c25b189d05660ac8dd08f43190c19586628ebb027c0d0833906661d7446687a1115e0c5446c8339013e0684311838b031a231c5d98527070e3c3446047a18f461e8441e890b1ad2236241ec18707160e8c6e881a50c4607040ae815916562ecc0508021061201045ab475d813e06841998b1f0eba31ec41e883f125606341c583a31ba2069431181c102ba05640508021176603241c3897c8ebb31ec495875d13aa35a6311837d17262ecc17c83d5197b05646694c85830e06a263dc1350c462caa58fc09f0666052c58f8d87187726bc18a89d4963f027c42d818d0716188c32a8bb3070e3c344be49159ad6155a485c8cd05e6) (q (ReplayFast.packedGroup 6 0x24c408c890f059222c21cfc5a90c410b261d585070a86155c7c787370e7224b46c487331b9a07e46d48e07123204ac7de411992623c74458400582320012099c367063a0b22002c00511f104b61998d3a800b20f44da814b1c8e287400289db07160e7a002c14b0a0e211c425854f0a8606143278da90ee61dc43bc877709aa18bc3168d151aae1ccc29081b302ce05a4267845108a6013c099812d00ce17040028d4d0e9217144aa483d8a0e150c318831513b631fc41e898291b3184c33a852f08ff11fc24184110955046646c84ff0a86155c39b873919e636246e681f9023204ac25f8fb511ea36a446d839f873e06342a484b10c7a19546868ebf1f7714d42f38fba9f6b04ac7174d0d8caa34341b641198a8613fc2ab87371b1207e408c8da911b63ed40d28b1f1bba03140638623116a347c46181d916ad3ed62a184ff0aae1cdc6c48da911b621746bf88431eb331fc46141198a8613fc2ab87371b1204640fcc37307160e3c0fc8969047b17d432d41f98a8636a208cc63d0756052c2a184ff0aae1ce46e687371b121cd468a81f9034a0314063823d02d2019c7478549163e06a40c18533036619bc06683e5023212146d48d890e1a25a42fa8f589d1f17fc3118fb70bea2f1211ec3e705da347c7178b9706122d220fcc54309fe155c39b8d891b52052c2a184ff0aae1ce46e68fb503f20ccc58f888b1e5625020fcc549096218f41d5814b0a8613fc2ab87391b9a1ccc39a816b1a2a1cdc7de888b101e203424b8f2b0c86133c0b48843128213642e0806700da25a469d82e71d1e08f411d89c913a6077c0ee81f90a1634ac6e08e3f0146056a7dec549096218f40c686551d7e06b41b685350bd602947ddc61308ad3ed67da8fb99f1e275a7dacc7f0bfe3ed47dbcf8f12fd3ed62fa8623070e32ca73cc54309fe155c2568e790e6e362439a854f0a860614327872b0cb3116c32c48d989fe150c2ab87390e6637347da812b1c5e23627dac54309fe155c39c87330dce150c27f85570e6e36244678da91f1e264458f89b09087362438685430bea210a7d9ce2907ce0aac75f4fb19a66132272dc08d0a2606947b88e5a9f5f220c3d6888a9f5b1214224457b8a2602347b8857b02f13eae24988929f5312fc4eb4fa78a1a3da26a6c3331a993e9629d875c9bbb0ccc1768ddc9f4738bc6e7875c9f4305047348f9f8ede05e27cec18d018e0e340d54f9b8656133a7ccc3831f2f0f346b386f50a3e3e566c48f93870619727c8ce1f0cb53e3e7af84dd1c8d3636287849b1b1933b606680cf19da274a7c6c44f019e06cc74584689acb0dd46b2470987020b5c1e945178a2e1c22723c53f1c8d3e2e09e814500413e260e98dff014a0082783c1a91e0e06aa785cbdf1d02308a63fc3bb0caa31e60c6838d1e1530fe0c580c3035530ae6158c3f18fe0d2c6524c2b98f230e41a38c2a98f30d341a48c789f0f095c2b681e89f0b12c479145d9803212dc2ec462989f218a2156c2b1055a19d272cc4e51cb13d3606d81fb1e992ba664b8c9f08be2ba27c1c4e309de18f466b4eb59b5a271a5ebcbd71d6a09cc12d8c469d6b31b41338c249c53138c75a4aa38a2602347148eb8953f149c29981a68af71674289808d018a396c2b9857b0816173c0d04a9d95462a741398a9e8e4b13843924f4d882601922cec08d0fb63d32224c449088616742054f818a9214347b746ad8cf21ab27bfc51302f205ec048833c8e0f1c1c6a24f7d89f2190a7bdc5130132050421d81788e0f144c04c8141086605e2320c4ad0a7e1a1a213c707084d133e32084cf0c8d3de63188d9c9d9313e46f68f6b0c623d6c4c84ded8a9e27240c28dec8c5318a43234def830a3b223d6c6311bde1eb26f6c53f095a27ec3278ded1b51394604c8f691ca237f27bbc6311ed53dd60ab808b066e05fa63dc4f90976191c1fb8c7a9afb0f0431e8157066e35f26f6c44f1bd93dce1cb839910f53dc60aa807f02f13dbe04c81411ed2169c0d3892f08113db6128824901953dae2818f609cdf14442a38563010201dc7374f698282349a46bc56d11ad3d9e31e863705f9367627c87a11b3a3c127b2c50f0936158a7b1c5f5120d3d862a183f90e3d3d7e2838135113d3d6e2a183f91b5a35cc25d4f3b893e3cec27085629e77038430984809e5f127c2b184e109ca11f429881bc897b14fc25e415d82ba0484010407985c601e22e5c0a90b953cae2838e2c9ab3141c6ac40ab8a4a02aa77bc25f1ded3be61058ef89ca713847294e8184b63caa73cc4f51cf138ce2838e329b8b141c7404daf80763712319c5070c65076e27d8dae838f071c0ed473f805e1cfa1a9c50906a51ae635c81b69a8b12c46a24eed9a2a153c3278d85030a135c3954e7382be061c0e284b10a9211e629a80ab815611e25ccc3f10b0615c42a48e72908b2e641e48b7c8dc7061c3714829830e3bb2402c2eb1e5d198e1f880990b0615c43138805071e0bac06383e7034a0e84331480587e202642b8857f0c02160c31387e319391f762fa8c9c8fb715e42b885ce8337066c0cc8e0c8cc71f6c09583f101320e1c41488070fba150425f87210eee198c2fa8804905304ac1f880991e7621144148543106920a61f880991b521de42ef8829107e19dc2b2482987e2026427f831f090a3d2c414849310693cee2a0864f15be) (ReplayFast.packedGroup 6 0x17942fc46e1878e001459b86e09cdb17d44bf4e5b8c9e2b7a723c37d176538f62fa8f509c3b052c6fc4def8a8e066405185350196127c22b4dbd8ada15f43104d5b819e11a249dc93b1a91353633b8d3b8756356a59bcb370c45349e2d3804308152cde48a8b3699eb052c7424b37878e00124c0c63d0ce52576327885f1d95255668d80a50ca714d43298256927715bc2be85f8922b19dc6c8489f98e62cda44dc5030f41217e2a78dee909713e428189fc909307645f545a58b4a07a2423c6311bf120f605280ca861f0e1c41681d90eee1b5c187424f849e0db2416c5f5070e196a402c5a90ea91f761ef8ba48e931524396cd291f611c1e61e8c2704de2f62369c4111a891a8e0ec8bf68cb31524322c9811a4d18a62e3853f07f218a22ecc4d50c85171605482ce85370a6c065457b871e3b322a9c38f100914862ec802088b3193c22c449383a60a6a22cc37f0db107e61d28e8c832317d405b8462800b00140fc8453103627cc40f8493025605040c889f108b22242249c4ff0a76397c0a9818709260c7c39c8733078626643188f7f1efa3e044f844938926125c4f28e1d1121114e0a98dc283f300140fc88e313e6114c4f28dd7133213fc29d865888a700140fc89f311c6114c4cc84ff0a763b42229c00503f227cc29d88e308a604ac320445389fe14ec2ab8f8f0e7227c43998d291abe169c321862b07863b0c739867483f30ea422981f911f226d450185070c6214847af8a1d0a9205143514521875226d431885431ec2287458f877313b507e60fc86310aa613fc2e2863109fe061c29086430ed2177c6b58493092e20b4417895d1125148627f853b0da507e62bd855309fe14ec1d489b1134215240a28493063e1cdc6c483a90ffe1ff46d481f913221484485457b8aa6191427f853b0af61524369c8f513fe196671b849310bd19161d489b10a9215ea2a9c4ff0a760b241d485531db623aa2a9c4b909fe14ec32c445388a623e43228a1d0a923bac2a986a3875226d471b87611b12212442681f912160ec40ae4553909221342a94645875226d43188f5e8a430e8c0aec18702ba334a229c4ff0a760ea422985210af604ac32286310c861d843b486d51b12177c6b58497030e07e44858829007e04ac3c5878d1b02222c1d18dd102bb0704050815c8c8b0ea4467864189fe155c39c87331b9a381a2bdc4ff030e06a42bd86310b8b190c3b08d8903f115ee1d487fd0ffe26c42a9c3b11179148627f85250a9223d44d88e370ed2177c6b58553091222746de8a1488a712e41d4862317fe2e8a156cef1154504067bb89e4800b040400289f309fe14ec48e8679055a26640ab845313ca124c164831f13e21ce404c85490a1a050473483f70ede19140be85c7066e251a229c1570c7a1c1c70589bf1cf227c2156c631000a27cc27f853b12290406002810111c505ee23389ec820300144f98fa50e6e362429d86791e3a26646d48e0b137d00162a18005020224c427f8453055a243c19a81571c1e24b416489250a2638040bd886d0256116624b8f4288a713fc3e187c10ec21da46798d890bbe35ac2498497124a21b40fc8f451cb50ab631884ff0c8504062298101066a383c31182ad071e17fc3ee898288a713fc08083351c1e188c0ab854f0a8618f4156838b071e07e43b887790bbe1c446b58493092e12242298e01139227fc0c2864f095a12ec22c872a88a717fc2a1845310ee226428985f5149638fa156c3350c7a055c1d5832f065a0f9c141813b06c60ab2229c4ab08a62274164889288a7125c5de42838c7a0eac0ab8335034a05dc0bd851308a507ae0a085c503490406080884d109226d4318831513b60e2c0c68655074a36641b68a1d047e13e47b08f7d1e0a280c3b0812b0da6069472d80b30a42228419c895518fe260c2fa82d503b20a0a080c54309fe04041c581f90ef2177c3888d6b090a125c2448faf03d604ac09d8141027e1cb47d483150af507ae27f81f90ef2177c6b58489090a1ddc399871103d602642a4850d1ed23d3c2d386210b0a390c0c4818b033a37ec08d83df02ed07ae27f85430dce26c432c89ad0976144c04684111c79040627f8543020207ac095813b028204fc39686411ad6121424984890af618c43518513011a1124208889f142915ee32c89ad0af610447a346a38c6213fc44f89fe8af71ff432c89ad1bf6144c208844883d713fc2a181a50b8a07ac35186310e920ce4321857b0ed2177c6b58493062a27223a4c1a502ee04346fb46a38ffa1ffc72d865883d7069427f818d0caa0e94777836d05e2148419c857b0cb218c40a786430ebe1da436e85df063235ac0f58e6d05ca184c07082ce8cb326c416489a0820313fc2a18101025605043208d6b092e220c44d889c8c831cdc39c8cf30e6612fc37389b08203069408085c5813215242868f691e9e366402185a71cd218847b8858519f104062a184ff0aae1d0435187390e661cdc67981a50166188c51b85c51f5e125c5de84ab094e144c08086430c5618c471f89b102e231ea080c17700ce04022e2cbc9031a19541d2836d0a420ce41f28643099e2e2431586311d7e24ec15d820716c914861d28fb288a700dc1f3832f021a086c02c809688a33624679854309f212ec32c86408593124c1fc8cf5063d040624b810082333dc467c4005800a)))) (q (q (ReplayFast.packedGroup 6 0x17ac2588eeb1d1218e405b85f515c918e631c89608c37195431e83b70cea181463f860d0c2617ac2c488188bd71adc7db458986e6143c0c6814b0a0e151c2588b990a6a113422b801b0b1204ac50686031b9a121437b86af07a60b5c4bc445580f205ec22a83c88bcf31fc43b44558a8e39ec3c6878b0a1e19540c68a450c7a0edc7c78675113a12c477588190a6a11542f3838d08ae17fc43b8e89015e17d4459888e879305ec03c871314960cfc4f48c7f01da19540c6854707763bbc1e48ee10c3619d21e4c65506da17ac30982510556129424784570a6a28fc52383c91485292e32a863d076e19d40768613094a123c3018623177925762a38f9c8e2701e432a817b031a151c4ae833f13d229147ce81ab018a1c4c7a249e9871a27a2522c639110527a62ff8ba10776358c7df49e18a12372a4aec0790caa06342a3863d076e19d44ae836d0bd631fc3098251055617fc22b85350962188c7db89bb948a290413b8a4a92bb01e41db8373071a195431e86750c0a141c4ae88770a8620b42fa86130ee21e84247889902d61364233495d8caa0edc31e86750c1a184c747830d831a052c2a384b11c8a14d47af8457025602bc50683710d520bc436a830c91672ad412f8b748887143c208849b0885223e1c285f51f220f4a40ec3f31a8d1c5e6c4865a8b1312c40c685471a520d4c6de856b0802162476186190a6a0dc41288456847b0e1411e46b7905a387c384417b8d6e01e40bd86230e2e0cfc5d14717831a151c1db8eef05ea3c1a35bc07902f61adc40c8717133120662a3818d0caa12c429a83f51dd63d04287863d076e115433a8d0d06da17ac22b4717967a1ddc7f246b782f601e47ef8717031a1adc095889113ca141c0a581670d521c342a3818d0caa12c429a844d092a150c0c88fe28e2f19540c685471f3a06ac4b685ff018a0e1c2fa8cb30c461c4e6f786028d6f151c0d685618a1224bc7af417b80f20e344b68373031a141c2a3817b1cf6143c32a881f11223f7c2a185f5105a12c477587a10ef214d4318870f089a26640c8848b0ac105ee03c8507071a25b40bd889102961adc4f2417b8caa0e344b683730a0e150c2fa882d0f421dc43bc862b09b218c40b587111332076c1db89f10cea180c3028485093e05ea35bc49500da210c40c4569893610442878edf1b191486119834288571bdc1e8424d8c7a38d203cc56900f235947dc40798ad212c42848b9900f23bac126842b0a863f241c9863902963594283899113a633b431e844f0916020c45984690c0a136433a86430c923e543b0442b9aca18e440684551321093673d8d651115020e389871b1b121aec7c9851f036501e62b480791aca150c0a5888b13923f2431c806d092a0e4c4c886c10c7a1a9c3548d1502d636247578f931b66274a03cc5690c06127c24285091e1e2e646b285430296151c40689c913a63f2431c842b089e103c1c98991128218f440e80c700f2020c06680d508d23e2c38b81a70d6e3b5a041c0c700f20b8c0f985471fae0454167824b049a020c3328520903b0e4471e896890331aa40b444d38a9e134a2b0c81b08aa27b2269c44f019e122c7c681b309a61a1c359441382b618f420944558c7a151c71f8411093605840ad856119f2115429a866508f515a67e685690a86052c2838f8f1376223c6d487730ee21de43bb84d51aae1ccc42f81690c8e113c033806d0b8227a46c689e08ad3150c0a5850712ba17c42f98891103226fc40e8da90ad21dca7f4c0cd19d525764df85090a86052c283818506fa36a43b987710ef218ac68a8d571c76059c1c9812b06a6372c2d38ec30cea141c309895c9f9b3f347efcf8f13e13f362838603093e150c4df89ed1b523f343b945698ef21ddc317862d1aae1ccc2b481691e56191c3a5806d0b913f6e24f860292bb150c3d084d513da113c4ae89be9fa704d456f4fa58c7a0f043394f7784b62fe271ec5ff1cf6151c2588d910c0624447af8fa51fa619d46f7860d03563ddc71e4fd38a6619940d589550222041c1664def9ebe142425885471bde15b46de8e97098516f637e80510b7938761cb8fd291c33e441e645778cf219ba0c7cfdf031e23340a786e11fd623820c7cfdf031e15da31cc3991fb60f34318814b1c6e18e470e418f8296141c3708fe90d5a31fc3158feb12be150c1c1818e9fd70e647f04fe98a0e1b844cb86310c863f9e3b08d891fcb20b47f1cc7f12d93f862a18f989fbf15dc7eec6e11ab93f6e59e86f69fb30dcc1e64fd783e60b8c1634fd5889e05ac39584d308cd3f4e1cc898e9fa315cc2c286209f9f16a47614fcd889e13547e5c85f0ee107de00981f702c2348c19845778dc227cc47c8d6513b515ae2b585769f93052c7cc4fc782b6104a376c6ed1b513f162b885830c413f0e5cc892f19f13f0664c85c713fd3efe2fa89609f7b16ec0fe4fb38ae215e42e64d4189f23a62228c54f030a193c2284639860a3502197c32f065218e417f45758282026473481eb007a0f840bb423b8ada15d42e7408f811e08ea7d8c04303593ea609182fe9f4b3c9c6998f549eef062c12b4f5f8a12372c6fe83529ea310ec3b784088827104c6a2430386062faa7a3c38f0bfd3b1e71b8ec71d4107ee0fd83309e8b188c5d14ed1831a19541b64ecb8c22032a742c2e107cd39ce3098ebe966f) (q (ReplayFast.packedGroup 6 0x12ea0efc06f0a8e03c40d6853f09f23ebc441818d0c623de474c85f5025606d443b41ad83be020c037854701e213e42888563035a0c3c3148f5b12823dd4445430f9126127c6f641ad8c7a055c27c85110a8e158c24283b71d7e18140d6862907f23d8425d84d90e3a1c8c0b58d0508ce10a4033817f066e21bc24f894e835b0634242854711260e0c24f895d13f625cc2fa81ac83bf01bc2a380f10a7e12b46818f6511320e0c22781df11163f2c30d41df80de020c07888990c7a14442a38563090a06341db8ebf0c0a06b42fa85e6835b14fc6ce865b09b21dc40b5846681e306b407881de850f113c22a41df89f2020c03785110a8e158c24286e1133218c418a8643137e1d840c684f919e6210c21f896d025606d61c681a8835b1b8425c806f010603c4311863d02ae13e428885470ac6121451b8ba309e20cdc20680ab137e061422887610c8613747c6894713da18a424d89e481e303c418781ad0d6226420d6c30f01e212e431186b707062ecc1c6896081e312e403780830c4618f40ab85110a8e158c3708ba3146e0cdc27880ab01e2174c5e081ad0b8e1ac44a041ad8d622722078c40d0a7e13e42888563090a3d9421b8179025612fc74c871d09ba34540b58d850ec6274a055ca370c7a03b40c68655076e14d475f85e9015611c458484d708ae0e3405182ef01e101be2f981df00de020c0d6863107320c3c202849d0a06190c3af876b0c8e345437d81b5079a060c1b98286893b1ac44e3440598fe06342028503095e190c16b876b12fa1bec7ec8286880b1adc4b8430f87320c3a0d6c5f300de020c370849d099626bc31f80991cd210142a4850d0282131c3fc87fb0359132e24e85f3133e140c03786e107f212ec67987210ec21ddc321862b0d5a132a25dc4f90a7e12ea2f9c06f093a17cc70e863f029e3f8403746478d622752187c14f0c6213e429f8e99061e190a31fc6b1131d17ce2f9849d03be01bc04186e118fe18fc32382d712fa02640a08d290d5a100431b86208c8f053c1cc863107760f4470186f30dea146428f86dd1b120c5c1788eef06e619722f9c06f03be31fc2f982d7130517ce27c849d03be01bc2f98c7f0c7f1adc4af449d9fba01bc35889da885b135c29a4287813239a42a481411f61063e143883c80df1b840c789970c6201bc40b881501060c544de842d13de3f9c7be442d8a2602647b485a7035b36f431d86ac831f020c0ab806f0a261b840ef818f1aba26f20c7c5431b521dc431e816b031e27bc31184ad10be113c4f58e3f0cf229320c7c4b11a8a38fc206818f13d501be0ef86e113c61254281808300de251424e89970c620c543218f61137a1d844f7818d1086152428681411cd225b4497838d035901be24a850300de171c314864713de1d9c04c8d050859176631e83b71d7d12766be8082861f1d7c3b586dd0df60c5c18283cc83bf077c45042ad8a2605047758f7101320fc431f41df800a020c37081df0256050409f82ad0a26023424e830f0e26020c0ef814114390c3e187853f09f212fc39087770c36276a265c61b131d0c3e2a789d51426150c32781850c36113c3b887770e561ccc26585d8855b077c09586e1055a0c3c389ca550d6b18ac35646af87f232b2187c2ad0106077c0a0812b0d5e25441878c7f12f91abe04181df028235f44d7840b8732053c7f042ad8106077c09f8141080e212c311812b143a14fc25f87210eee2ee475a41df81061b847c186af0a26023475c811915460ab466b86230cf2054459f86ad05f232241828307196a300c1c8822d03be077420581a08d5f1b840418f830d6a1ab442586af13b63d6c50146af909627f461d89d50d5e186c4a887770b8e3ab235acf83013215242868e511cd23e04699814902ae24bc3b78911030614cc0c681771c3a0e4419e82e9022a03340dd86b50e66133c2e08239058615da372c38d1d991276208849d08911b661d98c788d5f0cdc755463f99f2390a31cc543070a1b6230dc5431b5917b60c68e42823302642a4850d02823da47a785a70c42161477581191c85063e22780cf08a9020e3708083031d0d5e06281a482f7126c309824d0a5e3af2041c17b06ae01e404185ed11b61adc7ac45f38c620e64257cd090c85020e0bd83570d6e020c2a184af00f2170a2f6c4d311e1135e32a8d0d06da13562f68456895f06141cb8dad0ee23454776844d1fd206da1abc08300f239ec42e408386ae05ec03c84af010623aa269c0cf089e150c2a78185072e193c0db84d30d66135c343408380f2020c47843c9867e2e5a041c5030a86033c1e487151c0a020a257c07911d605ec03c84af09aa17d42e1cf5911b5135625785030a86236c1c187a111c218ac1c98e72895f150c30d43578a8605ec03c885d11d6140c31c88f50c06121424f88f1081e0d5c46d895d11860e142fa882d0f421dc4315863102d6233c23383b70c0a3afa1abc44f0a061ea43d286af0bea17c42f9864f06f20e5c0c2840f089e140c2a1854f1b5a1dc43bb86e502d6217c7ea873306ae11a426a84af0bba18fc36685c30e891abe32783790a86197c3b8885f09aa1dca31cc5030a860fe47ad84bb11b61c844ae8777047a230a30dc3971c4117ae09581ac88ab122c23443c9892a113c73f417b91c601e60bd84550a8e0f2473d80790c36195419f8c7f0bfe) (ReplayFast.packedGroup 6 0x18c420c8f05129204ac2bd81a512de03141c381d91a3e2fda08cc99b127217b4391876881af1b9401e818d0fe61b84505403d8e521b94055803d0a26023408c80d7000a0b24185ceb91c0204ac09f84ed1f5a3d0a164c5130a7a13fc19a81eb0c62262c327837d1b522b7c3bc877702561c443998c7b02f107ae289853d09fe3c1438f847302560fdc2428e2681af035c19a80050ae9035e04685130a7a13fc75c8e01027e13b40ab8449090a0f5201ec7290a7a13fc372803d0972188c06b82c9061607aa20cc4ad0a7a13fc2a78418861714f427f89d10c9e0df46d48adf0eee04ac3998eab0bda25320f5c9c103d6193c1be8da915be1ddc09586d7075615ec755832d12de252417881d906150b2629e8335067207ac26f898b05921e9226fc3151b521ea449c42c9895a14f427f854f131624fc318814f0b8e137a0f5c9c1062a266a06bc53d09fe0b2473c8803100207ac40c82eb0af6031c095813b1e861214244811b1386035c08b481992ca20b43bc87111be604ac0bb8eab010224f468f884883d70cd44c48631062a1b9c52a8761025636242bd882d12c900f639486e50dc207ac01e8a0a83d70cd40f58575934a0c544e643d5863e11cc39b86311b1236a44c641eb8a9214343f981eb0aea3e8429983d51bd51ca6055800513cd035e06b8dfa883318c40a786e708e61c7c3af84190e511fce08c8f808f53171c7cd47a58c6211ca372c72701561b943d0c00511dd1c8e2ef85f28dcb13fc39186e507161a2c095857b163e069431180c517462ecc04f83090ed7347c5ab46e58a7a1d7439b8d8909fe1c8c0558f1d0d1604ac372896d105a35744ca47678a822b7a391c7230dc223ba3b1c8cb02291c8e39187278dc2283a391c6e10a7a1d7439b8d891b52274238bc3df07c62e9238ac5411fa51c4e29e8e110eb91b8605580048d6f14f46ca468b8a7a3e8a32ec4f90a821b9c1958dac8c8f15c401045778c7a0f042bb463f8e2e1cda31ccd570d81100e0958f048097100c3b7892f18ce012a306c4871d6517ce27f84be8bdb171c26745e787660cfa26fc71f0832137a2c4c5411b59146e4fb85c71299145e1dd8eee89af08ac0f0440b9dd63f1c7c541018dce1d7c3b48d150bbe334428c8556815702ac080838308aa1ac41c983990815132e28d85151f2512fe29e855688170f1c25f89cf131635c431e840a897f0f1c6ae89a709fe14f425f447389fe21fa187ce230ed50c3609a8e64815702ac358810113a102ae22a839902020c34311830f08e602aa25dc4bb07a502ae28883c70a8e02ac2b144bb8df61c9a055c897135235f40ab80aa88e726a473d8d7d13ee174c4a685c717810c3e18681011416216c477430d8962180c2a2830d1e9e11cc7d3809902823bac2d3843b061d11ce2a28509031a3dba186c30d0a8a142430184b10caa11541cc8393020212ec75f860508e63d9444b88ef1352206463f860d0b1112ee32a862b0c7a233c0c6814b1bf231fc0958e9c88e719540c6853508e61292186c54508aa0e64080830d1e9e12ec3f985ec8977180c250850902ae394222ac383079a1bdc3998e091f3214646b3430d8c06128424f810107260e6447789a9070618f475f86550c1a0c32080c4cb078e150c1c184bb0726040427f85571ae21ce4324873308aa190a269c5f5016e145c31c44cb8aa20402263cb8b14d6082c5ac44bf8aae1ce439986b50c8510362068ea289770e0c7f083cd0dee12be2688e04893b15446ae44718d161be222ac62b0aed114627786ac887f0f1c6ae440b8c9215da202c4891c9d03c627f8ef2810718c47be406f810601bc28880f1028202642a385631b96169c7a8817902ae040437084051ede06344cc8315137d101628881410132151c2b18dcb0b4e3d441f884b11dd60c3e288817902aa151c20540f1820203c437089f0820304040378547010614441878405013239a40a08f6f1f42010c0d28183031a05241b98d670d621002214c2e90472045415c829c88030e644c8430f861e020c03785110a8e158c048840509623bac04c81411b963dec7a784011d76102e76186210b0a33e472c8ccf1bfd101608080f1081626c2187c10101e2020c370833d061e174c01e86231f82254a01ec0991cd2050401e8176861f1b84080833d010601bc28885470ac60c3c04c8141087605da187c6e102020cf47a241df98fe0bba080c06f0a8e020c288815702023e8407881df061e3dd444e430f83be01bc2a380830a22055c0808fa101e2158c187849f11390c3e080808300de14442a385630ba6055c7d080f1094a0c3c31189d712a628544ff861b0b8e150c22787711492217a187c95d0bfe188c4a989ff1cda171c66141df80de151c041851102ae04047d080f103be1ac44eb41df810601bc28885470ac6040407684a5035b18f41db8e728203020c03785110a8e158c0ab8f7b1a0603c444e808300de14442a3856302ae3dec7b280f10202285426989d682031b84041806f0a22151c2b181571ef6188c77880ab8c7a28dc05584f081e31b840378083035a03c428885470ac6077c44884a1020226620efc6e100de020c0d680f10a22151c2b1889109423dd44f28629128d06b603780830a22151c2b181ad03be128424f8ec90a7e13e42a3818d12ba0c3c3188f791ec217d44b9430f934225841fc882d1ae6))) (q (ReplayFast.packedGroup 6 0x11761468dae88a300fc0ae4369874607046e98368886b0ef42288cdc877f0e6422a43a19b8e0ef432a84e909de070423c867486970ee40ae43278a7a140426f855a864b18c428a43238c9e1bb2111c5111cc508861df8970843b1dbc73341fd908a2e5a031c3a104ad01862ed8f20809b117420f83fa80930884193804903fa0c8c02684350562087415785b906962c045a38b5500c20c9418e8b4f00c6088c19e84650902296c17280f511310d2e10e85b906120d2c1a1833d02ae0c745c9859b0a2617421a5c3df11520d2c5d94435886a2d7a120cd2f0481144e2898e5309e110d65148b650697174c2cd81250c32173c2db850b0c490876516831d108501360fe8b1316362c5418e804d04390c8e1108327009207f41a58b13162a0c8c10ec21d164d0c8e02683231642165451285b900c20a941588b171652099c6aa86d10d12289419285fd164a2c8c22e85f6809b0abc57f8a250b7201841118f3914ae0a94158804d162e2ca41928267164a03d423285dc8697088402481fd069623042dc8cfc864b10d42e9406189ca0c9403048c1860e2d5a34ec341174e0d1c1a68b6e8b6b23045ac434b809208840fe830716810d061a3834b16e1091604d85db048907f62cf875503c6010414681a4809308845ae834103fa0c740248b7a83fb16e42cf81fd000e1d52024c59f00921d52030c06303fa0184278434196322d145ae822106820c741838b7a868316e40fe8341128e17442cd8b88864f088427184ef0b6a0c9c34e8179068116d611085b50b9e166c5b24221846608845ae498f8022002404b498d9c1a3854140826b15751a7619382228bbb02742ee80d10d3a1b3a4c5c6c90da207bc001824292fb14146f149798a82396a4a4c12b129125c60af80e90385259609a8d7503b5046624f811892bf14341568e5092a30efc72f493d82822c7a470cb3b060e31da460cb2d060e2e5243fc01d001e032a363c5a71d2d0e261d083888d87202c3fd8851062a1efa347c3bd03263a3467484ef1181006e00e801b002223ca33fc7790bbe3b62323c1cf0c8e1d520a1c50d02863e7a2e2c61905f506ee0c2814f073606ea23ec58f0dfa0fec38086c2837312440dc446d88fa11b2216c655085916ee2e2825686d3064c32a83691b7d0c0e63a8303192115ae0c384b286af04fc1ab4529866a383a292c03b03cd07060c381c088fb11f4292826f04e22bc2292c47d15b209ec720447d84fa09fc1398ad688db11b423e8abd0502390223ec27710fd11b65ef8ac304ea2fd220ac5bb08290e2616e838907cd0b0e29d84970ab10a5625884b50c4d06f631e86748233037c79785250a5211f427681bc816b1244236873511c20462039c59b0ad61742024c04917060fbc0208aab007629840228b190046073408f830516fa2e245bf85a900e62da404d80b503c6096414a8b870bb624f4697867b048a013c028834d160a2d741618b80816b0104555804516322df41828b7f171216a40398b69013601245c1803b14c2008c0ff822d042a25445c28b5d0d1e1bfc211858f00a201d409a83fc80e7011458c811f039a01245c18041155600ec5308023050a078c0ff822d042a2e145ae84230b1e16c402881ef07de1b0c36387010cfe1a4c1fd80b500e5254e005800906ba0a1412b857d05fd25460248b8307de00ec53080451632008c0e6811f16fa19ec10a805116b924f622f893c929f2e945be83e3172d156e1ca8cde8a2b13fc77a43e98cee0fa2236c16b1a2a11b208cc5590ab6145408c41b98a7a15620dbc49103721cd40db494d97fe0cfa4a4c4f51e3d212e27f884a897b13dc25e49478a263dc24a2c5491d3924fe2838e06927b00bc68c48f3922223ca49cc3d51b3523ae74f867291cf14f470884be91671cdc67981da836f033c24888b30ab6146428a84cd036e3a2c6ad411989a20462470c5190ab10466067811908d5224e30988928eb3147c3ac48b3892215640dc873491270eec75f488f870635ba43fc279158121de00f800f028d21262cf8cca908712dc25a82fc90331404779468b8d4e373468a87390eba146471d44db8a021a2a0dcc16b1a2a033c0dc81b709b63722400c501097d05f6048817c831f01040c7417d8a2606840be47f389fe38ba3d6c4e506611ea62fa8462896712cc76e47a597b230041368ac48ed315c42c186248ec7193c29e84bf0cbf33c432f473d85ae2582394c5510d591c8e24c806d1a791c7e275806488db033c236451d89fe1cf425f446d8a3a136c236471b8a7a36a2372c1351c251b865478bfb0402306236bc2e30ec51aee27481551bb119be227811a8c1714e409a86408bdb06347a045a384ce2dba0c0c12b030115d613f8b86879f1d441e7454f8de21b2226fcec50df111a60228d1e8097144c0a1804a8237045408d80cd090a11a2224c4f90f59106603788e6820313fc080407b80f605847a643f78c1619d21eac1d503a60d9a185c04510090b26191866e83d7168c2d084c282331c6c35d81b2807b02ac01e806f13cd00f62a8803c81af0e6c35b408d8bf62f5a01ec7290dca02ac01e818d0fe60464289808d01ae0014185808d066a07ac31889a882331b9401e818d0fe6188c394838b0156035c0028119059226a431884191e0a324409583870af625ba164cddd0ba6146c64c411987160cd419c81190672) (q (ReplayFast.packedGroup 6 0x1dc43bc8d150bbe361426884be82df061435b415582da0554487416d8ffe1ff41d6816f030626c40b688cf1bea360c4da41838a9205fe45e8451121505be6fa89b50a7a0e2c4c8838f12c205b446785010aae1cdc6c48459135105b60aa8453121d05564d481550aa20f1c00289b882ab01bc4dc4151855a39a209dc1d503a20ca2072c1930caa0ef41b6408d878a03a433a852f0a66120c27681c4810b3ac415e8cbc80fb38e42ab407786f20e144b5404b9bca023449a8085011a012c2b2867700ee01f4788838305a20f4c37a8d891b5a277a03ec5470446144404c81411f4e01f42d381a51ea20e4416d8e2a80ef021404680770096159433b851103be19540c68c7f1afa17fc07286231e222f144478fbf135502f62ed809b017a34d4121411b83aa074c1b8408d81aa02346f2892681cb05044a240d581560212046c04b0aca19dc06a81410a2202642a382231f4e169c7a8807d1c56069c04681a481ab15942a8806f00ee021402582230cee14442a380d50936188c07285d31bca17545e04107896a0bfa072c6230a86379416d8d7d121e3d8c31880e502563c1449083831135039616d85ff0c2602c464e822504623adc0728725090614bc298867503520eec1c840e59d6e184c23a80e505660abc21b86750b7e032c328836281ab088c2a3808500ee15440378107090a379406a41079bca150c03b82230aca12942a8806f010a012c33b8547121e24a44968ef10a9a113c25684f903be0bbc1c189190c9e36a456f877102561cac0c181a7052206a206ac631043e24a4496844f09f214fc782877301aa04ac48c807f021d01de042804b0446159433b85110216044c73d8ea7020e055c03b811b007a249c4878631007a24947b5892c823714442b2867700ee151c111804b010a044c73d849f02163a9c08381110236284203bce7b0a222e64734800d00ed046e0ab811b027e05bc2038623140e28841fc8c9482370b440d381a5031a0dcc50d89351442277c1fb844f0a8612b442f83ca820f0b4472881790256041c5038a1114420e0c25d84bc820f00f44938925125a3dac3148631056e3dd448740d5905a02dc71887a88163174c119823502ed02360c682db0721012e02580858aca19dc2a88de50a2901de73d85470a22050403e8e430bba06940c68e2b02a20e42025c08500ee15cc0e781d30b02012c2fc87e1018e0a7203bc0770095022e1ca808a809702146f2804b021d022e327838305e60232025c04b047231fc6be808b0156100448c890f020e0dd4327808d8c62023428c8f930ee61dc42688e74811b18c41aa86df095e1ba2045c9df126a22bc4dc40818156215203bc0850aca19dc2888547044639ec24f808d021e031c7ce80d500ee1f0c01e885480ef01dc11181090102022c06385650a2239bc0aa816d1b1e092c058852b02fe18f41e0813a81ab045408d80db01aa35f471588331b1d04ee0ab85471f3a031c111849f1cf61444040810900ee39bc0aa813b02e6363c197824b082a14ac058417f9f7a0b2c33582c682a3031c7d38e6918ce24ec67084288237046c49a8919121e249c49286310a86140c3b9411b822a033401e8a1113be286c50389b90376113c2078e8b0235043e4c380ab120d041e48c82f3121d02360c38e5f01a6199c25940859bca012c16982d704b2159433b85110a8e088c2d6821f1cf6127c2ff808d1ede188c0c48357027602140d58db70966232c08a808b056d021612c83570312041c08780c1033e26ec289808502fe07d44aa8bd70596085468f408582de02140a843578312069c0d4810f1b6e05440bc4189827e03140d3408d84b206341c88357031206340c5808d02ab062c0c4802102aa37ec4658179033204522d6c7c110a600f43c5408d84b2005c2b8857f1e9e1da479f81e9011914564f3891d05ab01bc4fa423984720ade47f80ab12b108e616c821f914a07f6055886c836b0b54448404b809601f42fb40858cce07f203fc18d036901f62a382230a2202645cc81411f4e24bc32c86c70b0a185c10f8f7a809701f42db804a80fb159403f804b0472021403e86770a8e069c0d2818d03120e4415b8dff1f1215cc0e785810bf20a7215bc6230b0634445998c5118b608ac1838be0847302442ee404b80fe159433b85110a8e17dc5cc81411f4e196475d81a7034a24ec2c2818d19f20e44633804b053a338411c82b7057610de75b8a9f0ce91006487839512310fde1cb840086c700340078043018a111c2d684a51b820fda0a8c4e90966145405185350b02115a05dcd250179021e21180ba80ff14442b2867700fe38ac0a085f680ff159433b85110a8e088c2dc812b0bfa39ec21b80870876357c311807f034e369c0a88a41104905460f0862302563dfc19e84e902a21a2417c8363071a3a2203fc5110b7204ac11185fd0876357c311808700fe10dc2b286770a5a062c0c681890c8e209419e82f90d1331d4332c30717d51896037851a8bfb17742fbc623171117762a385111d8116e658c85b782e62df2166c26d1799087e2a381550a2a37fa0fac3bb031a19542ec82cf059a12cc10f81d104a2363c0fa80591d4914560a886ba8a2719947dd421f87760b3c75f8e291d6e087c19e44df89be3cb47408c2089bf2f745fa826117a112061148d30849f00840ca824e83e3009c0f88d3f198d) (ReplayFast.packedGroup 6 0x89468e404d809a01d455887191a3901d669b81e10b5633ba026c04d0b1a2d145528b4d0086034404e8b4f033e01d409c81ff04322d042d886fd0d921cc405884170b9102c62038dfd13c212aa03acb4f14b610ec03a409d81a2027452d8231027102762c68425013a2c0405882af168203d415a8b5481eb16bc20a40b1841204ba04ec067019a027402780f5016103462c680ed021a04140888a5b16022d3c04e804f016302c45aa846519ca086c06840b194b62c0421280b105622d02058c5b10412172477e8d16809b089c0268aa516a202c45a6421b8de21a7a058cb4500ce086c11983df033e02c421e8e2a84370f7c290404d848e2e0c3a18aaa80670ab41368261009209641638033043608d4026824715560d845c24247844a12040f08ab2809b00a42c985db168a2a945a883df046610045a7804d0dfe34bc1778105160202747488246880304441774235885200cc5cf82ad04da17bc12c8235090208e211ac25906c1086e01982c7055a09b41308259043608d45308a4f1e7a29a211ac2591e6e11745c2421b8092296c024803316a2096415682c704c22d141368aa5046a086a113c401168a2a9452d83df046204341774033858e0ab4136826100920964019841708461074113807580ea100620081e11a3e00ec5274401844a08ac5304075968a2a9452d8075046200dc4c780ca87fb14342614227885200cc21182c7055a09845be845d14c501d6086811114cd00ce16382ad04da0984024807500662d140f08aaa806701d4163803303c20ab4019826d0bde100455b4033858e0ab41368049154a089c5a085930bb60ac45aa85af086e00cc1fe84b90c462d5a21bc72f0dfd089e024822714b60ade104842a844f0124156826d154a01d4163825904372d240868138806700cc2564075858e0ab4136804900ea00a401984af043609841138436843709842268a6080eb0ab4130804900ea16c423a80750b6211ac02480750b6216bc2384075855a0984024845708ea115c235804900ea115c580812f855e2d0203ac1ff08b20b1c2c983ef055a09b40e58049013a345c23b874b0e9a1d3c380869307fa0adc10d804f00ea19ec097849f042612be55284ad833e2c4a24fcaa7033e2c5223bc1ff0b26172223acb4516ba08545be447196820ac45aa446b844a084c5b0421b843629741098a5a8437086c1138b4088b3164c784445783fe10ac1568261009210dc2268227046210a2226cb4504562df221bca5b14c2089453142c7855a098413580490bde0fdc5bf82c703fe089c114821314ca2eb45b1842b8b62108c2c984159e121bf2163c5ef00920b1c1fb43cb80820d8e12c8d1e858f09646f882c68597096467d42ad80922d0c15682cb00922d0c12c875316ed0ab612c8049168617bc12182ad04710d862cf8d368697096401d8d1e809317bc139826704fe2aa40248a5f082a2da4118810d04b20d5c09cc3df05dd047610185b100a63c32024c41504ce2ddc2f7827304ce2da41ab83df009209fc5548b790c4619e40cf835281470264311404984ce09fc554827316d216542f783570092028c0b18b6d07be2ddc2d3852106c60cfc1a1831104322d6c2d880511cc21b2439885c9082e3a5a024c19f0091028e133827f155217bc1ab834b04ce09fc5548043004e09cc5b485ef07960d5c12c8307082a2dac5bb83df06c2068c08e80a3009e2c0c08280ca823b0f7c1b0812503aa010c1f880670346028c3638d270196105c25c810500ea1a443528139023a352c36d881d063a01921b0c36107210126107820116e601245b64429969210561338b6c880309643a985a91a6e10041218225174209b45b644018472089455642c7858e2abc554826b15690fde5a18b5304d62d2a1e5ca2b04ce28d21b1cb7304ce2efa1abc35704fa168a1abcb7504c62eba1aac23102e60d0a1a5c19f162d0cbe2be85a10722189c2a4818d0bc10ca65b9826917590b2e1128b6c858f0b1c5ba8269175d0b1e140826d16dd0ade15b82bd84b217fa15bc259048608e412582b716ea096c5a980411e4a2f1215bc25904e609845a182ad80823c945bb424b84b2090c11c8b69170e099c5a280411e4a2e22121c24304f209b45b4424396ea097c5c3423995562ad41308aa88447036436d41c78c1e071a0fac549034d06ee7418095006e069a0aac155097906463d784f082a7113c0c840d382a6034a0aac71d02d61832073ce2502c9037633888ea81a7037467f407f82aa01fc33c81f5110626644da80e70e821bec06989910e1225841c68383176901fe2a381bb01a626440c687fd0ffe088c1c6807f035600fc1a542238a8e06ec0fa888301a626440c681551332258439e83850caa371c1de84e509d213bc0e08ebf0ac614d4066860508ee121422689ad07a611c423541bb82aa06ec4cc41f582aa26640dd80d31c9626420ddc1bb121d077e2f48456837702ac4dc41899b9a10aa073c2c31351034e0aa899906f2034c4da8e191371034e0c4890f02aa26641bc87fd0ffe034c46780e70ef21dec38886fb03b60f344d880ff87262612073c1551332186c4d440d38a8e061c0aa89990ffa1ffc0a98cff1cbe088c28880cd07261214069888301c6039c6c781a702f202cc03383cd01fe1a8437c418982aa26646b288cf0312012c4da418982aa26640c1c53d1b52))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc78b854f0c110fe612e8af0879f0f3c1fc8acb04d62b5a1fcc28104da30821e7cad9184609a463243b3876609c413c825f17a90ece1d98ac304b62b3a1d9c26104e62aea1d1cd330616130a1b0c5a105290d7e24c89f686b3064c7674347805211f2169c5050e4506d616981b4806b165c01a406184c2018218dc95306c1012618d8048865b18542aa43019ea6020217fc03b06b10abe1478f3c815f02bc26a4133876604ca0cbc1971a1907b62a28560806b00d41ff4003830a14f41bc83ce8003000c00081ed198d049e1af81271a450ab61398279154908d61838c02844f122444c41e39afe23e20d0c1e31a3e15b4004825682bb0e3c1d6822719a613bc2e54147830e01140e78cbd037e397427281471aa205742a4857107e212cc76184c282a715bc72441379b8e13bc6df408d8c26023207ac257006503561e281368103020407a815301aa08d442a81a1055a2c7c5cc812b0a16208c27f83c70a7a0c7c39c8dcd0fe600143cf42ad90aa08d40d080f502a60f1c156800510690ab61e380050dca1e7a0d0c153046a11dc42a40f582a6035442a883b127a0ab4331809f0b3a068441f88370f9e20ac2a185c701e9068606a893d10aa054c1568663013e167442583f9096a1ce439981a1099d0ab606a893d02a60e2c0c682350362215441d800f003a005c07582ad0f1222742578f430256231c0d285271d950ab62c18571127a187c2474153886e0352040c23510aa054c040806f1021054e0408855046a0ab4157883b0a7a00f43c385f309221cdc386815310210abe055896c855b31fc06a4081810208d206ac0d5101d08d642a832d01aa0ab43cd8507046a202c3e181870a8e15ac324868508b21fac40386311e0615047be812b15321d82156c2350f86215421b82ad075237443fd84e50c622e6441f84030f860ab41c583a30b06231c2938938855b10dc11a87c310aa205c15687fb0c620abc41f8f7d0ec2362441b823d18fe1f7a157c5490caa106a156cd970f8508d63e182ad08a6035411a82af0f36200c1d487eb1ad220a43c242af9ba213945cc83a3075e392c6cb8235002e003c04a855110aa20ec2bc857105fe0b8415782dd0ba20c040d084a9095e079437043018f9a1f2476d879085ff25346ed423588e2215441d83a9046a1e5c29e86310f3e122423942358752215441d82350fee18c429e830108e508d617f885507160ea40c984ff107614e466a8d790e6e1ce4095870d0e66231c0d28e370a4e08d4059844f09121ea430887d285ff215406a879b08e2201c1d48edb0fd50ab63e1885501aa20ec17f832d0f360ab442a84ff01aa14f42ab87390e660fcc3738cd90fd618ac0af8d450c16201a156c79b1006123427e87391b9a1ccc39a84ff0a9a0fc41568dd70fd50ab66e28e33055a108c519432d9bca1f0a17fc551086908d63fa879f1db620d206ac85501aa3bfc42641a1905e171c3e840d581aa08d422c8345001e160c00f857105fe1da443b8b93165623045d1809f0ea903560d0823507e215e42b8809901aa198c19c85cf0b3a1da419685510c4a2f02196c3f1013208d406a8663066a06840d883450d860cb419287f6865b112403f40d5834206c411a883b003a005c07583f101320d1406a832d03620d143b486c3095e0d1c247c0cf16110d1e194889c865b160c00f833507560bfc1964301891220d20d0c235034237d43e141a18f8608d41d484ad09760ec45cc81a1013e3a142c185710c3e0d1400f8301001e0e3c0f48877082906862b885790b9e08d47ae83b11b860d1400f858307520c041e383f1001e005c25e8093034212a424784f7196e32fc64183470fc60e3c65744f7800a146a25ec829046912ee6bb8234895b114c11ac4ad10aa08d40378838846b08d46eb87c2846b215411a831500fd08d603f84ad10aa207c31883950f8621340c385471bca1eac283814d1bce1b7411a44b59ad63b6441a44af89221e32256c8551c36207a24fc50b189d121e3df847780de20da23acc0115f6099462444718a162e62235c3531e4e3d5222cc509173105b61d4816c86832e9c1a08b9088af061467a41d783ae2632226cd351e6910f63a883cc886f19542a3818d096510a627d83830e29109e1bc864f0c621c2a0acc75902b1106e0c984b2882b31d43328b38880308bc29243f7826a0534773435786ae0fda1fcc4851e96208a1b0c28506ba3e1a1acc22b10090ca629e867f1b510bb61948ab2831305340368505031205a2163c98700de25da156c14d0c6238cc20d8dc4848f0f143714235829a336a0fcc67703f2138c787413989a2361206fc0df19fd01e6025807912e502862898ebe80f304e44bb88c30a8e028403c8907030e375c0d3807f02560534423898680f301e446140a1918625dc0508dd7120e01e603c89868143230c73d85471df625dc2a8898700de241c19f8a2f1f1e25fc77580cb1d12028433381c0843702ac4534139843604e2113c3ad0381086e28786771e1d04e609c8df5120904e64ba855100de25ba097cc671e4903d627b83f9090e103c21340d1874e0fb2058cb8d1bd22e5a047c2ed011d027625b84b10a5a3c1a03ac501029a38b2038cd6d1d410136038897480930d6417d4033806601242144033809200cc1658b9a809300cc156826d04c209ac02485ef04b201341fb8ba916fe) (q (ReplayFast.packedGroup 6 0xd4e77586030a12116425881870a8e069c4f0865906a6030c7e88637085e06421b2c3650a49086e10d88c4814f012c05340af8116236a053c0a7030e151c1b98685074201fc05780ff91b6022c47e40af878e061c342833f030e1a1403f863501aa020405782f313be20344eb863101fe148a057cb8d0b8a2e8a053c0a70aa2087c1c682c70b3a141c151854300de24643278da90ee61dc43bb84d902d61ccc0578429099e39ec063892d0baa3f6c174866f12510b1e2e488fc854727446b28926843f0b1c48340af814e151c1b985cf0bba043c10f8543071a167405585071f1e24644968da90ee6142430187710ef21ddc3bd84dd090a05ac6ab870f0e661bec4be8169099e0f4c49285c101ee03cc7b282a31251029e1e382590722029c72580a7078e09641c8818d0b9e17d46db82590bfe39ec2a38a350a6a3a4c7ed846b0b8e02ba053c3c704b20e442a383a1014e01fc1b985a30bbf1bd46c485df047a23ba2d1c3d30b460f322efc6f50dee3624399823d1c6e2842053c3c704b20e446cb80a68bbb22c42e8c0ab11f9077e452806f10d9029e1e38259072206b423785f50bfe06342a38a35043e36dc2ec80b70a6a2ad405381de88df249c44b8a090bb2033c508860508de1c222e7c92701562842254c3bb095116762ce89348b9709641c845c9916201bc47743a1830e0e82057c0af08ed171e0cf81ec8b2f165c45545b98a8e334c2728562859318f4164441d883a16e22dfc227114116f606385fe8b7332bc5438423195103e60088ee281d703ac53e8ad701f23182105c20b17ba29f41078c628b5b16b453245b78bae153a2d9c4ef0e3d16be0368a648b5b2abc0778b06883f015c3b243f38b060fd429683f2883b107465584251509107620e841f15110ffe1ff8cb088f329bc545826714ed08461088c1487ff2fcc1338c36840308041ff42119796099c60340fb9cda282a075c0eb01f508363d78cfe838b1ebc0e240eb81fa03dc576405f81d6083402f40fb94a203ec533420d80ba03aa105c20b14de08445f9420b841a082c54443f387e611e2204c4170811166612c85988b57176c774898a807305cc01c448d8b560d7e24b835e844f089c44b43fb8b621724398898a817700bc05d83fa817f00bc13c845f017e12322d2c2590b4916ae7d58896810f163422f80868b470b5c03f839910d9106620c88ac83e316c40f845a184b20bba20cc41911d916766b289de85ab0b544f3459791be01bc4724591800a288a2bac575130515f60198bae8a7f2ebc29f8b4a8aeb17d4507456f84f22ab21a4c271069107ae12c81ea87fb15bc6a9412f8a1a33ec09783fc8ad717d447741eb88da3ca40f58d2c8acf0f945da456587b60f7462a415b82b61b4a2a7c5b303de153c30344cd84b2096c12f8b4b1da62aba265c4cb11010e76326864b073a18bc267865b0dde16343a244cb81162222237c6f30dea1bdc0b58d890e66132c23784cd09b2190a187c631061e190a291c3cd1a0e3362001c397000507c610081f0891f0f7c247409d8a460272298c6550a61123622f848c823b164408e408583a60212232c1351a810f261e383c887ff11941ff446b99f611aa2acc3f307ea11e2219c433012d1226244855911a5158625881eb0bc5156639d85588aab1414295454d8102232a29fc27f155d112e1e281c3811a32f4040844a811b0f1404680e909de070a29cc6790ce514c61de819306e114be6c584be8a5b184c0408db08a571aac789448388fe129a173c2e71bed0c7e29e864f06fa0c7a206c379081911e6241808088c30ef432a81870a8e334c09b81c109d211e2206c5011b4612fa151c287081a118214cc2a3053207ac59b4525815e14d21d1cc6707462014396451b8ae63f4424c41c78a1224ec0f58498806b071c01a45118b0215cc2fd407d8a0201f2281c3391d5513f602885b111ed13ee211847c89bf1c1c26f8f7718d1137e78d825d17c511ee1f983f508f6020225dc4df097613ec12e827717a913ee5ef826b179912ee26f8f2d04fa3c2a1fcc0a504ad0f3e1e784bb09f6097c1fc44fb897630e413a8ace897709dc13c826115990c2e25d830a89f300cc5d0444b9d62112a185c30b17b50ece01984f707662e1a27bc03316e90ece12d8b52855b0ecc1568b5304e22ad21d9cb450aea2aaa121c3b30485135601d82171a3d130e6128ad104f2311a25ec12f098511c612d827115a50b362388be28487090c25e827f059912f655e8267159512ee6178bcf04c22fa225bc273113d12d64708bec895f09cc572430797b62cc41838c4c88e3309c1328adc86db2b145f1825f17b10d2613c8be886173d2460f4305831a0db2058c0b1060a2e8c3658470860b0d24058cb97171a02c41828b1d06162e8a256c3670c3a0db2238cb9716920c2458e43499746348c0058804808b01147d4856f0ea90d061a0869d08e20d245b54177867237540bb44a98caa0dc2121c3b317be308c1328ad88473090c11c44999eaa1df44f0448f87c22e2a1acc3bd06b112362c9802f07f511f610480250b7911de0198ab516ea09945a944738b3e08a42e744718d3a2e3a224cca718fa0d3461e431f8cbe0c7a06bc18501ad10d62868644820f12dc083441b8ace3bda201cf330d9d02fe382869b017d079e11681e68407164410185b10b910d1e211834687ff) (ReplayFast.packedGroup 6 0x1f943f383b102fd0c7e02a850107ee0baa06bc24f12c6015406b896a849f093c02a831f074a04dc28e8900863f01542808963097e1cdc39c8cf31b9a0c7c191c1db05d50c7e0a680550a022c7c0958166849f015428084bf0e6e1ce46798dcd03b60bac7da8b1e843f04ac1278166821f015406cceff1211020e0c3854905ce06ac0d487950f2604f411140799202020c4844077800a25da02ac98301b225b4087804b0a8e029c23081871bae01e40d4812b00aa25ac4b18077072a1554462405580aa37cc4b3872112b607b63bb85888233320448140d99306245465c405585d607b402a8119010201e420b80a70a36036447940559b2201542a280a709621dfc3c08187035206ac0a28e890cce11420f6c551043d01562a280a7063e01547a783230f6a050402281ec864701542a280a705cd015603c8915063e25b402a88a708c2375c45d808b117101564b6806d082e0c7c07689070a8a029c02a838314c90c7e055891512d907b60f681a485f30ef409b42eb8c46282c2ff8e6d17890b9e0a08c8484f70b9c13e827b15690b9e552828116a5092e125825d09ed0b7616e826f04fa2e1a16ecb4504ee2d4a167c3331d0900d622f8034858f33ec25e420b85560aa42ac41fb96b22f1c13f8ab883231e8447e40e181c215320a3c147091a22820a3c35f028d036e1d580da82c3076c496415b92920a0a0a3ca03092a283a081ceeb02b502c66e68733127d027677f8864808b01146cc403980720e3c173809d071e00e405840db814e0fa204ec039071101660028926808b050477582f880730e3c01c845305ba0fac1c78039075225342a4890b0192061c0d48c3f013a0f6c669814709ca13b42778b990ac2124c0c8403980720b1c1c78c7f008a19dc5da4039858e040c199833518fe00e44a189570e2622da022c37d13bd00e6163810306660cd41c78c7f02c20bac063857b013a04ac19181fb06fa0fcc488801b085201142e98553041617bc01c8059074e036c5da82cf022e19a4242876d09e60c7c51143f3990228820fdc103066a0b1c47e416191fa229449a83f31445011609e83330d8a20143238045189e058427183a703f510a62a480c70a160a643628805093d0b1e2148915058e0e3c63f86231c8e0c344eb42c7885215440818335058d10a61e38c7f085224c463f83c70e4e10a677f800513a10c8e19189dc820710bc214810318fe10ec4c98465122a26da232c71311a110ee217893518fe10bc45789de885f01fc2178915085110be28e89310a3a31fc18a842e8853040c4a6432391ba136c48d4103871e040c7d380991b3205047e88fc50b4e06940648e9705f3251c67c41038096040a098cdb902620be2081c42918fe10ec08189b7190e24cc50f837d030a0e6c2a08322820701fc318837d062a040c495443b922e2774217c06f139d10a6311838f1c8e31fc4ef840f8a3a01fa127cdcf097d006600e80110012006412743f38a7a01ac1f943d58a920e947ab8e8d1ece04f41b6424f87aa093a1f9c50102961a343ae43af810203842b883f286a70d4c6494365891e0d921b6c4e30c6e19121b2c56716fd04de09b83af01c90d862c68f1886a70f5c2b2432f814e19e2195c0a71d99071e2a281c6828f0f6c0a34209841213f216ac361065d0b3629d848881d303a40408eb084a7195c12942a38fb21f543a2423d859a11c41b6421d95a609fc5ec420385ae22820efc53d0a5d06ee1618cf10586125c39b870d09a506b66d08708834f00cc5e340dd878a184c07480dc81ff184c7d240a781fe029a0a4cadd029231ba0b2ca8d14a6117c54a414988be31aa053c623014e2f22089cefd040504260368964820715047be832b10b103fe6c880a7820603fc2a38677014e154402585970f3a061c22580371d35040e07f86770aa20b5407f86770a8e11944fa40ff820606b4053804b0bba375c084807f077a03fa081c163035a39ec2a380a700ce0dcc081814906ca25940c6838d1442261c7ed81c70c06171c08981ba82930dcc05381ad0cee040c73d854700ce00f44928965125a35642848fdb0c06087403f8929124e1214095840f02ca1a9c354816b1b12119c30d86050bb210a2081ce7b0a8e061c08481190206375c1c9808110a6281c03f86610a0a395c29541038a8e019c0c3810907260f3437b8dcd02ca1b040958149034e040c67f40578a121dbc02b41ad86a615440d681df112d06b6053806706a6012c2a882c7035a10bc1b282a30a0e150c30d85b90ee506b61a9804b0aa20e3410f87090dea177c6c4807f047a06b4237405780ae02521a9c04b1bae151c0538055074201fc07f8dd700fe19dc2a383a10722012c19f80a70a1e158c21d818700ce2e6c7a283530ac2067c5d08aad08be356450843658b3a23f20ddc4b108d60d9412140f98bea249a02bc05700b6340202ac18700aa005c0dd4055830e06ec07c8007002a015410645b989ba18e43bc455b9c4a3712084c1c1021216e2232c507123a375c03f863113ce0e842a18773137d029e0258677014e156c6eb881f103627d4471807f0c62053423289f108c233644df875f0ec20bcc36e86d5062e36041c985a3825622f2232c54108c9156e33b80a70aa2145229ac8c117250ebe16083ae8a4b2cf437b855a8a47240c055896a885f277c4e8806f123110a64ef80ab1231))) (q (ReplayFast.packedGroup 6 0x5c08d81191e7e184c7ab85d905f9046e01c857f0ae217ec00e800f01961f8c0a883e3023505462c185710c3e331208dc11b00f5035e0c380d68263121c428412f85be006a096c039055a006a08dc2e103c9046601c801b001e15c40f4824281fb092c2be40d7814e3a52060cc7f003501ee00d8055041611b203cc3cf053e006a030c033175e2dbc2668b7e80ab0a840eb801b80c201e44b6801b066a14a47a2401b80f225b4030801b08a6015200dc01b00f225b41c5812e80ab015477f8197121101e61e380610036015403d80c105d6335439c87330722035c6b0807881af015400d83c7093a0e4203cc963015601e2060c0611f4e05042a483c7003601542a88391086a1854356407b80aa01ec26884ff00c20f1c00d837300aa0e4429e80a11ac22422050c3991f2d01ee02a801b06e63bcc030851d097e1d0437d83cd0726397c4844061803601ec1c8807b00aa035c02a8501097e1cdc39c8cf31b9a076c175806101423bfc3f287e712c6065c0a6890902ce0ec42d140a180f604ba030c01b00aa140425f873719e6076c175854909621ce43998d890e6a345403d837307520dbc4b58903075633640a5862f0c5a077c32d84cf0a3e1924326858d036634ec0de82a307c23784366894f00c22db203dc65500aa154400d838b00f625b41a283730436028448488190aee258a050c96d00360dcc02a80ab0f6e1ecc026407b80f6015428084bf0e6e33cc0ed82eb0107063432a854909660ef408d898480f7006c1c580550aa2231428e8d5d1171013628084bf0e821bec1e687390e661cdc6c4853d19b23e4c28e839c803701ec07e82eb0a92006c1738083009a21843da80d8810706346cc404d809a25b403d80550106060c439408381fa0bac00d8fa71fa20362026c0fd05d6006c0a085490a5204c408c401b81fa0bac03d804d00aa215c3ca87930106229c462803d11e6004c060801b0a9212c40c68517074a0f547b380a081fb03f4026807b10ae015427a88e711760be44538d7b025612e446286230a3a00f45d98ba3117206941848333018a1daa07ec0fd00aa13d425c807b11ce21cc6b0886110f2188c28e80ab174621c419a896c81fb12e402a8d7b02560694062862317660e0c184896d16ae140c68f40d99222054203dc07b1bca0134462804d00aa036428e88b881b3013403d805519ce030203dc04d00aa036407e863d0bb218140ac817f0be61cdc679815b016a01ec096805482b70154453815b0a520baa0bfc0d901fa18f4394805482b3036407e85d90c0a18f402a8909016a224c4bd40fd831e258c07e80ed01b205fc4b68399009a23140c680551b320564175417f809a231402a83a5127a05fc768418f81fa03640768055015625b428e83a51da206340268055117236640bfc2eb0c4635ec5d9812b061206940c78b5681fb24240bf890081b3015407e80d9120503f602a80fd025e3bfc0cbc8af12c504be02a838912b5046609788a881fb03f402a81190a4625b4096c2830a5204ac6bd82ea8233015477f898681fb013402a80d7918a030677f88ba80f7224c45f40778d8e0692026c04d01ae0edc76885d9068a01dc0c6831f00f603042588549032e0aac32a84b300aa14f431e80ed163e0f9c095840b066621d403e40c18182015203dc07b00a903066c182ea80ef01dc43c80d7009a1dd403b80550a02242406085370a92155c45982ea818301340c68345063e195406b83b702c612cc07e80110012065c0608f851a5503f60268655031a12cc02a814b01ae17641db8ed105823bbc17a8345063e382c2808513057613a427384b105d63354726873900ce37340328e2f0db617aa03bc05500ee01ee026849d01ad01de1e380550aa201da026c96900aa140425f873719e60c8c02a812d1dfe04640a580d701fa25b402a8501097e1ce46e683ab10f21f943f38e7111e60ccc03d8169009a24da096c0d701fa25b402a8501097e1cd468a812d0296115c0c2821f0366033407680550c7a0eac2a888d912f5087e0a580550a02035c07e896d097e1ce46e683ab1e560b3c49b412d80aa0ea406c411981ae03f44b683a9025a0464175412d81fa25b406b83a910c21ee43da80550a0212fc39c8dcd0e6618f41d5821f120a2424479875b025a24da10fceeb07521ed43dc886100363f1c47940fd92d203f42068054821f367c25f40fd81fa0e5c4b440fd8726035c6dd810f01ae375c48140d781ae25b41be838f062e03f41cc8395120503f606b821f06fa0e3c18b896d00aa093c0a680550a021a2c3ab816907a20e9c07980fd1a1d0e9e6c98872862f063432a821f01ae0e3c1be896d07763bbc17883a709c618ac0a680550a0212fc39a87390dba373418b8f13073204ac48489451db60baa1d3c0550aa2035c356438f871e039434780d700aa154433c438f81ae25b41be8055064e0e2628e896a86fb0dbc4ad80550a0212fc39c873301ae15444b186b519b10dbe389805486bf00fc225421f81ae087c1af895b06de091c480436f9aca25b21afc21f01ae0be4480803d12c5087e02a850107ee087a18fc1d503a61f5c32a836e843f053402a850105d6152418f8187043e06a218fc31f00aa1474484431f81ae25b402a83831031093e193890282ff147402a40d781ae0154127851d00aa3bfc4ad40d792c6035c18f85491212) (q (ReplayFast.packedGroup 6 0x27cc72f8ea702a2034c159820318d1020e2e5815b126201fc1dc8e5f11f218d40418a1c82b701fc4f9839902b31154511415180b2114c025867880b30164025893080b3154402c804b078e19e203bc0a7008b3e9c04c8141008a01da0a3caab04ee2ad209dc2dd175e2d2c1398b7e801f003c2094131801e088a081c00f020501160078044825b003c1064129801e0712042c00f0109046e00786d68233003c14b4117801e1142083c00f1f1503e60078e4281eb003c47940d1801e2612054c00f0c75024e0078cf8812311d43d282670439023e0478bfd04c6310a047c27d04d62f4a02ec2490035008600784e900ba0654685802080f7338c1da8d4a80e319e4674406b801e1ebc669403384f614fa005c717001600cc035833301a101ae1c5871701ea02a401c806b1e8e006c0f081a1020d00ce0548039003600cc0388039003602a403f838b0232029c2ba80f500d6068403d809f067203e43a481810ad501c601c801b01520e2c08c807f05e6002c38b80f506e60fb41c9808f047e0d441d686eb00e203e2047c039003630c41308c5c801702a401c801b0066003c1f0838b0e2e03d4054806b019600e40d0808f0e9202442b6825503d234dc00581770125024607a806b011e1d241c583e10e2e02a4145809300d600e41c58257001207a42cf828b011e006c05481a107c21c5c67d80a70a0605f408b408f8072006c054806b071606841f0871701ea33ec0538ccd1092067c0478257022e127c791809119ed045e0a384ab18ae09e457141158ade2df2083c4c304c209b456d40f580d602a41c580391e4a002401c801b1b7a03d2054cf47178e0f847a38ba0811f0e2c01c806b199a095c054884908d2067c1eb83e107c6029c08381170b76023c30984a2820f135407dc2b90229024e01c801b01f62a8413c8b3080f70e2c0ae406b871601ec03583df1e8e00e427c801a80f700e400d806b1e8e0eca035c07b00d6041c01c811a80f73d1c03d406b9e8e00e400d806b012611da07dc039003615ac09a80fa823317d44e840939e8e01ac08c812907c6024a094c0390616006a08cc03900360f7c1d9406b80d60464145856d00720a5408d411982320f7c09641198072006c7a3811902620aac1548d1b014e04a208cc03902760aac1548d1b05ca046209dc0391e8e006c09d819f0559016602c8934827700e400d8307027631cc13c8a3b02362afa09dc03900362cbc513827902362a72098c131033e04ec62c827f15a904ee13884ae826312dc183406b807204ec0358131025b3d1c0964131947a046a035c03900363d1c09d813107c205640a8819f00d62f9a0acc27104fe31b20a8caf904e62b6a098c41518b6067c098413b87be0f8c6504119814e11fc2418119169d04c61a48ae682530b9423f848302322e7208dcd1b014a06740d18652823304642df848b0922283a08cca17044e125c50440dd825203a2065c0dd002b0054410801501ba04643ce80cb039e07547e8853d0a6a190208cc01501ba032c7e881cf03aa3e9c40985351af5037606e880d01bf06340e981d50951037606e80cb01be37943d340df864e037c03f40dd8196060c0658eff0f89032e06581d503a6037408c87bd0a62202406f87f90116213a08cc1d303aa0464404818d095104661cb8455109d037e31e81d103aa0f0c0af833081bb005440a80cb814e16140e7857303aa188477240c785b6006a058c547014e398c08889d880d708d459f40158072144400a806b07c20f8c01c801b03a6073c1854093833e12d2035c06b007216142c085730c42180401c801b03a6073c5eb406b8fba005601c801b03a6075403583870b02073c2b98093002a031c0658be504ce17ec615406b8072006c2c281d3039e075405884bb00d60f6c6a4830280d700e4035801a816300e400d83dd00d70e1c03540938072006c2c081d3039e15cc30084ba80d700e400d81d3039e2fe461e84df04b60f641a940158162074c0ea83670072006c0e7800d03a2005417282e10f061f2c0ec8bef17960c4c3f4813b066a1e64049806b14dd02c60e981d506ce00e400d81cf18522f9405881d905c21f2a065c0c70072006c1bd834d19160f9465340c78072006c1bd81d303aa30b41f284488163073c0ea87a280fb30fc00d407981ae0d7c00fc547014e321200ec0c70035005e1c6801a801f032c00e83f10132007422c801f003a19e45cc801d07e2003c2bc8571002e142c04a81470b9a12ac6608cbb1522108c417401f803e007422c80790261007e00f85f30e6e362400e83f1013201f401c801b105a1e7a03ec01d0a92007c1f8807d0e723f142648081825602c203ec5f3003d01ee01c801b025a0f8c0fd4079803a35dc5cc401f803a15241f88fc5099204ac22c88510a7a2e64285883109ca02643d8808109b601f43e3806d01be1e3a00ec01f003a3eca00fc01f0ae202042b4882f003e20e421b8079101e0de400f80a70b0615c430f83f10d5e210203cc01f014e160c2b8861f001e15fc2fc881f0072006c3f18cb3060221fc57c807b04ea07941708c6c803b15c42bf85f9003e029c04083f1001e0fd400e84410886126c675856908f60ad416087db00f208bc14d401f803e207c00f80810cf2215405580dd0f85007e00f80cb8b0e0eba00fc039003a003c065857f0ae217ec2c18081003e) (ReplayFast.packedGroup 6 0xf9c031856d03010196020803901fa16a43a4809f06c5015606d8039023601540ca814480ab04cc0a1806101b6046c0f580a5028e0f9c0cc803f03a600e409d82cb03ba067404f8215189e04f408380650582038402a41478072078c03181890275050e06d80390236050c0a2c1eb0275050e030813301b600e408d8193007202941f380630ada00dc0c040618072036c08d80608267046c01c80db03d604be0978baf170e09d455a412f825e0a040a3412f96fe09e45574127824e344a04ac6190c4607dc322850b0129049e09381f4825b172c067405b82ae12c40a085490132383c286895f104a050c19b817900b610ca07dc2a501f5049611885a082432e9408dc00b065d0466012812481eb19e4008c0a7002102c60e881ba806b36f40dd819f006a00e41ef81b9055900d60cf8dbd037601dc2608623014e19e41a18145016207ec0ff86790972064455c8bbb006a2d62058c33f03e619e417f81e703222ae45dd845f040d01de31184c1013101567b681330959001e2a48007028a004a00dc01b0242371a010c641015d006e32a83bd1b8e00840e04013834a3f0c0d440118c0615146818911019603d400881c70036004c7af80770a12354409683a30232046a00dc5090a8a02c4088801b1eaa1264699856d025e015200dcdbd025e015400d8151074504be0ad812e841b0cfc25a420797762f0c535834716cd07e623c81f904fa098c53c40fd808203f20e6c11701ad072e6bd889c830b107c0494139830a152c29e885f0c9e1cd434384bf0d6604e20e4c1c90396073460240fd830200e2030c0fd00c1036e0f5820701b5082e5d08b9705022ab2103c2e107c600e40ee83cb0349019627084e500c9080e5a48ba104fa2e5a06dc3e505a200e45a480db04fa2e820fcca6d04d629c20f5c2bd0071045e08b801e811f023c1ff41e38bca018a07ec0fd03c609d4137825d168606bc55441e396d209a41318aab035e2d120f0c5011e0220020edcbb5178e09f45ac41d7835206ac01f81a081cf039c1e840578a8a015a06dc365129d00a601480da83a3076c06741c58a920b9a0ddc1c5019d018e0318038822b09842d540ad840e0fea051c9cb00de2702004c00903720e7c30c86170b96045405180ad0bce0dc2004c1b90b96075c08a82150146074400482cb032a0c6c1ad81bb067e138c3d641b9822a077c1f081b9037f2ae45e38279171504560ef81b9022a2e820ddc4c50c45028e16580a2815b02b40dcc1e1073d02b60ef8dbd015a08e20c9c22b0695064633c8bc6824b03dc05c40f9824a18640938049037d033e05380390cf224ec5e440a1814203e40c2839706e614f421e40a181f20e5c22a80f9014e064405380cb014226dc0ab80cf12be03e41cb862307822eda067c0a7014226dc45180cf05b235f44ab40cf814e0dcc07c8397030a0f1c45180a1136e1ae40678a19014e18f41e086130a7106466b288fa82db0dcc4bc40f9829e064c0c8814f02da032c00b818d01f202840538373015626dc4d981eb0bea26aa0c8c0a1014e064405589b68323053c0508017015622140dd89aa82db02840a7819102da064c05589b282db06e4372816c8373029c21f80a1014e233442d89ae8323053c0c881ad814e020a0c9c0a7087d06460b684db02560f1c053854906da1ab20b6c3c70156028446880a71ab9053e05589de81430dcc1cc814f1ace1464050413782b6064c09440db8b1e108c10440af815e151c2a4808311ea036c46d816d03c60ca206dc137018102be09b803911c6036c4588dd7074223f4057807e82db036c12388b0826f036c4588137014e020c0c888e302da0e2c46d832511f9064609b80a70106036c4588187048e035442e88f1035a06e209bc0db11620f140c888e303f2036c4588dd7026e01fc46d82bd0ad60e54652419181b622c41e38df5032107e606d88b106e607e41bf838511b60da447141f98072238c1ba85c283d718fc66a40db81b6174447140db83d6036c46d41eb878e07e40c840db81b601fc18a88fc81b70f1c0c880390cee382c46d837f1a9a14cc29380a7122a036c0d583330c460f2c35188b483d30e04060400593ce00144fa41e584b20fe200dc259058d006600c801a807300e400d41e184b20ff20efc2591a71077612c846883b7096416a41d984b212020ebc2590ea5018e12c806283a3096479241c584b239f20dec32b003506ce4ae801a8343096441e419d84b23e1a0cbc2591b55065612c8f26831f096468e418984b233320c1c1dd0035060612c81e882ff0a3400d417d8526006a0bbc28f0035059e148801a8193032400d40ad84b202b20aec2850035030e061801a82b7096412b4159853a006a0a8c2e9003504b60f582990035034e01c801b070e2ed2041ca0f01060f1c2c8408381a601fc0a889f30706020c00d8a230cf2022c1df89db12620e341de8ca681a7020c00d812d01a627cc1cb815882a3020c00d89f3072a04b663f89da81d303a409641138db2006a069cdd71261020e041825901a636dc2bb40d393e60e0433c8bb4810727cc1c089f302b624c404189db0772397c47c86e311420b5c03f8a230a0e0c3a041c15b1262091c03f89f306ee034c47c8083072a056c498825911420b5c0c483c51916317c1778233046208641128ca3150630445f781130df9034e041815b1262)))) (q (q (ReplayFast.packedGroup 6 0x3662093c001158d04860008aee823f0004575411d80022c3a08dc001191904660008c34822b00045d440fd800232aa07cc001182503de0008af281c300045d840db80022fc2069c0011695033e0008c5e817f00045d340bd800228c205dc001035502e6000836a8163000464740ad80023242054c0011765029e0008aae814b000458640a180022d8a04fc0011819026e0008a64813300045cb409780022c4204ac001153502460008b6e810f0004583407780022b82039c0011501018e0008c8a8083010400080d280c3000418240498a5a0122029c001175501460008bb4809302a429c40458002069201dc8650a4a218a01cc001035100de0008044806b014c2db403380020842018c2250b4205da017c001175d00b60008bac805706bc0ef800117662f1413b8b88804b000401940238002076a00bc0010275002e00083568013125c0414001801600040cf811b1572000408d800909822f22004c11b1792046c5dd811b0002067c0048023002e0244015859308be009405d809b16f1009608d8001033e00240118017012201dc016802500c200ac0958423084200bc6228521186500be22f8d210d2e1a543818d2f0e7e05b4122402d823600040cf80090046005c0488031152e29cc260802d012d005e018811b14d6046c01b817f1bbe00dc0bf802b000204ac00b800902360dcc5e48b7917161b2c260809b00722e545dd80bf005e10841a787668057018c011c017025900060188009023600dc067800102fe027c0508023152a31246378c1d0092081402886970d2a1a0c697841b03dd008e050809f024200dc000809502fe05f40678009023600ec3628805073e00ac011861900e603dc04c8c09182e00d404d80871835026601b80cf000205f40bf809f0142048401d86c5005602544028023073e18640398205006a0262039c0090392046c6138b35029231ac6058c53013634841f78051023e1a0201dc17f02fa033c004811b03fe08b4039802b004a0294613814900763482052c009023603dc04c8c091836305c04d80868133033c004811b013231042158c448133009404c402b819e00c4004811b14f629640b2802b017901ce1168183012a16a40bf80310012046c0398a7b14fe29d454985db0b1a1024056407382fe046c0398b8a8077046c0048c27019e1a54697803a80e708b4004811b014a01cc62240a581ee002408d858d014a01cc60440a5804a350c10440a1813e00dc000817f02fa033c09080310012046c5298ad315f62b7456485db040a02841168af70b1a10ac0568d4315e9028601b800102fa05fc08d8add0062294c04f8ac9040a033c57d8121012a1b1401a8af508562bda04fc1210002085419e8037012a046c7e782c8812f033c0188009023629ec04b8a948133026c79a80bd0d9e052434c8048812b05fc0be8094812f059405e4001806e00040b380cf0242005c018811b17922f1c5358b590b6a16542e2812706220c742cd8b6703e22f0a000c11b16b2025c004811b00022de204bc11b171500060908037013e033c00b8031023629ac2da84c70b8a0c4418e8b67178e165477c86bd1a5e000479a4095819e00c4004811b18962a5c6388afd198a01ce04d844d0093026c08c403b95ba3cc463740378b96005e01b82bd002d00de01b80168073026c0128403048900de08d8009034d00c608d8ba50076135c018803907be00da018c03b0062043426b801d006f002408d8b7901322d62018c031013e025c0508343064200ec0d1811b09ae2d640048b790c32012401b807304622e2c12d80170129028601d811b09ae00c404f809716b200245bc833b0b8a08c400b809984b62e2a04bc03b0236135c03985b4806300ec04f84d700e6046c01880f90b6900c6018833d02e205d401d84d7006e01cc08d8b590b6a28e418e8321083e2d9c2788097082e10e42088bc31e2a047458540318076027c26b80730012046c0ff8231046e0cdc5bc8b8b17862cb45ac85b50062096c6da85c5019e1af41a28241178d00ee01d811b15710186004811b00c101ce004811b02e6067c039834300720f7c0c9823c80e7002408d82310456018611e807280770024059803b00c200e4067815902420d5400480b300c2033c01d8159024208c404f803901960d0c3118175096219642a4876f03ea18540c24061823600ec00480b30122002c058806104ca2d62039c0cf02b10186004811b189500ee04c811b08ba02cc01d8073019e018436287550b162f1c33e8bba8133002408d8b7880c31174059822b00c101ce2d280a480c3002408d8c5d1866097c0678159193e100464d80610d8a1d1c64b4061993e16342ed81ff042e303c2d880ad022a105c6998ae88013002402e80610132397c03980611b7602660d680990142246477f89348133002401c80a7000901ce004803900e501860308623013d0186004803902360afc7d28061028201ce19f812080c3002401c854902ba046c1b6866d0ca20bec21a820c805f00bc39f8d25017100d6311832d068601cc19e809902ae10c46a240098012046c01a835b055633a201ac0090e2e172a004c09f0012046c01a8ba48013027c004800b0b960d7403040a5823606fa04fc11b1791019603e81070025018e08d8bc680c3046c2da40558cf2010609980db023600e4030805503d604ec02080a500ca) (q (ReplayFast.packedGroup 6 0x3bc23e816c806b076400b402d8042005c17182888043026c0148027006e005c0178151004200b408f80f901fa010c076847c805b00d40768039005a13ec050403982420adc093403581aa0aac154803901ee025401a812680730aa4009803901de0adc0524043802603bc154811c8077009c0104039802603bc1548096806f005c11480d5004e00dc11485d308e612842878d4e806f054400b8229054e167c0e7815304760122014c017054a054400b8213032d009e01480a7006e00a400b802700260aa40ac4037857a00bc13684f6806b07fc01a40298086009c0d082bd02a1009e0138043008e0112013c027080e014473d8054804f152415e8017004e0444085804502ee02ec06582cb0336024c07d82ab054e16cc33a40278c06017a005c2e30015008e02580ae8043026c01684230229006e08f80290241002e0888053020a021c086809b003a002c15780d30b7a00bc0a882ab054a038405085d70401002e00e810d01360414043804f0222014c0768001005a063c2de84250016034c01782ab041e009c0be80e0800311140008002801f3bac285807d001e0192009c081114a004c06580230036132c0558dd710d5004e00980df00460084055838310d6365c0a44023811601ba010c18d025a07a4010401b81960e0c00d80370043188c054401b870605246eb80ab0139004e2a8801301b20e0c2938533003600e46be853d02560082009c03b0aa2004c035818d0266008c01c81231ece035a009c03b07260e1400d8da5113a152406581490282143475d801280d701ac01d8385017e3dcc432839510c501ae01d8de5070a052201dc0a3078a0704071803b001a0344035812b039500ee05183c50382030401d81c3010a07540a140a38182028c08086b110f5028e0608865084e218a01dc78310f6112c0808864803700ec6f280a300fe0204051817f015e00ec4378507078a006c44580c1021e0c3a01dc081014602f40bf807f10da04041cc80830076018a05ec0a300fe012c041808101e221b2051c0a31bae01ba051c3c10c7a045c051818702be37940978e54814707f4040406f90da22942a8806f0156028a045c1cd0077022c45283c507820e4c1dd8455009600ec057408b914a0f141e083bb0116031405e804b1d8e02ba020c041024900c602080308093010402440f5808203d2098c0410a2901c60208070800b0104002412f8082385a08bc0410a71043e02081b481b301042bb40d780821ab206ac0410b410316020887c817b010444340a380822232045c04110cd0206020889080b701044f6404d8082247201fc04113e900f602089be8057010419f4023857a010400b85490a8e00ac01188d703be002c15581e5054e01c2011cba30056005c01e80410a8e19e4011403d844a0f2a015c017008a00940ee822502e5005e15e8017005604ba00dc39500c5000e0408003124a061c0268a068007000c00d80810156022a001c0810156020400d803d014600fc44a800305b2252c4fc8d7d05863b544d1401b8102006c05589ca807b010400d805b007a272a02dc04100b600f4045c081072e028c01f816f11d9016e065804100b6028c01f8081007a006c06c808b1402101c05e84f513f2045409c845b0ec5028e2a8801b014615440d880810096359420c4099857a0e140c1401b940e03140408099003503160c6809901aa249204cc0ab010101ae03580c90089022e04083791395020602089e480b704fc0628044807f01044f1803f124602ac502403f808200fc4e381b1140a278c0c6804d81aa006a01fc041007e248c4f18397009900fe02089e3007e267c0458a04807f01044f181b1140a088401f404d88aa281200dc01b007e01344908041124617cc28e8737121a36242c48d5d1225013600d803f124601341c985490962016c77f891280b706340ab404d8a92248c27f804d115a20040878739122602040c68038809b1eec28e805b121900fe00d803f02ba397c4a88d6110960e4c026809906f2262475489c48133043c6d289c4809b271c4cf865d13f900fe00d803f1bae013202fc0410cf20142026c99f11921fc43f688010e6e362438d8383009900fe0208311067e0e0c04c401b80be04c400d8921009618cc35f890d007e3204489403f8a820edc0998383026a0bc4162401b803e04ac06b803f0a8e375c08b899d0fde37cc00d872103da262208bc01f0256035c01f804b0c66151c4b38827022e006c1c989c506f214aa098c04b0c6623a4456801f025637cc6798dd70ec21b9c464405f80be012c09888ac80bf1514098805f070606140a3405f8262244c1bc81310116243431e80410262058c2848545096236440c280bb01ea062c434805700be05620c2c603094a247c0e3801d030717d4017413181ae007c09e8603019604c42524181808200f20bfc041067505f646a836082f30e0c02841778a4e14cc05d400180021072097c001025d01960008064800f000400340138002004a0bac00103f105ce000820a82e30004101416d80020bb2047c001011d059e00081d680fb000403e40d9800203620b2c0010b5d057600081c48033000400c415b8002094a075c00101d5056600085ac82af00042164151800215f20a4c0010791051e00089d8828b00041ac414380020d02072c00101c904ee00085ec82670004777412d8002) (ReplayFast.packedGroup 5 0x41c0807b02fe02b2000c003070e0002003c023000e058c5d1800b1bae00aa003c6230196002c284801f0a8a003c00281cd072604ac008807d027a001c074401185ae0e04000806701cd0016002801500f2002a007c01300170044041800f007e103c008800f007e002c00d80551c1600f400e80ff00b500760058011010606dc05a83930736181403f80551301003e00780118022009200cc0ed094d004e1238012801b074c09b4007801a001a001c089000500460058547009602bc0a580190caa063409d80110c7a0edc05c806105ee361c0558a210226094425885090c8a009c20f810680230064005801100fe0e6407680c107760e1401382d700c601040674019801600641cb814e8033002c02580af003211544ef40199aca002a008c0130016006c007804b015e28446b280990366277a007c05502f1002e026800f00fe006404189350c62002c0098e7b0006249c04c8f6b003a0044496400b809a00640418935009602bc007807f00522464060802700161c22014c0190106012c057804d001e01fc2928934804320042808cc8801f003c00980211cf600a2010c003004200a600c80828043003c009804d0a8e249c04c801d037a05dc0958f3b1d0e093449480f50c0a055449640198042154402a400f801e02bc017805900a1003e31e87c1009a00a4001800f0a8e00b449684b1124e026401889190caa06341db80190206055a018c00f126a00a400189270a86141c026802f1b5a1dcc3b887790ef6137426c816b1aae1bec0b483d302f603cc1438928805b0c3449a400f8052000c02687c10106200439b874119e61bec0b085490e12003a014c02f0c7a0424496802d005100be1c1804c805b105c076816300ae0592014c04d00aa382c02883791231009e1c28000804b1544098402182f2013200dc1810025005e06089d08017019c2ad4001804a009c00b801b00160abc00081110062035410982bd004200ba012c0170016006c01382af000204440188072804302c408d82b7013d002e00b800b0562005c00582ab004216640a84021857a009c00b800b055600bc0ba808f00660adc06d82670231002e00580210136014402a80170036009c0008111054e0144009855d0096157c057806d0006111c0b384eb1ced002e00b800b01aa08cc15e81708017006c005801680430af4069802f04ce024200dc2bd004a006c00b802d01aa089403b401b804200b404d8029024e009c076801b002e08a40cb402d802e026c014802d03b2009c00b8001006a0354112809f0162004c05b8347023500d6076810b023a025c27d80a4805b026c01480ef002600b401a803b0142))) (q (ReplayFast.packedGroup 2 0x2cc06480c308c604a42f880cd01ba101416682f109b2153c18c400d800a002c72f80af00fe001c1938082800700140058e5f015e01fc000800701060234193800f000e020c4e98941092201d46e78e6a8003001c041800b1cbe02bc0c38005001e0514072805d02b609440388d97058201fc006814d05a6) (q (ReplayFast.packedGroup 1 0x3c03f814d000607fc006880d097e078401087350e6e04ac03380690dba05ac3868027002e0234063800913a60064008838301d50046227853d030e) (ReplayFast.packedGroup 0 0x2c1e2800b1bae000400380830016397c0578501000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22218 : (runProg 6 (evenMask 217) (s22218,get4 s22218 0) p22218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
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
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h56 h58 h62 h64 h78 h80 h87 h90 h102 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s22218 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4518,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z992,(R Z5804 u124 124),Z992,Z992⟩,⟨Z1771,(R Z7485 u64 64),Z1771,Z1771⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨Z178,Z4844,Z178,Z178⟩,⟨Z1115,(R Z6839 u28 28),Z1115,Z1115⟩,⟨(R Z2047 u111 111),(R Z7710 u58 58),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3321⟩,⟨⟨(R Z379 u16 16),Z5210,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1306,(R (R Z7053 u16 16) u80 80),Z1306,Z1306⟩,(R u43 Z2249 43),Z3633⟩,⟨⟨(R Z617 u80 80),(R Z5496 u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u26 Z1530 26),(R (R Z7335 u16 16) u80 80),(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u113 Z2517 113),Z3992⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4578 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1024,(R (R (R Z5857 u56 56) u120 120) u124 124),Z1024,Z1024⟩,⟨Z1852,Z7569,Z1852,Z1852⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u65 Z221 65),(R (R Z4894 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,(R Z6907 u28 28),Z1146,Z1146⟩,⟨Z2093,(R (R (R Z7768 u28 28) u58 58) u64 64),Z2093,Z2093⟩,Z3397⟩,⟨⟨(R u65 Z434 65),Z5279,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R (R Z7180 u16 16) u80 80),Z1390,Z1390⟩,(R u45 Z2312 45),Z3710⟩,⟨⟨(R u78 Z716 78),(R (R Z5676 u56 56) u120 120),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u87 Z1600 87),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u113 Z2553 113),Z4102⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4680 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1064 u23 23),(R Z6486 u58 58),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1884,(R Z7617 u64 64),Z1884,Z1884⟩,(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z275 78),Z4961,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u87 Z1190 87),Z6937,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2201,(R Z7836 u64 64),Z2201,Z2201⟩,Z3498⟩,⟨⟨(R u78 Z498 78),(R (R Z5369 u56 56) u120 120),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z7293 u16 16) u80 80),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R u62 (R u45 Z2335 45) 62),Z3764⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5717 u102 102),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u127 (R u87 Z1616 87) 127),(R (R (R Z7390 u16 16) u58 58) u80 80),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,Z2628,(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1099,(R (R Z6767 u16 16) u80 80),Z1099,Z1099⟩,⟨Z1965,Z7654,Z1965,Z1965⟩,(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨(R u87 Z336 87),Z5016,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1232 87),(R Z6992 u28 28),(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u107 Z2228 107),Z3575⟩,⟨⟨(R u107 Z558 107),(R (R Z5450 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1499,(R (R (R Z7310 u16 16) u28 28) u80 80),Z1499,Z1499⟩,(R Z2482 u111 111),Z3859⟩,⟨⟨(R Z930 u90 90),Z5755,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1664,(R Z7432 u58 58),Z1664,Z1664⟩,(R u113 Z2712 113),(R (R Z4354 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4534,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,(R (R (R Z5819 u56 56) u102 102) u120 120),Z999,Z999⟩,⟨(R Z1780 u102 102),(R Z7500 u64 64),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z183,Z4854,Z183,Z183⟩,⟨Z1128,Z6851,Z1128,Z1128⟩,⟨Z2051,(R (R Z7732 u58 58) u64 64),Z2051,Z2051⟩,Z3328⟩,⟨⟨Z386,(R Z5219 u124 124),Z386,Z386⟩,⟨(R u26 Z1324 26),(R (R (R Z7066 u16 16) u58 58) u80 80),(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u107 Z2269 107),Z3654⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5654,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1547,(R (R (R Z7341 u16 16) u58 58) u80 80),Z1547,Z1547⟩,(R u113 Z2521 113),Z4032⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4600,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1028,(R (R Z6238 u16 16) u80 80),Z1028,Z1028⟩,⟨Z1859,Z7579,Z1859,Z1859⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u65 Z232 65),Z4925,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1177 87),(R (R Z6919 u16 16) u80 80),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2100 u120 120),Z7776,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3433⟩,⟨⟨Z455,(R (R Z5294 u56 56) u120 120),Z455,Z455⟩,⟨Z1407,(R (R Z7185 u16 16) u80 80),Z1407,Z1407⟩,(R u109 Z2317 109),Z3716⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R Z5683 u56 56) u102 102) u120 120),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1604,(R (R Z7363 u16 16) u80 80),Z1604,Z1604⟩,(R u113 Z2557 113),(R (R Z4107 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4694 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1070 87),(R Z6681 u58 58),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1888,(R Z7629 u64 64),Z1888,Z1888⟩,Z3105⟩,⟨⟨(R u78 Z290 78),Z4993,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1196 87),(R Z6958 u64 64),(R u87 Z1196 87),(R u87 Z1196 87)⟩,Z2206,Z3506⟩,⟨⟨Z512,(R Z5382 u102 102),Z512,Z512⟩,⟨Z1468,(R (R (R Z7297 u16 16) u28 28) u80 80),Z1468,Z1468⟩,(R u109 (R u78 Z2362 78) 109),Z3774⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5721 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1627,(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),Z1627,Z1627⟩,(R Z2651 u56 56),Z4268⟩⟩,⟨⟨⟨Z146,Z4775,Z146,Z146⟩,⟨Z1103,(R (R Z6774 u16 16) u80 80),Z1103,Z1103⟩,⟨Z2018,(R Z7659 u64 64),Z2018,Z2018⟩,(R u127 Z3242 127)⟩,⟨⟨(R u87 Z346 87),Z5023,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1239,(R (R Z7000 u28 28) u64 64),Z1239,Z1239⟩,(R u107 Z2234 107),Z3593⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5460 u56 56) u120 120),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1514,(R (R Z7320 u16 16) u80 80),Z1514,Z1514⟩,(R u49 Z2505 49),Z3863⟩,⟨⟨(R Z934 u90 90),Z5768,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1674 u80 80),(R Z7449 u28 28),(R Z1674 u80 80),(R Z1674 u80 80)⟩,(R u113 Z2719 113),Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4560 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1008,(R (R (R (R Z5832 u56 56) u102 102) u120 120) u124 124),Z1008,Z1008⟩,⟨(R u107 Z1815 107),Z7531,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u127 (R u87 Z2831 87) 127)⟩,⟨⟨Z187,(R (R Z4864 u56 56) u120 120),Z187,Z187⟩,⟨Z1135,(R Z6873 u64 64),Z1135,Z1135⟩,⟨Z2058,(R (R Z7739 u28 28) u58 58),Z2058,Z2058⟩,Z3352⟩,⟨⟨Z395,(R Z5255 u124 124),Z395,Z395⟩,⟨Z1360,Z7140,Z1360,Z1360⟩,(R u107 Z2275 107),Z3680⟩,⟨⟨(R u109 Z659 109),(R (R Z5659 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z7345 u16 16) u80 80),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,(R u49 Z2526 49),Z4060⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4612 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,(R (R Z6257 u16 16) u80 80),Z1032,Z1032⟩,⟨Z1866,(R (R Z7595 u28 28) u58 58),Z1866,Z1866⟩,(R u43 Z3009 43)⟩,⟨⟨Z244,(R (R Z4933 u56 56) u120 120),Z244,Z244⟩,⟨(R u87 Z1181 87),(R (R Z6925 u16 16) u80 80),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7787,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3460⟩,⟨⟨(R u26 Z469 26),(R (R Z5303 u56 56) u120 120),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1412,(R Z7228 u28 28),Z1412,Z1412⟩,(R u109 Z2326 109),Z3739⟩,⟨⟨Z724,(R (R Z5694 u56 56) u120 120),Z724,Z724⟩,⟨(R u127 Z1608 127),(R (R Z7367 u16 16) u80 80),(R u127 Z1608 127),(R u127 Z1608 127)⟩,(R u49 Z2579 49),(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4700 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1082 87),Z6722,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z1898 45),(R Z7641 u58 58),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R Z323 u23 23),(R Z4999 u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1201,(R Z6969 u58 58),Z1201,Z1201⟩,(R u43 Z2214 43),Z3525⟩,⟨⟨(R u107 Z542 107),Z5403,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1487,(R (R Z7302 u16 16) u80 80),Z1487,Z1487⟩,Z2435,Z3800⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5728 u56 56) u102 102) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z7414,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R Z2678 u124 124),(R (R Z4300 u56 56) u120 120)⟩⟩,⟨⟨⟨Z161,Z4801,Z161,Z161⟩,⟨Z1107,Z6789,Z1107,Z1107⟩,⟨Z2023,(R (R Z7687 u58 58) u64 64),Z2023,Z2023⟩,(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨Z356,(R (R Z5038 u56 56) u120 120),Z356,Z356⟩,⟨Z1254,Z7005,Z1254,Z1254⟩,(R (R u107 Z2241 107) u111 111),Z3613⟩,⟨⟨Z599,Z5476,Z599,Z599⟩,⟨Z1518,(R (R Z7324 u16 16) u80 80),Z1518,Z1518⟩,(R u113 Z2509 113),Z3873⟩,⟨⟨Z960,(R (R Z5775 u56 56) u120 120),Z960,Z960⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7454,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u62 Z2742 62),Z4479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4573 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1020,(R Z5844 u124 124),Z1020,Z1020⟩,⟨Z1838,Z7552,Z1838,Z1838⟩,(R u113 Z2928 113)⟩,⟨⟨Z191,(R (R Z4885 u56 56) u120 120),Z191,Z191⟩,⟨Z1142,(R (R Z6885 u16 16) u80 80),Z1142,Z1142⟩,⟨Z2067,(R (R Z7761 u28 28) u58 58),Z2067,Z2067⟩,Z3378⟩,⟨⟨(R Z404 u80 80),(R (R Z5264 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1384 u28 28),(R (R Z7176 u16 16) u80 80),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u45 Z2301 45),Z3686⟩,⟨⟨(R u78 Z702 78),(R (R Z5668 u56 56) u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1578,(R (R (R Z7354 u16 16) u28 28) u80 80),Z1578,Z1578⟩,(R u113 Z2549 113),Z4078⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4636 u56 56) u102 102) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1038,Z1038⟩,⟨Z1873,Z7601,Z1873,Z1873⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z268 u14 14),Z4954,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u87 Z1186 87),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2155,(R (R Z7817 u58 58) u64 64),Z2155,Z2155⟩,Z3465⟩,⟨⟨(R Z481 u14 14),(R Z5355 u102 102),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1456,(R (R Z7255 u28 28) u58 58),Z1456,Z1456⟩,(R u45 Z2330 45),Z3760⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5702 u56 56) u120 120) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1612 87),(R (R (R Z7381 u16 16) u58 58) u80 80),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2605 113),Z4196⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R Z6763 u64 64),Z1095,Z1095⟩,⟨Z1944,(R Z7648 u28 28),Z1944,Z1944⟩,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨Z331,Z5007,Z331,Z331⟩,⟨Z1218,Z6978,Z1218,Z1218⟩,(R u43 Z2222 43),Z3569⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5412 u56 56) u120 120) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1493,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1493,Z1493⟩,(R (R Z2459 u16 16) u64 64),Z3825⟩,⟨⟨(R u26 Z894 26),(R Z5740 u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1656,(R Z7422 u64 64),Z1656,Z1656⟩,(R u49 Z2687 49),Z4327⟩⟩,⟨⟨⟨Z173,(R Z4810 u124 124),Z173,Z173⟩,⟨Z1111,Z6814,Z1111,Z1111⟩,⟨Z2038,Z7701,Z2038,Z2038⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z366,(R (R Z5047 u56 56) u120 120),Z366,Z366⟩,⟨(R Z1301 u90 90),(R Z7032 u58 58),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u43 Z2245 43),Z3618⟩,⟨⟨(R Z613 u80 80),(R (R Z5490 u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u62 Z1523 62),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u62 Z1523 62),(R u62 Z1523 62)⟩,(R u113 Z2513 113),Z3878⟩,⟨⟨Z971,(R (R Z5793 u102 102) u124 124),Z971,Z971⟩,⟨Z1742,(R Z7460 u64 64),Z1742,Z1742⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4520,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z993,(R (R Z5807 u56 56) u120 120),Z993,Z993⟩,⟨Z1772,(R (R Z7488 u58 58) u64 64),Z1772,Z1772⟩,(R (R (R Z2786 u102 102) u120 120) u126 126)⟩,⟨⟨Z179,(R (R Z4845 u56 56) u120 120),Z179,Z179⟩,⟨Z1118,Z6848,Z1118,Z1118⟩,⟨(R Z2048 u111 111),Z7718,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3322⟩,⟨⟨Z380,Z5211,Z380,Z380⟩,⟨(R u26 Z1312 26),(R (R Z7055 u16 16) u80 80),(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u43 Z2250 43),Z3635⟩,⟨⟨Z618,(R (R Z5499 u56 56) u120 120),Z618,Z618⟩,⟨(R u62 (R u26 Z1532 26) 62),(R (R Z7336 u16 16) u80 80),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,(R u113 Z2518 113),Z4006⟩⟩,⟨⟨⟨Z35,(R Z4592 u102 102),Z35,Z35⟩,⟨Z1025,(R (R (R Z5863 u56 56) u120 120) u124 124),Z1025,Z1025⟩,⟨Z1853,Z7574,Z1853,Z1853⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u65 Z225 65),(R Z4895 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1147,Z6913,Z1147,Z1147⟩,⟨(R (R Z2096 u102 102) u120 120),Z7771,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,Z3399⟩,⟨⟨(R u65 Z440 65),Z5280,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,(R (R Z7181 u16 16) u80 80),Z1391,Z1391⟩,(R u109 Z2314 109),Z3712⟩,⟨⟨(R u78 Z717 78),(R Z5677 u124 124),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1601,(R (R (R (R Z7360 u16 16) u28 28) u58 58) u80 80),Z1601,Z1601⟩,(R u113 Z2554 113),Z4104⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4682 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1065 u23 23),Z6578,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1885,Z7623,Z1885,Z1885⟩,(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z281 78),(R (R Z4962 u56 56) u120 120),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u87 Z1191 87),Z6942,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2202,(R Z7844 u58 58),Z2202,Z2202⟩,Z3500⟩,⟨⟨Z500,(R Z5370 u124 124),Z500,Z500⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z7294 u16 16) u80 80),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u62 (R u45 Z2337 45) 62),Z3765⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5718,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u127 Z1617 127),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u127 Z1617 127),(R u127 Z1617 127)⟩,Z2636,(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4772,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1100,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1100,Z1100⟩,⟨Z1967,Z7655,Z1967,Z1967⟩,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R u87 Z340 87),(R (R Z5017 u56 56) u120 120),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1233 87),(R Z6995 u28 28),(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u107 Z2229 107),Z3578⟩,⟨⟨Z565,(R Z5451 u124 124),Z565,Z565⟩,⟨Z1500,(R (R Z7311 u16 16) u80 80),Z1500,Z1500⟩,(R (R Z2483 u80 80) u111 111),Z3860⟩,⟨⟨(R Z931 u90 90),Z5756,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1666,(R Z7433 u64 64),Z1666,Z1666⟩,(R u113 Z2713 113),(R (R Z4356 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4536,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,(R (R (R Z5824 u56 56) u102 102) u120 120),Z1001,Z1001⟩,⟨(R Z1782 u102 102),(R Z7511 u64 64),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u127 Z2827 127)⟩,⟨⟨Z184,(R (R Z4855 u56 56) u120 120),Z184,Z184⟩,⟨Z1129,Z6852,Z1129,Z1129⟩,⟨Z2053,(R Z7733 u28 28),Z2053,Z2053⟩,Z3337⟩,⟨⟨Z389,Z5247,Z389,Z389⟩,⟨(R (R (R u26 Z1329 26) u28 28) u58 58),(R (R (R Z7067 u16 16) u64 64) u80 80),(R (R (R u26 Z1329 26) u28 28) u58 58),(R (R (R u26 Z1329 26) u28 28) u58 58)⟩,(R u107 Z2270 107),Z3656⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5655 u102 102),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u78 Z1548 78),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u78 Z1548 78),(R u78 Z1548 78)⟩,Z2522,(R (R Z4034 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4604,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1029,(R (R Z6242 u16 16) u80 80),Z1029,Z1029⟩,⟨Z1861,Z7584,Z1861,Z1861⟩,Z2999⟩,⟨⟨(R u65 Z233 65),Z4927,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1178 87),(R (R Z6920 u16 16) u80 80),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R (R Z2101 u102 102) u120 120),Z7777,(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,Z3434⟩,⟨⟨Z459,Z5298,Z459,Z459⟩,⟨Z1408,(R (R (R Z7186 u16 16) u58 58) u80 80),Z1408,Z1408⟩,(R u109 Z2322 109),Z3722⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R (R Z5684 u102 102) u124 124),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u127 Z1605 127),(R (R Z7364 u16 16) u80 80),(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R u113 Z2558 113),(R (R Z4108 u56 56) u120 120)⟩⟩,⟨⟨⟨Z87,(R (R Z4695 u56 56) u120 120),Z87,Z87⟩,⟨(R u87 Z1071 87),(R Z6694 u58 58),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1889,(R (R Z7632 u58 58) u64 64),Z1889,Z1889⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨(R Z296 u102 102),(R Z4994 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1197 87),Z6959,(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u43 Z2210 43),Z3517⟩,⟨⟨(R u43 Z519 43),(R Z5387 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1471,(R (R Z7298 u16 16) u80 80),Z1471,Z1471⟩,(R u45 (R u43 Z2383 43) 45),Z3793⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5722 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1647 u28 28) u64 64),Z7402,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,Z2670,Z4270⟩⟩,⟨⟨⟨Z158,Z4779,Z158,Z158⟩,⟨Z1104,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1104,Z1104⟩,⟨Z2020,(R Z7672 u64 64),Z2020,Z2020⟩,(R u127 Z3246 127)⟩,⟨⟨Z348,(R (R Z5025 u56 56) u120 120),Z348,Z348⟩,⟨Z1241,Z7002,Z1241,Z1241⟩,(R u107 Z2238 107),Z3595⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5461 u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1515,(R (R Z7321 u16 16) u80 80),Z1515,Z1515⟩,(R u113 Z2506 113),Z3864⟩,⟨⟨Z936,Z5769,Z936,Z936⟩,⟨(R Z1675 u80 80),(R (R Z7451 u28 28) u58 58),(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R u113 Z2720 113),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,Z5838,Z1016,Z1016⟩,⟨(R u107 Z1819 107),Z7532,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u127 (R u87 Z2833 87) 127)⟩,⟨⟨Z188,(R (R Z4872 u56 56) u120 120),Z188,Z188⟩,⟨Z1138,(R Z6877 u64 64),Z1138,Z1138⟩,⟨Z2060,(R (R Z7740 u28 28) u64 64),Z2060,Z2060⟩,Z3357⟩,⟨⟨Z398,Z5259,Z398,Z398⟩,⟨Z1371,(R (R Z7173 u16 16) u80 80),Z1371,Z1371⟩,(R u107 Z2277 107),Z3682⟩,⟨⟨(R u109 Z660 109),(R Z5660 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1572,(R (R (R Z7351 u16 16) u58 58) u80 80),Z1572,Z1572⟩,(R u49 Z2528 49),Z4062⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4624 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1033,(R (R Z6265 u16 16) u80 80),Z1033,Z1033⟩,⟨Z1867,(R (R Z7596 u28 28) u64 64),Z1867,Z1867⟩,(R u43 Z3015 43)⟩,⟨⟨Z247,(R Z4934 u124 124),Z247,Z247⟩,⟨(R u87 Z1182 87),(R (R Z6927 u16 16) u80 80),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7792 u58 58),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3462⟩,⟨⟨(R u26 Z473 26),(R Z5304 u124 124),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1444,(R Z7236 u58 58),Z1444,Z1444⟩,(R u109 Z2327 109),Z3756⟩,⟨⟨(R Z746 u16 16),(R Z5695 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1609 87),(R (R (R Z7368 u16 16) u58 58) u80 80),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u49 Z2588 49),Z4193⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4710 u56 56) u120 120) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1083 87),(R Z6730 u64 64),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u45 Z1899 45),(R Z7642 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z328,Z5003,Z328,Z328⟩,⟨Z1212,(R Z6970 u64 64),Z1212,Z1212⟩,(R u43 Z2216 43),Z3528⟩,⟨⟨(R u107 Z545 107),(R (R Z5404 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1488,(R (R Z7303 u16 16) u80 80),Z1488,Z1488⟩,(R Z2456 u64 64),Z3810⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5734 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z7418,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,(R (R Z2679 u120 120) u124 124),Z4324⟩⟩,⟨⟨⟨Z164,Z4802,Z164,Z164⟩,⟨Z1108,(R Z6792 u64 64),Z1108,Z1108⟩,⟨Z2025,(R Z7693 u28 28),Z2025,Z2025⟩,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨Z359,Z5042,Z359,Z359⟩,⟨(R u26 Z1255 26),Z7006,(R u26 Z1255 26),(R u26 Z1255 26)⟩,Z2242,Z3614⟩,⟨⟨Z605,(R (R Z5477 u56 56) u120 120),Z605,Z605⟩,⟨Z1519,(R (R Z7327 u16 16) u80 80),Z1519,Z1519⟩,(R u113 Z2510 113),Z3874⟩,⟨⟨(R u87 Z967 87),(R (R Z5779 u56 56) u120 120),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7456,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u62 Z2751 62),(R Z4482 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4574 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1021,(R (R (R Z5847 u56 56) u120 120) u124 124),Z1021,Z1021⟩,⟨Z1847,(R Z7560 u64 64),Z1847,Z1847⟩,(R u113 Z2934 113)⟩,⟨⟨(R u1 Z200 1),Z4889,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1143,Z6892,Z1143,Z1143⟩,⟨Z2080,(R (R Z7762 u28 28) u64 64),Z2080,Z2080⟩,Z3380⟩,⟨⟨(R Z405 u80 80),(R Z5265 u124 124),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1387,(R (R Z7177 u16 16) u80 80),Z1387,Z1387⟩,(R u45 Z2309 45),Z3688⟩,⟨⟨(R u78 Z703 78),(R Z5672 u102 102),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1584,(R (R (R Z7355 u16 16) u28 28) u80 80),Z1584,Z1584⟩,(R u113 Z2550 113),Z4080⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4660 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1040,(R Z6310 u28 28),Z1040,Z1040⟩,⟨Z1876,(R Z7603 u58 58),Z1876,Z1876⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R Z269 u14 14),Z4955,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1187 87),Z6933,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2176 u58 58),(R Z7822 u64 64),(R Z2176 u58 58),(R Z2176 u58 58)⟩,Z3467⟩,⟨⟨(R u78 Z486 78),(R (R Z5359 u56 56) u120 120),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1460 u90 90),(R (R Z7256 u28 28) u64 64),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u45 Z2331 45),Z3761⟩,⟨⟨Z750,Z5711,Z750,Z750⟩,⟨(R u127 (R u87 Z1613 87) 127),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,(R u113 Z2616 113),Z4218⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4745,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1096,(R (R Z6764 u16 16) u80 80),Z1096,Z1096⟩,⟨Z1949,(R (R Z7650 u28 28) u58 58),Z1949,Z1949⟩,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨(R u87 Z332 87),(R (R Z5008 u56 56) u120 120),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1228 87),(R Z6980 u58 58),(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R u43 Z2223 43),Z3570⟩,⟨⟨(R u107 Z554 107),Z5443,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1494,(R (R Z7307 u16 16) u80 80),Z1494,Z1494⟩,(R (R Z2460 u16 16) u64 64),Z3830⟩,⟨⟨Z906,(R (R Z5743 u56 56) u120 120),Z906,Z906⟩,⟨Z1658,(R Z7424 u28 28),Z1658,Z1658⟩,(R u49 Z2688 49),Z4328⟩⟩,⟨⟨⟨Z174,Z4838,Z174,Z174⟩,⟨Z1112,(R Z6817 u64 64),Z1112,Z1112⟩,⟨(R Z2043 u111 111),(R Z7703 u58 58),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3317⟩,⟨⟨Z369,(R Z5048 u124 124),Z369,Z369⟩,⟨(R Z1302 u90 90),(R Z7033 u64 64),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u43 Z2246 43),Z3619⟩,⟨⟨(R Z614 u80 80),(R Z5491 u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u26 Z1524 26),(R (R Z7332 u16 16) u80 80),(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u113 Z2514 113),Z3879⟩,⟨⟨(R u87 Z979 87),(R (R Z5798 u56 56) u120 120),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1754,Z7474,Z1754,Z1754⟩,(R (R Z2782 u120 120) u126 126),Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4524 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,(R Z5808 u124 124),Z995,Z995⟩,⟨Z1777,Z7490,Z1777,Z1777⟩,Z2787⟩,⟨⟨Z181,(R Z4846 u124 124),Z181,Z181⟩,⟨Z1126,Z6849,Z1126,Z1126⟩,⟨Z2049,(R Z7722 u64 64),Z2049,Z2049⟩,Z3325⟩,⟨⟨Z382,Z5213,Z382,Z382⟩,⟨(R u26 Z1313 26),(R (R Z7056 u16 16) u80 80),(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u43 Z2251 43),Z3641⟩,⟨⟨(R u45 Z634 45),(R Z5500 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u62 Z1534 62),(R (R Z7338 u16 16) u80 80),(R u62 Z1534 62),(R u62 Z1534 62)⟩,(R u113 Z2519 113),Z4008⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4596,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1026,(R (R Z6170 u16 16) u80 80),Z1026,Z1026⟩,⟨Z1856,(R Z7576 u58 58),Z1856,Z1856⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4898 u56 56) u120 120) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1175 87),(R (R Z6917 u16 16) u80 80),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R (R Z2098 u102 102) u120 120),Z7772,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,Z3413⟩,⟨⟨(R u65 Z446 65),(R (R Z5281 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R (R Z7182 u16 16) u80 80),Z1394,Z1394⟩,(R u109 Z2315 109),Z3713⟩,⟨⟨(R (R u78 Z718 78) u80 80),(R Z5681 u102 102),(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R u127 Z1602 127),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u127 Z1602 127),(R u127 Z1602 127)⟩,(R u113 Z2555 113),(R (R Z4105 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4684 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1067,(R Z6594 u58 58),Z1067,Z1067⟩,⟨Z1886,(R Z7626 u64 64),Z1886,Z1886⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u78 Z284 78),(R Z4963 u124 124),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1193 87),(R Z6945 u64 64),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2203,(R (R Z7851 u58 58) u64 64),Z2203,Z2203⟩,Z3501⟩,⟨⟨(R u78 Z503 78),Z5377,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1466,(R (R Z7295 u16 16) u80 80),Z1466,Z1466⟩,(R u109 Z2356 109),Z3769⟩,⟨⟨(R Z776 u111 111),Z5719,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u127 (R u87 Z1618 87) 127),(R (R (R Z7393 u16 16) u58 58) u80 80),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,Z2643,(R Z4242 u124 124)⟩⟩,⟨⟨⟨Z139,Z4773,Z139,Z139⟩,⟨Z1101,(R (R Z6770 u16 16) u80 80),Z1101,Z1101⟩,⟨Z2006,Z7656,Z2006,Z2006⟩,(R u127 Z3239 127)⟩,⟨⟨(R u87 Z342 87),(R Z5018 u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1235 87),(R Z6997 u28 28),(R u87 Z1235 87),(R u87 Z1235 87)⟩,(R u107 Z2230 107),Z3589⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5455,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1501,(R (R (R Z7318 u16 16) u58 58) u80 80),Z1501,Z1501⟩,(R (R Z2484 u80 80) u111 111),Z3861⟩,⟨⟨Z932,(R (R Z5757 u56 56) u120 120),Z932,Z932⟩,⟨Z1669,Z7435,Z1669,Z1669⟩,(R u113 Z2714 113),(R Z4358 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4538 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,(R (R Z5825 u102 102) u124 124),Z1002,Z1002⟩,⟨Z1784,(R Z7522 u28 28),Z1784,Z1784⟩,(R u127 (R u87 Z2828 87) 127)⟩,⟨⟨Z185,(R Z4860 u102 102),Z185,Z185⟩,⟨Z1132,(R Z6868 u64 64),Z1132,Z1132⟩,⟨Z2054,(R Z7734 u28 28),Z2054,Z2054⟩,Z3339⟩,⟨⟨Z391,Z5249,Z391,Z391⟩,⟨(R (R (R u26 Z1330 26) u28 28) u58 58),Z7086,(R (R (R u26 Z1330 26) u28 28) u58 58),(R (R (R u26 Z1330 26) u28 28) u58 58)⟩,(R u107 Z2272 107),Z3672⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5657,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u78 Z1553 78),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u49 Z2523 49),(R (R Z4036 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4606 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,(R (R Z6250 u16 16) u80 80),Z1030,Z1030⟩,⟨Z1863,(R Z7588 u28 28),Z1863,Z1863⟩,(R u43 Z3002 43)⟩,⟨⟨(R u65 Z237 65),Z4928,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1179 87),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7780 u58 58),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3437⟩,⟨⟨(R u26 Z462 26),(R (R Z5299 u56 56) u120 120),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1409,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1409,Z1409⟩,(R u109 Z2324 109),Z3733⟩,⟨⟨(R u78 Z722 78),(R (R Z5689 u56 56) u120 120),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u87 Z1606 87),(R (R Z7365 u16 16) u80 80),(R u87 Z1606 87),(R u87 Z1606 87)⟩,Z2574,(R Z4109 u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z4696 u56 56) u120 120),Z88,Z88⟩,⟨(R u87 Z1072 87),(R (R Z6710 u58 58) u64 64),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1890,(R Z7633 u28 28),Z1890,Z1890⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨Z300,Z4997,Z300,Z300⟩,⟨(R u87 Z1198 87),Z6962,(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u43 Z2212 43),Z3521⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5393 u56 56) u102 102) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1477,(R (R Z7300 u16 16) u80 80),Z1477,Z1477⟩,(R u45 (R u43 Z2393 43) 45),Z3794⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5726 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z7411,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R (R Z2675 u120 120) u124 124),Z4292⟩⟩,⟨⟨⟨Z159,(R (R Z4780 u56 56) u120 120),Z159,Z159⟩,⟨Z1105,Z6780,Z1105,Z1105⟩,⟨Z2021,(R Z7683 u58 58),Z2021,Z2021⟩,(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨Z353,(R Z5026 u124 124),Z353,Z353⟩,⟨Z1244,Z7003,Z1244,Z1244⟩,(R u107 Z2239 107),Z3596⟩,⟨⟨Z593,(R (R Z5469 u56 56) u120 120),Z593,Z593⟩,⟨Z1516,(R (R (R Z7322 u16 16) u28 28) u80 80),Z1516,Z1516⟩,(R u113 Z2507 113),Z3866⟩,⟨⟨(R Z957 u23 23),(R (R Z5770 u56 56) u120 120),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1676 u80 80),(R (R Z7452 u28 28) u64 64),(R Z1676 u80 80),(R Z1676 u80 80)⟩,(R u113 Z2726 113),Z4477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1017,(R (R Z5839 u56 56) u120 120),Z1017,Z1017⟩,⟨Z1833,Z7535,Z1833,Z1833⟩,(R u113 Z2921 113)⟩,⟨⟨Z189,(R Z4873 u124 124),Z189,Z189⟩,⟨Z1139,(R Z6880 u64 64),Z1139,Z1139⟩,⟨Z2062,(R (R Z7752 u28 28) u58 58),Z2062,Z2062⟩,Z3372⟩,⟨⟨(R Z400 u80 80),Z5262,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1381 u28 28),(R (R Z7174 u16 16) u80 80),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u45 Z2299 45),Z3683⟩,⟨⟨(R u109 Z663 109),(R Z5664 u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1573,(R (R (R Z7352 u16 16) u64 64) u80 80),Z1573,Z1573⟩,(R u49 Z2529 49),Z4064⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4628 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1034,(R (R Z6278 u16 16) u80 80),Z1034,Z1034⟩,⟨Z1869,Z7598,Z1869,Z1869⟩,(R u43 Z3019 43)⟩,⟨⟨Z251,(R (R Z4948 u56 56) u120 120),Z251,Z251⟩,⟨(R u87 Z1184 87),(R (R Z6928 u16 16) u80 80),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7796 u58 58) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3463⟩,⟨⟨(R u26 Z475 26),(R (R (R Z5307 u56 56) u120 120) u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1445,(R Z7237 u64 64),Z1445,Z1445⟩,(R (R u109 Z2328 109) u111 111),Z3758⟩,⟨⟨(R Z747 u16 16),(R (R Z5698 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1610,(R (R (R Z7369 u16 16) u64 64) u80 80),Z1610,Z1610⟩,(R u113 Z2603 113),Z4194⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4712 u56 56) u120 120) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1084 87),(R (R Z6732 u16 16) u80 80),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u109 Z1931 109),(R Z7643 u28 28),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u87 Z329 87),(R Z5004 u102 102),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1213,(R Z6972 u28 28),Z1213,Z1213⟩,(R u43 Z2217 43),Z3564⟩,⟨⟨(R u107 Z547 107),(R (R Z5408 u56 56) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1489,(R (R Z7304 u16 16) u80 80),Z1489,Z1489⟩,(R Z2457 u16 16),Z3817⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5738,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1652,Z7419,Z1652,Z1652⟩,(R (R Z2680 u120 120) u124 124),Z4325⟩⟩,⟨⟨⟨Z165,Z4804,Z165,Z165⟩,⟨Z1109,(R Z6805 u64 64),Z1109,Z1109⟩,⟨Z2029,(R (R Z7695 u28 28) u58 58),Z2029,Z2029⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z360,(R (R Z5043 u56 56) u120 120),Z360,Z360⟩,⟨Z1292,(R Z7021 u64 64),Z1292,Z1292⟩,(R u43 Z2243 43),Z3615⟩,⟨⟨Z611,(R Z5478 u124 124),Z611,Z611⟩,⟨(R u26 Z1520 26),(R (R Z7328 u16 16) u80 80),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u113 Z2511 113),Z3875⟩,⟨⟨(R u87 Z968 87),(R (R (R Z5783 u56 56) u120 120) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7457,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u62 Z2754 62),(R Z4484 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4575 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1022,(R (R Z5853 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1849,(R Z7563 u64 64),Z1849,Z1849⟩,(R u113 Z2937 113)⟩,⟨⟨(R u1 Z206 1),(R (R Z4890 u56 56) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1144,Z6902,Z1144,Z1144⟩,⟨Z2082,(R (R Z7764 u28 28) u58 58),Z2082,Z2082⟩,Z3388⟩,⟨⟨Z406,(R (R Z5273 u56 56) u120 120),Z406,Z406⟩,⟨Z1388,(R (R (R Z7178 u16 16) u28 28) u80 80),Z1388,Z1388⟩,(R u45 Z2310 45),Z3707⟩,⟨⟨(R u78 Z705 78),Z5674,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R (R Z1598 u23 23) u63 63),(R (R (R Z7356 u16 16) u28 28) u80 80),(R (R Z1598 u23 23) u63 63),(R (R Z1598 u23 23) u63 63)⟩,(R u113 Z2551 113),Z4082⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4674,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1041,(R Z6342 u58 58),Z1041,Z1041⟩,⟨Z1877,(R Z7604 u64 64),Z1877,Z1877⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R Z272 u14 14),(R Z4958 u102 102),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 Z1188 87),Z6934,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2177,(R (R Z7832 u58 58) u64 64),Z2177,Z2177⟩,Z3488⟩,⟨⟨(R u78 Z492 78),Z5364,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z7263 u58 58),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u62 (R u45 Z2332 45) 62),Z3762⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5712,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u127 Z1614 127),(R (R (R Z7386 u16 16) u58 58) u80 80),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u113 Z2617 113),Z4234⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4747 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1097,(R (R Z6765 u16 16) u80 80),Z1097,Z1097⟩,⟨Z1955,(R (R Z7651 u28 28) u64 64),Z1955,Z1955⟩,(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨⟨(R u87 Z334 87),(R Z5009 u124 124),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1229 87),(R Z6981 u64 64),(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u43 Z2224 43),Z3572⟩,⟨⟨(R u107 Z556 107),Z5448,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1497,(R (R Z7308 u16 16) u80 80),Z1497,Z1497⟩,Z2475,Z3854⟩,⟨⟨Z921,(R Z5744 u124 124),Z921,Z921⟩,⟨Z1660,Z7425,Z1660,Z1660⟩,(R u49 Z2694 49),Z4348⟩⟩,⟨⟨⟨Z175,Z4839,Z175,Z175⟩,⟨Z1113,Z6820,Z1113,Z1113⟩,⟨(R Z2044 u111 111),(R Z7704 u64 64),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3318⟩,⟨⟨Z372,(R (R (R Z5051 u56 56) u120 120) u124 124),Z372,Z372⟩,⟨(R Z1304 u90 90),(R (R Z7036 u58 58) u64 64),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u43 Z2247 43),Z3620⟩,⟨⟨Z615,Z5494,Z615,Z615⟩,⟨(R u62 (R u26 Z1526 26) 62),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,(R u113 Z2515 113),Z3881⟩,⟨⟨Z986,Z5802,Z986,Z986⟩,⟨Z1755,Z7479,Z1755,Z1755⟩,(R (R Z2783 u102 102) u120 120),(R (R Z4498 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4532,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z996,(R (R (R Z5811 u56 56) u120 120) u124 124),Z996,Z996⟩,⟨(R Z1779 u102 102),Z7492,(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R (R (R Z2809 u23 23) u56 56) u63 63)⟩,⟨⟨Z182,Z4849,Z182,Z182⟩,⟨Z1127,Z6850,Z1127,Z1127⟩,⟨Z2050,(R Z7729 u64 64),Z2050,Z2050⟩,Z3327⟩,⟨⟨Z383,(R (R Z5218 u56 56) u120 120),Z383,Z383⟩,⟨(R u26 Z1315 26),(R (R Z7059 u16 16) u80 80),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u43 Z2252 43),Z3653⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z5503 u56 56) u120 120) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R (R Z7339 u16 16) u80 80),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,(R u113 Z2520 113),Z4012⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4598,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,Z6174,Z1027,Z1027⟩,⟨Z1858,(R Z7577 u64 64),Z1858,Z1858⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u65 Z227 65),Z4922,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1176 87),(R (R Z6918 u16 16) u80 80),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R (R Z2099 u102 102) u120 120),(R Z7775 u64 64),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,Z3432⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5288 u56 56) u102 102) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,(R (R Z7184 u16 16) u80 80),Z1395,Z1395⟩,(R u109 Z2316 109),Z3715⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z5682 u102 102),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u87 Z1603 87),(R (R Z7362 u16 16) u80 80),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u113 Z2556 113),(R (R Z4106 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4693 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1068 u23 23),Z6606,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1887,(R Z7628 u58 58),Z1887,Z1887⟩,(R (R (R Z3078 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z287 78),Z4991,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u87 Z1195 87),Z6950,(R u87 Z1195 87),(R u87 Z1195 87)⟩,Z2204,Z3505⟩,⟨⟨(R Z509 u90 90),(R (R Z5378 u56 56) u120 120),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1467,(R (R Z7296 u16 16) u80 80),Z1467,Z1467⟩,(R u109 (R u78 Z2359 78) 109),Z3773⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5720,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1625,Z1625⟩,Z2648,(R Z4244 u124 124)⟩⟩,⟨⟨⟨Z141,Z4774,Z141,Z141⟩,⟨Z1102,(R (R Z6773 u16 16) u80 80),Z1102,Z1102⟩,⟨Z2017,(R Z7658 u58 58),Z2017,Z2017⟩,(R u127 Z3241 127)⟩,⟨⟨(R u87 Z343 87),(R Z5021 u102 102),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1238,(R (R Z6999 u28 28) u58 58),Z1238,Z1238⟩,(R u107 Z2232 107),Z3591⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5459,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1513,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1513,Z1513⟩,(R u49 Z2495 49),Z3862⟩,⟨⟨(R Z933 u90 90),(R (R (R Z5764 u56 56) u102 102) u120 120),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1672 u80 80),(R Z7443 u64 64),(R Z1672 u80 80),(R Z1672 u80 80)⟩,(R u113 Z2718 113),(R Z4360 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4540 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,(R (R (R Z5828 u56 56) u102 102) u120 120),Z1005,Z1005⟩,⟨(R u43 Z1789 43),(R (R Z7530 u28 28) u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u127 Z2830 127)⟩,⟨⟨Z186,Z4862,Z186,Z186⟩,⟨Z1133,Z6869,Z1133,Z1133⟩,⟨Z2056,(R Z7736 u28 28),Z2056,Z2056⟩,Z3351⟩,⟨⟨Z392,(R (R Z5254 u56 56) u120 120),Z392,Z392⟩,⟨(R (R (R u26 Z1333 26) u28 28) u58 58),Z7138,(R (R (R u26 Z1333 26) u28 28) u58 58),(R (R (R u26 Z1333 26) u28 28) u58 58)⟩,(R u107 Z2273 107),Z3677⟩,⟨⟨(R u109 Z657 109),Z5658,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u78 Z1559 78),(R (R Z7344 u16 16) u80 80),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u49 Z2525 49),(R Z4040 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4608 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1031,Z1031⟩,⟨Z1864,(R Z7593 u28 28),Z1864,Z1864⟩,(R u43 Z3007 43)⟩,⟨⟨(R u65 Z239 65),Z4932,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1180 87),(R (R Z6923 u16 16) u80 80),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7782,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3439⟩,⟨⟨Z463,(R Z5300 u124 124),Z463,Z463⟩,⟨Z1411,Z7198,Z1411,Z1411⟩,(R u109 Z2325 109),Z3735⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z5693,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u127 (R u87 Z1607 87) 127),(R (R Z7366 u16 16) u80 80),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,(R u49 Z2576 49),(R Z4111 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4698 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1076,(R (R Z6715 u16 16) u80 80),Z1076,Z1076⟩,⟨(R u45 Z1892 45),Z7634,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z309,(R (R Z4998 u56 56) u120 120),Z309,Z309⟩,⟨(R u87 Z1199 87),Z6967,(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u43 Z2213 43),Z3524⟩,⟨⟨(R u43 Z531 43),(R (R Z5399 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1484,(R (R Z7301 u16 16) u80 80),Z1484,Z1484⟩,(R u45 (R u43 Z2395 43) 45),Z3799⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5727 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7413 u28 28),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R (R Z2676 u120 120) u124 124),Z4296⟩⟩,⟨⟨⟨Z160,(R (R Z4795 u56 56) u120 120),Z160,Z160⟩,⟨Z1106,Z6784,Z1106,Z1106⟩,⟨Z2022,(R Z7684 u64 64),Z2022,Z2022⟩,(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨Z354,(R (R (R Z5032 u56 56) u102 102) u120 120),Z354,Z354⟩,⟨(R Z1253 u120 120),Z7004,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u107 Z2240 107),Z3609⟩,⟨⟨Z594,(R Z5473 u102 102),Z594,Z594⟩,⟨Z1517,(R (R Z7323 u16 16) u80 80),Z1517,Z1517⟩,(R u113 Z2508 113),Z3868⟩,⟨⟨(R Z959 u23 23),Z5774,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7453,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2734,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R (R Z5843 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1837,(R Z7551 u64 64),Z1837,Z1837⟩,(R u113 Z2924 113)⟩,⟨⟨Z190,(R (R (R Z4879 u56 56) u102 102) u120 120),Z190,Z190⟩,⟨Z1140,(R (R Z6883 u58 58) u64 64),Z1140,Z1140⟩,⟨Z2064,(R (R Z7753 u28 28) u64 64),Z2064,Z2064⟩,Z3375⟩,⟨⟨(R Z403 u80 80),Z5263,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1383 u28 28),(R (R Z7175 u16 16) u80 80),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u45 Z2300 45),Z3684⟩,⟨⟨(R u109 Z664 109),Z5667,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1575,(R (R (R Z7353 u16 16) u28 28) u80 80),Z1575,Z1575⟩,(R u49 Z2532 49),Z4076⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4632 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,(R (R (R Z6286 u16 16) u58 58) u80 80),Z1035,Z1035⟩,⟨Z1870,Z7600,Z1870,Z1870⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z263,(R Z4949 u124 124),Z263,Z263⟩,⟨(R u87 Z1185 87),(R (R (R Z6930 u16 16) u58 58) u80 80),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7803,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3464⟩,⟨⟨(R u26 Z479 26),(R (R Z5323 u56 56) u120 120),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1447,(R Z7253 u28 28),Z1447,Z1447⟩,Z2329,Z3759⟩,⟨⟨(R Z748 u16 16),(R Z5699 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 Z1611 127),(R (R (R Z7375 u16 16) u58 58) u80 80),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u113 Z2604 113),Z4195⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4736,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1093,(R (R Z6748 u16 16) u80 80),Z1093,Z1093⟩,⟨(R Z1939 u102 102),(R Z7646 u28 28),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u109 Z3151 109)⟩,⟨⟨Z330,Z5006,Z330,Z330⟩,⟨Z1215,Z6973,Z1215,Z1215⟩,(R u43 Z2218 43),Z3566⟩,⟨⟨(R u107 Z548 107),(R Z5409 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1490,(R (R (R Z7305 u16 16) u58 58) u80 80),Z1490,Z1490⟩,(R (R Z2458 u16 16) u64 64),Z3818⟩,⟨⟨Z883,(R (R Z5739 u56 56) u120 120),Z883,Z883⟩,⟨Z1655,(R Z7421 u58 58),Z1655,Z1655⟩,(R u49 Z2682 49),Z4326⟩⟩,⟨⟨⟨Z172,(R (R Z4809 u56 56) u120 120),Z172,Z172⟩,⟨Z1110,Z6809,Z1110,Z1110⟩,⟨Z2032,(R (R Z7696 u28 28) u64 64),Z2032,Z2032⟩,(R u127 Z3300 127)⟩,⟨⟨Z365,(R Z5044 u124 124),Z365,Z365⟩,⟨Z1293,(R Z7030 u64 64),Z1293,Z1293⟩,(R u43 Z2244 43),Z3616⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5484 u56 56) u102 102) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1521,(R (R (R Z7330 u16 16) u58 58) u80 80),Z1521,Z1521⟩,(R u113 Z2512 113),Z3876⟩,⟨⟨Z970,(R (R (R Z5792 u56 56) u102 102) u120 120),Z970,Z970⟩,⟨Z1731,(R Z7459 u58 58),Z1731,Z1731⟩,(R Z2757 u56 56),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4576 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5854 u124 124),Z1023,Z1023⟩,⟨Z1850,(R Z7568 u28 28),Z1850,Z1850⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u1 Z207 1),(R Z4891 u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1145,Z6905,Z1145,Z1145⟩,⟨Z2084,(R (R Z7765 u28 28) u64 64),Z2084,Z2084⟩,Z3390⟩,⟨⟨(R u1 Z414 1),(R Z5277 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R (R Z7179 u16 16) u80 80),Z1389,Z1389⟩,(R u45 Z2311 45),Z3708⟩,⟨⟨(R u78 Z714 78),Z5675,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1599,(R (R (R Z7357 u16 16) u28 28) u80 80),Z1599,Z1599⟩,(R u113 Z2552 113),(R Z4092 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4676,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,Z6470,Z1042,Z1042⟩,⟨Z1880,Z7608,Z1880,Z1880⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R Z273 u14 14),Z4959,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u87 Z1189 87),(R Z6936 u28 28),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2178 u58 58),Z7833,(R Z2178 u58 58),(R Z2178 u58 58)⟩,Z3496⟩,⟨⟨(R u78 Z496 78),(R Z5365 u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z7292 u58 58) u64 64),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u45 Z2334 45),Z3763⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z5713 u56 56) u120 120),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u87 Z1615 87),(R (R Z7388 u16 16) u80 80),(R u87 Z1615 87),(R u87 Z1615 87)⟩,Z2626,Z4236⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4748 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1098,(R (R Z6766 u16 16) u80 80),Z1098,Z1098⟩,⟨Z1962,Z7652,Z1962,Z1962⟩,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨Z335,(R Z5013 u102 102),Z335,Z335⟩,⟨(R u87 Z1230 87),Z6983,(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u43 Z2225 43),Z3574⟩,⟨⟨(R u107 Z557 107),Z5449,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1498,(R (R Z7309 u16 16) u80 80),Z1498,Z1498⟩,Z2478,Z3858⟩,⟨⟨Z922,(R (R (R Z5747 u56 56) u120 120) u124 124),Z922,Z922⟩,⟨Z1662,Z7430,Z1662,Z1662⟩,(R u113 Z2708 113),Z4352⟩⟩,⟨⟨⟨Z176,Z4843,Z176,Z176⟩,⟨Z1114,(R Z6828 u64 64),Z1114,Z1114⟩,⟨(R Z2046 u111 111),Z7708,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3319⟩,⟨⟨(R Z375 u16 16),(R (R Z5204 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1305 u90 90),(R (R Z7037 u16 16) u80 80),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u43 Z2248 43),Z3632⟩,⟨⟨(R Z616 u80 80),(R (R Z5495 u56 56) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u62 Z1528 62),(R (R Z7334 u16 16) u80 80),(R u62 Z1528 62),(R u62 Z1528 62)⟩,(R u113 Z2516 113),Z3990⟩,⟨⟨Z989,(R (R Z5803 u56 56) u120 120),Z989,Z989⟩,⟨Z1756,(R Z7484 u58 58),Z1756,Z1756⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z4500 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22218 ok22218)
