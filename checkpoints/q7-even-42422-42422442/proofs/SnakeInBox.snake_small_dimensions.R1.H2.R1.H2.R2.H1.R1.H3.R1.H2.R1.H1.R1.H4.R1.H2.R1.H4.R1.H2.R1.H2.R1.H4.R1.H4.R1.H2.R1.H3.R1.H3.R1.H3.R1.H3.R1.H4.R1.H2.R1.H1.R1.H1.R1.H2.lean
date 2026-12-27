import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s35103 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 8781587024572645507120) (lf 57349)) (node (lf 55528894308389) (lf 7600833256674315042832) (lf 55528894308389) (lf 55528894308389)) (node (lf 105565331554472) (lf 9298086849239174463532) (lf 105565331554472) (lf 105565331554472)) (node (lf 1769680) (lf 6272631652368769122316) (lf 1769680) (lf 1769680))) (node (node (lf 756683911430455428) (lf 3178861) (lf 140751447883856) (lf 756683911430455428)) (node (lf 32438747504683) (lf 810742494416699420) (lf 32438747504683) (lf 32438747504683)) (node (lf 69823216672815) (lf 9371810780636921724982) (lf 69823216672815) (lf 69823216672815)) (node (lf 16040943787) (lf 765690009226657806) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911367) (lf 107214061027356) (lf 96217938911367) (lf 96217938911367)) (node (lf 61027123585067) (lf 6420241643651337650206) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436383241) (lf 950356289404665892) (lf 5436383241) (lf 5436383241)) (node (lf 1103514964915290292) (lf 747687702123823140) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087049461892) (lf 864793393975787578) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 864788446912544912) (lf 9297969753449839362088) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 679955) (lf 1153002877594271752) (lf 679955) (lf 679955)) (node (lf 1153061709118619886) (lf 1099005863568244774) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1204363) (lf 3244349) (lf 1098976173398392882) (lf 1204363)) (node (lf 8412526037914533249156) (lf 9297969740255699828752) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 102816351084699) (lf 9371765740242601426990) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 7010528436916257636364) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 8633913990596238000266) (lf 1135002771930857500) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 105015911309471) (lf 9298077849736501100602) (lf 105015911309471) (lf 105015911309471)) (node (lf 7449927727) (lf 1099005861957632014) (lf 7449927727) (lf 7449927727))) (node (node (lf 26939175854089) (lf 116553870237724) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015105904807) (lf 7084360459103108497438) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344237589254090412032012) (lf 1098994318964588586) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 25233899636) (lf 9002803831672416895012) (lf 25233899636) (lf 25233899636))) (node (node (lf 1269787) (lf 1144019866924638272) (lf 1269787) (lf 1269787)) (node (lf 133603213598867) (lf 7822284270745919422504) (lf 133603213598867) (lf 133603213598867)) (node (lf 9002984002601856041108) (lf 765686707470549000) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3350935) (lf 1153019372550635562) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 114356457701436) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 9371810759746200797200) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 68723570860077) (lf 9371900848231422787630) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564517) (lf 882782497342455820) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835723) (lf 3408255) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538393350157) (lf 1144014369366392860) (lf 33538393350157) (lf 33538393350157)) (node (lf 4362575921) (lf 9371900858127027437632) (lf 4362575921) (lf 4362575921)) (node (lf 7449976913) (lf 8781415872393642328084) (lf 7449976913) (lf 7449976913))) (node (node (lf 114908697059465) (lf 1135014319085289502) (lf 114908697059465) (lf 114908697059465)) (node (lf 1450033) (lf 7600923336363444011038) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 14160855100) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114816747) (lf 1153025969217847332) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537050976269) (lf 810727101253779472) (lf 33537050976269) (lf 33537050976269)) (node (lf 64324987297813) (lf 7600842279266732589100) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023575) (lf 127552476119048) (lf 2023575) (lf 2023575)) (node (lf 3424537) (lf 1044949474168406058) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3490133) (lf 1099005865178857534) (lf 10134560903)) (node (lf 128104984289447) (lf 927828389891653660) (lf 128104984289447) (lf 128104984289447)) (node (lf 35738356244535) (lf 9298077846437966217268) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040911015) (lf 1071984264059142156) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789794823) (lf 837759150552727568) (lf 43432789794823) (lf 43432789794823)) (node (lf 96768634421388) (lf 954876376337989660) (lf 96768634421388) (lf 96768634421388)) (node (lf 97926681115943859833552900) (lf 950352989259120652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2007157) (lf 1098959680723976212) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 918841538044854318) (lf 12013723795) (lf 12013723795)) (node (lf 4362477609) (lf 7084324435803647606824) (lf 4362477609) (lf 4362477609)) (node (lf 5436465229) (lf 5239505895649074839560) (lf 5436465229) (lf 5436465229)) (node (lf 140754468946164) (lf 765703200144965670) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 532511) (lf 9297870661063897497616) (lf 532511) (lf 532511)) (node (lf 11437512780695877238806) (lf 9371765739143089799212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728667) (lf 140746616045576) (lf 1728667) (lf 1728667)) (node (lf 3162407) (lf 882802288551755824) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 90119) (lf 3227955) (lf 1071984266475061296) (lf 90119)) (node (lf 88255274414891845003001860) (lf 6715398548333900709904) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12886376616) (lf 9372080991117006307372) (lf 12886376616) (lf 12886376616)) (node (lf 843877) (lf 7010501415318493364236) (lf 843877) (lf 843877))) (node (node (lf 92368641532038) (lf 3375473) (lf 1099009166532313198) (lf 92368641532038)) (node (lf 90068884532266470469812234) (lf 918828887084204060) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 96114251527134608856825886) (lf 7822347328837284118582) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8389501035) (lf 1153018271159943182) (lf 8389501035) (lf 8389501035))) (node (node (lf 6420178585566483398790) (lf 102265520603164) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61027123585039) (lf 7084324430306089467934) (lf 61027123585039) (lf 61027123585039)) (node (lf 180325276221448) (lf 90166329311268) (lf 180325276221448) (lf 180325276221448)) (node (lf 974963) (lf 6567806592340562624548) (lf 974963) (lf 974963))) (node (node (lf 450583) (lf 1144016570873266234) (lf 450583) (lf 450583)) (node (lf 32439284441139) (lf 7527091329569755938856) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728659) (lf 7231862342004387381256) (lf 1728659) (lf 1728659)) (node (lf 1148555360443678910) (lf 6567833617236861780010) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597587) (lf 3162431) (lf 140753059070002) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 7822239221555506102288) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1126004372998078618) (lf 9297996778346138517550) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892515) (lf 765688909715030028) (lf 1892515) (lf 1892515))) (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538393350187) (lf 864790088797028380) (lf 33538393350187) (lf 33538393350187)) (node (lf 140200551866527) (lf 9371873833230728282170) (lf 140200551866527) (lf 140200551866527)) (node (lf 69826438094895) (lf 7010501419716539875348) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1140957193) (lf 139646432731164) (lf 1140957193) (lf 1140957193)) (node (lf 131404458746027) (lf 9297969747952281223198) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344827939109294114897932) (lf 127557510234160) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 3080308) (lf 7674647265562168016932) (lf 3080308) (lf 3080308))) (node (node (lf 10671579283) (lf 954875284275494988) (lf 10671579283) (lf 10671579283)) (node (lf 8929061900174174208146) (lf 7822338313941447966760) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974919) (lf 765686710691774472) (lf 974919) (lf 974919)) (node (lf 3195149) (lf 127554757820458) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3440973) (lf 130857453862972) (lf 13221568645)) (node (lf 22542605918217) (lf 9371873810140984098832) (lf 22542605918217) (lf 22542605918217)) (node (lf 68723839311925) (lf 9297978767246163886132) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241445) (lf 1071933684510588940) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835717) (lf 89619861569552) (lf 112711552835717) (lf 112711552835717)) (node (lf 59927477723173) (lf 954865381221548060) (lf 59927477723173) (lf 59927477723173)) (node (lf 141300197744817) (lf 9371873843126332932172) (lf 141300197744817) (lf 141300197744817)) (node (lf 202317522370640) (lf 1044931880505704468) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 114910844559501) (lf 878307491728326696) (lf 114910844559501) (lf 114910844559501)) (node (lf 3288719405) (lf 7600977379558972555294) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967755) (lf 1071961172301471806) (lf 131405666967755) (lf 131405666967755)) (node (lf 9372081034555501134010) (lf 1044949473765752868) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 86441664369572064459407374) (lf 918813493921284112) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16443154611) (lf 6862999537914772619308) (lf 16443154611) (lf 16443154611)) (node (lf 761939) (lf 1044939576281907208) (lf 761939) (lf 761939)) (node (lf 3440925) (lf 1099005863836680234) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 936856481880997956) (lf 11208351879)) (node (lf 11879653541) (lf 774711497837576220) (lf 11879653541) (lf 11879653541)) (node (lf 35738356211759) (lf 9371873829932193398836) (lf 35738356211759) (lf 35738356211759)) (node (lf 15638249700) (lf 1098955282677858316) (lf 15638249700) (lf 15638249700))) (node (node (lf 81605370723245044590043142) (lf 918841536031588368) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 26941189349391) (lf 1144030862041055260) (lf 26941189349391) (lf 26941189349391)) (node (lf 954875284410613892) (lf 116007872856076) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7852433461) (lf 1044942875622146068) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190509587) (lf 837768497676632116) (lf 46731190509587) (lf 46731190509587)) (node (lf 97318524526761) (lf 9297933724652820332584) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436465169) (lf 7231754255613330292744) (lf 5436465169) (lf 5436465169)) (node (lf 17181942004) (lf 1153018272770555942) (lf 17181942004) (lf 17181942004))) (node (node (lf 4362313745) (lf 6715371526736136437776) (lf 4362313745) (lf 4362313745)) (node (lf 12282388631) (lf 9297996777246626889772) (lf 12282388631) (lf 12282388631)) (node (lf 137453047988378) (lf 639588116927201292) (lf 137453047988378) (lf 137453047988378)) (node (lf 3309863) (lf 1071953475719888944) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 1098975073887158320) (lf 1138821)) (node (lf 125905692598437) (lf 9297942718657935556624) (lf 125905692598437) (lf 125905692598437)) (node (lf 33539064487979) (lf 7822230230848925761582) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 738667311950757900) (lf 942183) (lf 942183))) (node (node (lf 2885787659) (lf 3482023) (lf 140753863868524) (lf 2885787659)) (node (lf 129204361732267) (lf 1144008871808172060) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200686117051) (lf 9371900852629469298742) (lf 140200686117051) (lf 140200686117051)) (node (lf 8389500973) (lf 1071934784022216718) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600842271574581174406) (lf 105557613084700) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318524510351) (lf 9297933719155262193694) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772262603) (lf 950357389318963242) (lf 15772262603) (lf 15772262603)) (node (lf 7986896951) (lf 765702103854563364) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159251) (lf 927847087293972544) (lf 12282159251) (lf 12282159251)) (node (lf 92487031319406406334308386) (lf 7084387486198430908456) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12544200348022960848916) (lf 1153011673687425032) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17249050817) (lf 1044931881982099498) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 104460852903996) (lf 1409359877)) (node (lf 100617059377319) (lf 7600896307069098344464) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738222026805) (lf 9298023799943902789678) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990851) (lf 7231916387398939181068) (lf 1990851) (lf 1990851))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1135006070465789980) (lf 24741897609229) (lf 24741897609229)) (node (lf 140200551768223) (lf 7600977398250670227520) (lf 140200551768223) (lf 140200551768223)) (node (lf 140203773452463) (lf 9002749779680795328532) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957261) (lf 810737553727979550) (lf 5435957261) (lf 5435957261)) (node (lf 131403384938639) (lf 7822239229252087496734) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 127555294879794) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389615723) (lf 936838887815741476) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627467) (lf 1135020368882270286) (lf 12550627467) (lf 12550627467)) (node (lf 33538661834773) (lf 9298086847040151207976) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777875) (lf 1044931879700398088) (lf 1777875) (lf 1777875)) (node (lf 3211535) (lf 140748897353770) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074183301) (lf 3408207) (lf 134148204101692) (lf 11074183301)) (node (lf 1333091880732508168) (lf 756691601501437980) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 68723570810925) (lf 9297996781644673400884) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099005867796758692) (lf 855760902262603788) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 918828891648401546) (lf 878288798419763216) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390292621) (lf 927847081589604380) (lf 97318390292621) (lf 97318390292621)) (node (lf 581699) (lf 9298113889528636407886) (lf 581699) (lf 581699)) (node (lf 202317387923504) (lf 7010564470111323176980) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 936845489248256136) (lf 864785690951942188) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4362477615) (lf 7822347315643144585246) (lf 4362477615) (lf 4362477615)) (node (lf 131405532717199) (lf 15570985068) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792364093) (lf 1071984265669754916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 104464276209814) (lf 1143993478645252112) (lf 104464276209814) (lf 104464276209814)) (node (lf 12148056213) (lf 7822230229749414133804) (lf 12148056213) (lf 12148056213)) (node (lf 680011) (lf 936823496532164616) (lf 680011) (lf 680011)) (node (lf 3359007) (lf 140748897746986) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 1098986069003436100) (lf 7305658333200028598407)) (node (lf 15637749925) (lf 837761893560287260) (lf 15637749925) (lf 15637749925)) (node (lf 69823350956063) (lf 7084387493895012302902) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638249640) (lf 738668408241160206) (lf 15638249640) (lf 15638249640))) (node (node (lf 96216999387271) (lf 1143993478645571600) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026184060967) (lf 6641584558137745408030) (lf 61026184060967) (lf 61026184060967)) (node (lf 1630279) (lf 950357387842568212) (lf 1630279) (lf 1630279)) (node (lf 139104664576181) (lf 8781587009179482718228) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46732801187861) (lf 927848737702264884) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524493969) (lf 7084333443002902364200) (lf 97318524493969) (lf 97318524493969)) (node (lf 14027448525) (lf 1152998479547695112) (lf 14027448525) (lf 14027448525)) (node (lf 14093884496544365527102) (lf 1071947978161750054) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 352291) (lf 7822176171160722800656) (lf 352291) (lf 352291)) (node (lf 12282290327) (lf 7822284272944942678060) (lf 12282290327) (lf 12282290327)) (node (lf 8389369933) (lf 6051198665889813790732) (lf 8389369933) (lf 8389369933)) (node (lf 3195179) (lf 855780693471903792) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 855781789896507442) (lf 1138823)) (node (lf 125906229502117) (lf 7084360451406527102992) (lf 125906229502117) (lf 125906229502117)) (node (lf 94905178115550791936065562) (lf 7527091332868290822190) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892581) (lf 1044926382410612748) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3309941) (lf 11476770955) (lf 11476770955)) (node (lf 129205167055019) (lf 864786790262095900) (lf 129205167055019) (lf 129205167055019)) (node (lf 106115691307167) (lf 7822284280641524072506) (lf 106115691307167) (lf 106115691307167)) (node (lf 1957999) (lf 936826795067047950) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 113260637044764) (lf 1140973581) (lf 1140973581)) (node (lf 131403519221927) (lf 7822203200455068467230) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 127554758008874) (lf 1679437) (lf 1679437)) (node (lf 17114783975) (lf 7231916400593078714404) (lf 17114783975) (lf 17114783975))) (node (node (lf 819742003734659206) (lf 1135012670153392192) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102816485367955) (lf 9297996775047603634216) (lf 102816485367955) (lf 102816485367955)) (node (lf 134704470204565) (lf 7010510420318724866056) (lf 134704470204565) (lf 134704470204565)) (node (lf 3227907) (lf 1153018273038991402) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 936856480001851452) (lf 2483134469)) (node (lf 100617059360903) (lf 7527136352371890192400) (lf 100617059360903) (lf 100617059360903)) (node (lf 33539064504365) (lf 7822347324439237607470) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852630117) (lf 1153018271025725452) (lf 7852630117) (lf 7852630117))) (node (node (lf 81000834017453136196747268) (lf 3506557) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926403964941) (lf 918834384642424860) (lf 59926403964941) (lf 59926403964941)) (node (lf 1581121) (lf 7822347334334842257472) (lf 1581121) (lf 1581121)) (node (lf 1144045712696983726) (lf 1153012774004375572) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 79724190736521) (lf 918841536971112478) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781442908838841073806) (lf 7527109338470707314718) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 112713499443340) (lf 116011227922492) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980599027) (lf 1098968476816998436) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946329101) (lf 711647907975233552) (lf 1946329101) (lf 1946329101)) (node (lf 64324987412501) (lf 9372080988917983051816) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728711) (lf 1044932979212042248) (lf 1728711) (lf 1728711)) (node (lf 3178773) (lf 1153025969620500522) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 1044942878440718398) (lf 1006706695)) (node (lf 92919941079177) (lf 819741997224149020) (lf 92919941079177) (lf 92919941079177)) (node (lf 95509714830349899919687724) (lf 7822284277342989189172) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16577798375) (lf 882782500026875916) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603766799) (lf 810737552788455440) (lf 25840603766799) (lf 25840603766799)) (node (lf 96768634470564) (lf 927853678659469340) (lf 96768634470564) (lf 96768634470564)) (node (lf 1613893) (lf 950352988990685192) (lf 1613893) (lf 1613893)) (node (lf 16846332147) (lf 936830091722719252) (lf 16846332147) (lf 16846332147))) (node (node (lf 82814444134824463330082835) (lf 837765199141748782) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703017) (lf 9372080983420424912926) (lf 3288703017) (lf 3288703017)) (node (lf 1071971074416656526) (lf 17181769939) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 14020088513050138345532) (lf 1098968476817391652) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 253981) (lf 6715326490739862650896) (lf 253981) (lf 253981)) (node (lf 1098977826827436180) (lf 7084369473998944649260) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007643) (lf 127552476512264) (lf 1007643) (lf 1007643)) (node (lf 3227941) (lf 1044932981896396848) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2751602697) (lf 3162467) (lf 1071984268622544976) (lf 2751602697)) (node (lf 128104984289417) (lf 954855485616750620) (lf 128104984289417) (lf 128104984289417)) (node (lf 34638576082975) (lf 7527136373262611120182) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315742763) (lf 747675607495917582) (lf 7315742763) (lf 7315742763))) (node (node (lf 113811198713999) (lf 92369915805724) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637770743847) (lf 7600815249972386922526) (lf 34637770743847) (lf 34637770743847)) (node (lf 15503777927) (lf 1098994317488193556) (lf 15503777927) (lf 15503777927)) (node (lf 134705544077493) (lf 1071938082557493268) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 98966046916740) (lf 1144021519816441908) (lf 98966046916740) (lf 98966046916740)) (node (lf 106114751766673) (lf 9371729708147047514152) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912791199888) (lf 1044913188002447368) (lf 114912791199888) (lf 114912791199888)) (node (lf 141304358985919) (lf 1153025969352065062) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1400995) (lf 6641602564839673528336) (lf 1400995) (lf 1400995)) (node (lf 12953510069) (lf 7822338316140471222316) (lf 12953510069) (lf 12953510069)) (node (lf 1040479) (lf 666609714691473420) (lf 1040479) (lf 1040479)) (node (lf 3326251) (lf 882802291236175920) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90117) (lf 3326257) (lf 9002947953457562779696) (lf 90117)) (node (lf 88253503491431971867082756) (lf 9297933711458680799248) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12886393012) (lf 9371873825534146887724) (lf 12886393012) (lf 12886393012)) (node (lf 2097368) (lf 6493992581253686394892) (lf 2097368) (lf 2097368))) (node (node (lf 79174032212100) (lf 3244397) (lf 130857453863020) (lf 79174032212100)) (node (lf 90067113590792198824411146) (lf 819749693805658140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 69823216672799) (lf 7822338321638029361206) (lf 69823216672799) (lf 69823216672799)) (node (lf 16846250155) (lf 792711603769704462) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955783) (lf 98966985670684) (lf 113810124955783) (lf 113810124955783)) (node (lf 61026049810447) (lf 6641602572536254922782) (lf 61026049810447) (lf 61026049810447)) (node (lf 180325276237892) (lf 950357388916310052) (lf 180325276237892) (lf 180325276237892)) (node (lf 9298262528114529304756) (lf 1044926384021225508) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 116560313360516) (lf 878307492936286266) (lf 116560313360516) (lf 116560313360516)) (node (lf 864788446912512144) (lf 9371756729744811786280) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1745107) (lf 6272631650169745866760) (lf 1745107) (lf 1745107)) (node (lf 1153061709118619838) (lf 140753058971686) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1335435) (lf 3277117) (lf 855781792983531570) (lf 1335435)) (node (lf 8412526040113556504708) (lf 9371756716550672252944) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 138001260109995) (lf 7084387489496965791790) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 7231889365801174908940) (lf 1925351) (lf 1925351))) (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 1144009971319816220) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 140200551866551) (lf 9371864826031473524794) (lf 140200551866551) (lf 140200551866551)) (node (lf 8523735119) (lf 140747018698766) (lf 8523735119) (lf 8523735119))) (node (node (lf 44531361898505) (lf 116561319460892) (lf 44531361898505) (lf 44531361898505)) (node (lf 96218744414351) (lf 7527082316872943042590) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 140751649718314) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 25233899636) (lf 1153018272636338212) (lf 25233899636) (lf 25233899636))) (node (node (lf 1946378259) (lf 1144021520621748288) (lf 1946378259) (lf 1946378259)) (node (lf 6863008549520194945170) (lf 9298023796645367906344) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098995421161226388) (lf 7010528434717234380808) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3482023) (lf 855777391849996330) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3490121) (lf 1071971067906097212) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 9298077826646756917264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 68723570860061) (lf 9372080992216517935150) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 936825693676208140) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (node (lf 59927477755949) (lf 864793387331960860) (lf 59927477755949) (lf 59927477755949)) (node (lf 1441187619047702576) (lf 9372081002112122585152) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449976881) (lf 1153014973027663892) (lf 7449976881) (lf 7449976881))) (node (node (lf 114910844559503) (lf 1144021518340046878) (lf 114910844559503) (lf 114910844559503)) (node (lf 26941189365801) (lf 7822284265248361283614) (lf 26941189365801) (lf 26941189365801)) (node (lf 100948774286038799349235726) (lf 134154579509308) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114816699) (lf 7674728330355460833316) (lf 17114816699) (lf 17114816699))) (node (node (lf 85837127663780156267462668) (lf 819734300642738192) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11363716799950764785684) (lf 7822203208151649861676) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1108004269683425430) (lf 74774038937608) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3473689) (lf 936842188229836842) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 140750239924286) (lf 11208302727)) (node (lf 11342766217) (lf 954849988058529820) (lf 11342766217) (lf 11342766217)) (node (lf 35738356244527) (lf 9371864822732938641460) (lf 35738356244527) (lf 35738356244527)) (node (lf 16577781927) (lf 1099005861823414284) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863667727) (lf 864780748316999696) (lf 43433863667727) (lf 43433863667727)) (node (lf 1433647) (lf 1135020364117164060) (lf 1433647) (lf 1433647)) (node (lf 125908377247941) (lf 950356287794053132) (lf 125908377247941) (lf 125908377247941)) (node (lf 8389566579) (lf 140747420958740) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013756563) (lf 954870335063883822) (lf 12013756563) (lf 12013756563)) (node (lf 3288670225) (lf 7527046293573482151976) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 6051162634893771505672) (lf 5436465229) (lf 5436465229)) (node (lf 140754468946164) (lf 792724797909237798) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 4362330129) (lf 9371657637358869921808) (lf 4362330129) (lf 4362330129)) (node (lf 11437512784544503480342) (lf 7084387488397454164012) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056395) (lf 1153055654153191432) (lf 2056395) (lf 2056395)) (node (lf 3211559) (lf 936845484885508144) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155655) (lf 3277107) (lf 1099005864239333424) (lf 155655)) (node (lf 88255274414894044026257412) (lf 6862972500923845558288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1531963) (lf 6862999539014284247086) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 7231862344203410636812) (lf 876645) (lf 876645))) (node (node (lf 92368641532036) (lf 3408241) (lf 140753462165614) (lf 92368641532036)) (node (lf 90068884532267569981440010) (lf 927836086473162780) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 106115691405495) (lf 9298086854736732602422) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389501029) (lf 936826793187835918) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600770206283894702214) (lf 107214866432028) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91277957943850287122169870) (lf 7527046288075924013086) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 116009483468836) (lf 1663051) (lf 1663051)) (node (lf 1040503) (lf 765702100633337892) (lf 1040503) (lf 1040503))) (node (node (lf 3691175955) (lf 1144021520219095098) (lf 3691175955) (lf 3691175955)) (node (lf 63225610018867) (lf 7600878305864728363048) (lf 63225610018867) (lf 63225610018867)) (node (lf 1744981) (lf 7674584199774221926408) (lf 1744981) (lf 1744981)) (node (lf 17249067261) (lf 792726996932493354) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 1098976173398786098) (lf 7158066364012550996100)) (node (lf 88859811120685952419553314) (lf 9297978747454954586128) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1126004372998013082) (lf 7527136368864564609070) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990891) (lf 9002776796880513089548) (lf 1990891) (lf 1990891))) (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131661) (lf 918833285130780700) (lf 26941055131661) (lf 26941055131661)) (node (lf 105015642808479) (lf 9298113878533520130106) (lf 105015642808479) (lf 105015642808479)) (node (lf 140203773485263) (lf 7674584206371291693076) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175837705) (lf 139648916504604) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403384971407) (lf 9371756724247253647390) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 116010288775216) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056315) (lf 9002812838871671652388) (lf 2056315) (lf 2056315))) (node (node (lf 10671579275) (lf 1135019269370642508) (lf 10671579275) (lf 10671579275)) (node (lf 8929061901273685835922) (lf 9298077839840896450600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 581655) (lf 792708305234821128) (lf 581655) (lf 581655)) (node (lf 3244301) (lf 93465736609834) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 134155988795452) (lf 10000375941)) (node (lf 26940786663433) (lf 9298113855443775946768) (lf 26940786663433) (lf 26940786663433)) (node (lf 68723839311917) (lf 9371765743541136310324) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443547845) (lf 1098955282677465100) (lf 16443547845) (lf 16443547845))) (node (node (lf 774698310208405636) (lf 79169333723152) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403915789) (lf 1135009369000722460) (lf 59926403915789) (lf 59926403915789)) (node (lf 17248559281) (lf 9298113888429124780108) (lf 17248559281) (lf 17248559281)) (node (lf 202317522370608) (lf 792714905525813268) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 114910844559497) (lf 927848736896958504) (lf 114910844559497) (lf 114910844559497)) (node (lf 26941189333009) (lf 7822338308443889827870) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912858300559) (lf 116011630952516) (lf 114912858300559) (lf 114912858300559)) (node (lf 2072701) (lf 936838889694953508) (lf 2072701) (lf 2072701))) (node (node (lf 87421577519247) (lf 927820693310242832) (lf 87421577519247) (lf 87421577519247)) (node (lf 99517816152213) (lf 7084360466799689891884) (lf 99517816152213) (lf 99517816152213)) (node (lf 761931) (lf 7674728314962298044424) (lf 761931) (lf 761931)) (node (lf 3473693) (lf 140753059004458) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 127556503044164) (lf 13355835527)) (node (lf 97318121808009) (lf 783718697226534940) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823350956087) (lf 9298113875234985246772) (lf 69823350956087) (lf 69823350956087)) (node (lf 128108541542568) (lf 140746884481036) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 87420906365067) (lf 1134986279256612880) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060971) (lf 1144052852273938460) (lf 61026184060971) (lf 61026184060971)) (node (lf 1026932878448541828) (lf 1098994316951322636) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68727329169461) (lf 8781532965983954173972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3557007381) (lf 864790095440904244) (lf 3557007381) (lf 3557007381)) (node (lf 106114751783085) (lf 9371720700947792756776) (lf 106114751783085) (lf 106114751783085)) (node (lf 663629) (lf 7674476113383164837896) (lf 663629) (lf 663629)) (node (lf 2089087) (lf 855775192826740774) (lf 2089087) (lf 2089087))) (node (node (lf 532497) (lf 6862945479326081286160) (lf 532497) (lf 532497)) (node (lf 16577388723) (lf 9371783753541599313964) (lf 16577388723) (lf 16577388723)) (node (lf 6241820749) (lf 1044913188270882828) (lf 6241820749) (lf 6241820749)) (node (lf 3326247) (lf 1098975073886765104) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 140749300400176) (lf 1204357)) (node (lf 99517145063557) (lf 9371729694952907980816) (lf 99517145063557) (lf 99517145063557)) (node (lf 34638576115755) (lf 9297969756748374245422) (lf 34638576115755) (lf 34638576115755)) (node (lf 942187) (lf 8781388846397831544844) (lf 942187) (lf 942187))) (node (node (lf 2885804043) (lf 3506545) (lf 1153055660998295662) (lf 2885804043)) (node (lf 102815948431499) (lf 810743593928343580) (lf 102815948431499) (lf 102815948431499)) (node (lf 106115691372719) (lf 9372080996614564446262) (lf 106115691372719) (lf 106115691372719)) (node (lf 7315497005) (lf 140747018305550) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842271574514024582) (lf 107215269134364) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403519221931) (lf 9371720695450234617886) (lf 131403519221931) (lf 131403519221931)) (node (lf 13758980235) (lf 116009885728810) (lf 13758980235) (lf 13758980235)) (node (lf 8523800631) (lf 1153014974101405732) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546503) (lf 927848738507571264) (lf 10671546503) (lf 10671546503)) (node (lf 92487031319405306755432466) (lf 7527109343968265453608) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12544308438262509879316) (lf 6272640657369000624136) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141304291885248) (lf 792727000153718826) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 1071961172301299772) (lf 2483101701)) (node (lf 96218610196615) (lf 7822257235954015617040) (lf 96218610196615) (lf 96218610196615)) (node (lf 35738222026797) (lf 9371810776238875213870) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990819) (lf 1044931879968833548) (lf 1990819) (lf 1990819))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403964965) (lf 1144013269854748700) (lf 59926403964965) (lf 59926403964965)) (node (lf 9371810785588751548590) (lf 7822338327135587500096) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 131407143362735) (lf 747678906030800916) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 3288473609) (lf 878304192522305566) (lf 3288473609) (lf 3288473609)) (node (lf 131404458745999) (lf 9297978755151535980574) (lf 131404458745999) (lf 131404458745999)) (node (lf 114362968260804) (lf 127557510250546) (lf 114362968260804) (lf 114362968260804)) (node (lf 8389615675) (lf 127554355167268) (lf 8389615675) (lf 8389615675))) (node (node (lf 837756402512576650) (lf 1135023667417153620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 64325524299827) (lf 9371873823335123632168) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777863) (lf 792708308456046600) (lf 1777863) (lf 1777863)) (node (lf 3244303) (lf 1044939578563608618) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221666949) (lf 3440975) (lf 17180753980) (lf 13221666949)) (node (lf 1333091880732491784) (lf 774706000279355420) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 68723570810909) (lf 9371783757939645825076) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 8781505939988143390732) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 756694357259911184) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 95119232770189) (lf 954868679756480540) (lf 95119232770189) (lf 95119232770189)) (node (lf 1614019) (lf 9371900865823608832078) (lf 1614019) (lf 1614019)) (node (lf 1990771) (lf 7674647256766074994708) (lf 1990771) (lf 1990771))) (node (node (lf 936845489248239752) (lf 918841537910636588) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3288719377) (lf 9298086841542593069086) (lf 3288719377) (lf 3288719377)) (node (lf 131405532684431) (lf 130857453862995) (lf 131405532684431) (lf 131405532684431)) (node (lf 14020088513050675347548) (lf 1099005863434027044) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 104464276209806) (lf 6198817656675055681552) (lf 104464276209806) (lf 104464276209806)) (node (lf 16443154597) (lf 9297969755648862617644) (lf 16443154597) (lf 16443154597)) (node (lf 1007699) (lf 8781587002582412951560) (lf 1007699) (lf 1007699)) (node (lf 3473695) (lf 1153052357899960362) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3490139) (lf 140750642577476) (lf 1122313)) (node (lf 128104447385737) (lf 864783491727163420) (lf 128104447385737) (lf 128104447385737)) (node (lf 34638576148527) (lf 7822257256844736544822) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638233256) (lf 1044925283033186318) (lf 15638233256) (lf 15638233256))) (node (node (lf 113809185431687) (lf 1144021517400522768) (lf 113809185431687) (lf 113809185431687)) (node (lf 34637904994319) (lf 6862945487022662680606) (lf 34637904994319) (lf 34637904994319)) (node (lf 647239) (lf 81369430982676) (lf 647239) (lf 647239)) (node (lf 139104664461525) (lf 1071984264596013076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 83418980840616371454885892) (lf 1135006073083625524) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751783057) (lf 7600842277067709333544) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912858316945) (lf 6493893499862860808200) (lf 114912858316945) (lf 114912858316945)) (node (lf 14093884494345342271550) (lf 140748628918310) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 417827) (lf 9297915697060171284496) (lf 417827) (lf 417827)) (node (lf 16577388711) (lf 9298023798844391161900) (lf 16577388711) (lf 16577388711)) (node (lf 6241755165) (lf 6124985642184786214924) (lf 6241755165) (lf 6241755165)) (node (lf 3244331) (lf 8781505959779352690736) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 936846584397135922) (lf 1204359)) (node (lf 6641602578041397330052) (lf 7527082309176361648144) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105015911276715) (lf 7600878309163263246382) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925349) (lf 6494019602851450667020) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 918829986595848220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 140200686117039) (lf 9298023806540972556346) (lf 140200686117039) (lf 140200686117039)) (node (lf 7449960527) (lf 8781587005880947834894) (lf 7449960527) (lf 7449960527))) (node (node (lf 26939175854093) (lf 113262784528412) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015240155279) (lf 9297942726354516951070) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928820162629) (lf 127557510185002) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114783927) (lf 7674638258362913259556) (lf 17114783927) (lf 17114783927))) (node (node (lf 188425) (lf 1135014321366990912) (lf 188425) (lf 188425)) (node (lf 133603213615283) (lf 9371783751342576058408) (lf 133603213615283) (lf 133603213615283)) (node (lf 1098997070630109380) (lf 7674593206973476683784) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3252619) (lf 801734196187250730) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3375433) (lf 127556502716476) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 7600923328666862616592) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 33539064504349) (lf 9298086850338686091310) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693637) (lf 801717703512834060) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017453136398098436) (lf 3539325) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33538393350181) (lf 927841584031383580) (lf 33538393350181) (lf 33538393350181)) (node (lf 35738356260913) (lf 9298086860234290741312) (lf 35738356260913) (lf 35738356260913)) (node (lf 1076488969238724782) (lf 6494019607249497178132) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 97316511015053) (lf 927848736225869854) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715651726) (lf 7822257243650597011486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114362968211596) (lf 116011630624828) (lf 114362968211596) (lf 114362968211596)) (node (lf 16980599019) (lf 140748494700580) (lf 16980599019) (lf 16980599019))) (node (node (lf 4093878293) (lf 756683904920027152) (lf 4093878293) (lf 4093878293)) (node (lf 33538661720085) (lf 6862972516317008347180) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728663) (lf 855758700152324104) (lf 1728663) (lf 1728663)) (node (lf 3277077) (lf 1044942877098541098) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 1044949475510583358) (lf 2617319431)) (node (lf 128104447402149) (lf 837756396002066460) (lf 128104447402149) (lf 128104447402149)) (node (lf 95509714816837451367415836) (lf 9298023803242437673012) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15638257863) (lf 1044949472155140108) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789811215) (lf 810727102260609040) (lf 43432789811215) (lf 43432789811215)) (node (lf 792728653582860428) (lf 954875276826345500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704884293) (lf 127552476307464) (lf 5704884293) (lf 5704884293)) (node (lf 16443662515) (lf 127553281425428) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 837765192699297838) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 6420241649148895789096) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071971074416623758) (lf 17181769823) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 114852565098911132447113276) (lf 140748495093796) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2080612369) (lf 6862900443329807499280) (lf 2080612369) (lf 2080612369)) (node (lf 1499191) (lf 7527091331768779194412) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 1071984263790706696) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3260709) (lf 801737497943359536) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335881) (lf 3228003) (lf 1099005866386817104) (lf 335881)) (node (lf 15637749897) (lf 1134999473395925020) (lf 15637749897) (lf 15637749897)) (node (lf 69823216705583) (lf 7600923349557583544374) (lf 69823216705583) (lf 69823216705583)) (node (lf 7449960491) (lf 6494019603950962294798) (lf 7449960491) (lf 7449960491))) (node (node (lf 96217938911371) (lf 107213658325020) (lf 96217938911371) (lf 96217938911371)) (node (lf 25841409253391) (lf 7822176178857304195102) (lf 25841409253391) (lf 25841409253391)) (node (lf 1035941177349128326) (lf 140747421147156) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1135041812513980628) (lf 140747421351956) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116558232961156) (lf 878307492667850806) (lf 116558232961156) (lf 116558232961156)) (node (lf 106114751733905) (lf 6862999535715749363752) (lf 106114751733905) (lf 106114751733905)) (node (lf 696403) (lf 666607515668217864) (lf 696403) (lf 696403)) (node (lf 141304358953199) (lf 1044949473899970598) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1466531) (lf 6715389541134645952528) (lf 1466531) (lf 1466531)) (node (lf 12282405033) (lf 9298077842039919706156) (lf 12282405033) (lf 12282405033)) (node (lf 778271) (lf 1044916486805815308) (lf 778271) (lf 778271)) (node (lf 3457327) (lf 8781532981377116962864) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 1153035865627951152) (lf 155653)) (node (lf 88255274414894044227608610) (lf 9371720687753653223440) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12215287976) (lf 9298113870836938735660) (lf 12215287976) (lf 12215287976)) (node (lf 2097360) (lf 6567779557548658819084) (lf 2097360) (lf 2097360))) (node (node (lf 756683911430455428) (lf 3342701) (lf 134155988795500) (lf 756683911430455428)) (node (lf 90068884532267570048622626) (lf 837764092583575580) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 69823216607263) (lf 9298077847537477845046) (lf 69823216607263) (lf 69823216607263)) (node (lf 15772246187) (lf 7010555459613533536270) (lf 15772246187) (lf 15772246187))) (node (node (lf 113811198697607) (lf 100066497314844) (lf 113811198697607) (lf 113811198697607)) (node (lf 34637770711055) (lf 6715389548831227346974) (lf 34637770711055) (lf 34637770711055)) (node (lf 1477224662940811272) (lf 90165524004900) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 1135041811574325428) (lf 1153012775078117412) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1237015) (lf 954870335869190202) (lf 1237015) (lf 1237015)) (node (lf 864788446778294416) (lf 6863008542915004121128) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1728707) (lf 6493992579054663139336) (lf 1728707) (lf 1728707)) (node (lf 1153061709118554302) (lf 140748629311526) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1597579) (lf 3309885) (lf 1153025970157371442) (lf 1597579)) (node (lf 1368103) (lf 6863008529720864587792) (lf 1368103) (lf 1368103)) (node (lf 855786745484361882) (lf 7527109347266800336942) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990887) (lf 7674611223571009454092) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3473785) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 819754091852234780) (lf 1417261) (lf 1417261)) (node (lf 105015911243935) (lf 7822347331036307374138) (lf 105015911243935) (lf 105015911243935)) (node (lf 8523735087) (lf 6567779561946705330196) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473615) (lf 138549404860444) (lf 3288473615) (lf 3288473615)) (node (lf 131403384971431) (lf 7600869293167915466782) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 116010288382000) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 25233899636) (lf 801730897652367396) (lf 25233899636) (lf 25233899636))) (node (node (lf 3959660571) (lf 927853686511222860) (lf 3959660571) (lf 3959660571)) (node (lf 8929061901273753084066) (lf 9371810772940340330536) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 680007) (lf 7674611221371986198536) (lf 680007) (lf 680007)) (node (lf 3514795) (lf 882798990016872490) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 140751447654460) (lf 10000343173)) (node (lf 1384489) (lf 9371864802941729341456) (lf 1384489) (lf 1384489)) (node (lf 35738221977645) (lf 7600878312461798129716) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443580645) (lf 127552744554508) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787525) (lf 3473791) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416781) (lf 918836583665713180) (lf 59926672416781) (lf 59926672416781)) (node (lf 12953575601) (lf 7822347340931912024140) (lf 12953575601) (lf 12953575601)) (node (lf 7449747505) (lf 792714902304587796) (lf 7449747505) (lf 7449747505))) (node (node (lf 97316510998665) (lf 837761900606865448) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416622125) (lf 9298023791147809767454) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465358) (lf 127556100186174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315707) (lf 882795694166409252) (lf 16846315707) (lf 16846315707))) (node (node (lf 1302559) (lf 837748699420655632) (lf 1302559) (lf 1302559)) (node (lf 12148170917) (lf 9297942734051098345516) (lf 12148170917) (lf 12148170917)) (node (lf 1777877) (lf 140746615652360) (lf 1777877) (lf 1777877)) (node (lf 3490073) (lf 127554758213674) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 1153052359242137662) (lf 13355786375)) (node (lf 15637749927) (lf 1134993975837704220) (lf 15637749927) (lf 15637749927)) (node (lf 35738356244511) (lf 7822347327737772490804) (lf 35738356244511) (lf 35738356244511)) (node (lf 15503777959) (lf 140753058758668) (lf 15503777959) (lf 15503777959))) (node (node (lf 81604190059559036492267526) (lf 864770297789153296) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189349415) (lf 1144027563506122780) (lf 26941189349415) (lf 26941189349415)) (node (lf 117111747289221) (lf 116007872462860) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389566549) (lf 8781505944386189901844) (lf 8389566549) (lf 8389566549))) (node (node (lf 7748434236364146507923) (lf 1135014320159031342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477585) (lf 7600833269868454576168) (lf 4362477585) (lf 4362477585)) (node (lf 663631) (lf 6493884492663606050824) (lf 663631) (lf 663631)) (node (lf 17181942010) (lf 7010555472807673069606) (lf 17181942010) (lf 17181942010))) (node (node (lf 237585) (lf 6346436645261274316816) (lf 237585) (lf 237585)) (node (lf 12819292339) (lf 7527109346167288709164) (lf 12819292339) (lf 12819292339)) (node (lf 1663131) (lf 6051171644292049518604) (lf 1663131) (lf 1663131)) (node (lf 3227943) (lf 127555160473648) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 140753059053616) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 7084333429808762830864) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638710399027) (lf 7084360467899201519662) (lf 34638710399027) (lf 34638710399027)) (node (lf 942181) (lf 7674584201973245181964) (lf 942181) (lf 942181))) (node (node (lf 1138699) (lf 3441009) (lf 140753864818804) (lf 1138699)) (node (lf 102816082665643) (lf 954857684640038940) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115691405487) (lf 9371873831031705026614) (lf 106115691405487) (lf 106115691405487)) (node (lf 7315693645) (lf 127552878772238) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842263877932630150) (lf 105557411520540) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524510375) (lf 7600833264370896437278) (lf 97318524510375) (lf 97318524510375)) (node (lf 5302231115) (lf 950352991003951142) (lf 5302231115) (lf 5302231115)) (node (lf 974951) (lf 7674611236765148987428) (lf 974951) (lf 974951))) (node (node (lf 3691241495) (lf 918839888039215168) (lf 3691241495) (lf 3691241495)) (node (lf 63225610002451) (lf 9297978760649094119464) (lf 63225610002451) (lf 63225610002451)) (node (lf 64327135043605) (lf 1044925282630533128) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304359002305) (lf 7010555475006696325162) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1089541) (lf 3440961) (lf 936853181466918972) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 9371765723749927010320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1126002723126591642) (lf 7600923345159537033262) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925315) (lf 1153014972490792972) (lf 1925315) (lf 1925315))) (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416811) (lf 927840484519739420) (lf 59926672416811) (lf 59926672416811)) (node (lf 140200551833775) (lf 9371900854828492554298) (lf 140200551833775) (lf 140200551833775)) (node (lf 140203773485231) (lf 1044925283435839508) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361882121) (lf 139646432993308) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015105872015) (lf 6863008537417445982238) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082829) (lf 116010422599730) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523849851) (lf 855774093315112996) (lf 8523849851) (lf 8523849851))) (node (node (lf 12550660251) (lf 1144026468625399884) (lf 12550660251) (lf 12550660251)) (node (lf 1482805) (lf 9371864816135868874792) (lf 1482805) (lf 1482805)) (node (lf 974871) (lf 7010555456314998652936) (lf 974871) (lf 974871)) (node (lf 3293453) (lf 1071950177185005610) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 17181769788) (lf 11074117765)) (node (lf 26940786647049) (lf 9371900831738748370960) (lf 26940786647049) (lf 26940786647049)) (node (lf 68723839311901) (lf 7084387492795500675124) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547813) (lf 140746884087820) (lf 16443547813) (lf 16443547813))) (node (node (lf 918813498284261508) (lf 107212047613968) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59927477723149) (lf 1144016568389681180) (lf 59927477723149) (lf 59927477723149)) (node (lf 140750441922736) (lf 9371900864724097204300) (lf 140750441922736) (lf 140750441922736)) (node (lf 1657385143260282928) (lf 9002803822876323872788) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 792713258540826760) (lf 864785690750451747) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288719401) (lf 9298077834343338311710) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967695) (lf 1098994320709419076) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727732019261) (lf 8781587017975575740452) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 105014032031887) (lf 954842291477118992) (lf 105014032031887) (lf 105014032031887)) (node (lf 134702322573477) (lf 7527082324569524437036) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007709) (lf 1044942874816839688) (lf 1007709) (lf 1007709)) (node (lf 3490077) (lf 1071950177185398826) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 1071984267817238596) (lf 11208417415)) (node (lf 128104984289445) (lf 810740295393411100) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738356146207) (lf 9371900851529957670964) (lf 35738356146207) (lf 35738356146207)) (node (lf 128108541542568) (lf 8781316789903305113614) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 113809185431691) (lf 1135014318145765392) (lf 113809185431691) (lf 113809185431691)) (node (lf 34637904994343) (lf 6346436652957855711262) (lf 34637904994343) (lf 34637904994343)) (node (lf 1026937276495052932) (lf 950349691261059092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 112434676543674628493180980) (lf 1153029266679037972) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5704491029) (lf 878307492533633076) (lf 5704491029) (lf 5704491029)) (node (lf 97318524526737) (lf 6641611585233067819048) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436448785) (lf 1044912088490803208) (lf 5436448785) (lf 5436448785)) (node (lf 14093884496544902529118) (lf 127554489384998) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 303139) (lf 7084306408210998558736) (lf 303139) (lf 303139)) (node (lf 12819292327) (lf 7527136367765052981292) (lf 12819292327) (lf 12819292327)) (node (lf 8389369941) (lf 639588120148426764) (lf 8389369941) (lf 8389369941)) (node (lf 3457321) (lf 140749300006960) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 1153052358302613552) (lf 1335429)) (node (lf 125906229469349) (lf 6715425569931664982032) (lf 125906229469349) (lf 125906229469349)) (node (lf 94905178124558541550665754) (lf 9371756733043346669614) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942147) (lf 1153011673955860492) (lf 942147) (lf 942147))) (node (node (lf 9597722763) (lf 3178869) (lf 9597722763) (lf 9597722763)) (node (lf 129205167038635) (lf 819750793317302300) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115691372703) (lf 7527136375461634375738) (lf 106115691372703) (lf 106115691372703)) (node (lf 68726792233005) (lf 8781505941087655018510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187857) (lf 112161125400604) (lf 1187857) (lf 1187857)) (node (lf 105015240155303) (lf 6641611579735509680158) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893197963) (lf 950363986388828202) (lf 13893197963) (lf 13893197963)) (node (lf 17114783987) (lf 792723698397610020) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282224791) (lf 954868685058244672) (lf 12282224791) (lf 12282224791)) (node (lf 102816619602099) (lf 7600896320263237877800) (lf 102816619602099) (lf 102816619602099)) (node (lf 12544308434414017740820) (lf 6494001586253917896712) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3187075) (lf 8781442906086034505770) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 1098982770468175932) (lf 4630585349)) (node (lf 100616656707719) (lf 9297996761853464100880) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738222026781) (lf 7822338317239982850094) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 792710507479302156) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538124898317) (lf 837769590141796380) (lf 33538124898317) (lf 33538124898317)) (node (lf 9371810785588751483038) (lf 9298077853035035983936) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140203773255855) (lf 1044926382947483668) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5435957257) (lf 864780749256523806) (lf 5435957257) (lf 5435957257)) (node (lf 7010555477762724118670) (lf 9371765731446508404766) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 936861435992506508) (lf 116010422992946) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523833403) (lf 90167201726500) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946378253) (lf 1144030866671910996) (lf 1946378253) (lf 1946378253)) (node (lf 29140480991253) (lf 9298113868637915480104) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023641) (lf 801715504489578504) (lf 2023641) (lf 2023641)) (node (lf 3293455) (lf 855777394937020458) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 140753461166140) (lf 13221798021)) (node (lf 97318121824421) (lf 783713199668314140) (lf 97318121824421) (lf 97318121824421)) (node (lf 68723570745373) (lf 7527136372163099492404) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449927719) (lf 1153025967607234572) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891648401540) (lf 878294295977984016) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 1135012667535654940) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630403) (lf 9372081009808703979598) (lf 1630403) (lf 1630403)) (node (lf 7852679219) (lf 9002812830075578630164) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 1135014320024813612) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 9298113863140357341214) (lf 35737416605737) (lf 35737416605737)) (node (lf 1071971074416656582) (lf 130857454690414) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 14020088513050675347516) (lf 140753058955300) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 104464276177038) (lf 6346391609265000529936) (lf 104464276177038) (lf 104464276177038)) (node (lf 16443154581) (lf 9371756731943835041836) (lf 16443154581) (lf 16443154581)) (node (lf 1007691) (lf 9002947931467330224136) (lf 1007691) (lf 1007691)) (node (lf 3178789) (lf 801737494722134064) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2751602697) (lf 3318163) (lf 1153052359644790852) (lf 2751602697)) (node (lf 11879653513) (lf 918826688060915740) (lf 11879653513) (lf 11879653513)) (node (lf 34638576148511) (lf 9297996782744185028662) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925227) (lf 738668411462385678) (lf 1925227) (lf 1925227))) (node (node (lf 96217938927759) (lf 89620801110044) (lf 96217938927759) (lf 96217938927759)) (node (lf 61027123601455) (lf 7084306415907579953182) (lf 61027123601455) (lf 61027123601455)) (node (lf 15503843527) (lf 116008409333780) (lf 15503843527) (lf 15503843527)) (node (lf 139104664461493) (lf 1099005862360285204) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283283) (lf 1135014320561684532) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766697) (lf 7822203205952626606120) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027448465) (lf 639585917903945736) (lf 14027448465) (lf 14027448465)) (node (lf 141304358985975) (lf 1044939578295173158) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1351843) (lf 9371702673355143708688) (lf 1351843) (lf 1351843)) (node (lf 105015642841255) (lf 9371810775139363586092) (lf 105015642841255) (lf 105015642841255)) (node (lf 8389369885) (lf 6272559594774731063308) (lf 8389369885) (lf 8389369885)) (node (lf 3260715) (lf 7674728336952530599984) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 127555294691378) (lf 1335431)) (node (lf 8412526040113757855906) (lf 7600869285471334072336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 105015911211163) (lf 7822239238048180518958) (lf 105015911211163) (lf 105015911211163)) (node (lf 1990885) (lf 6567806579146423091212) (lf 1990885) (lf 1990885))) (node (node (lf 10403045515) (lf 3375481) (lf 10403045515) (lf 10403045515)) (node (lf 8633913991695816810658) (lf 927837185984806940) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140200686117023) (lf 9371810782835944980538) (lf 140200686117023) (lf 140200686117023)) (node (lf 7449960495) (lf 127552879165454) (lf 7449960495) (lf 7449960495))) (node (node (lf 44531361898509) (lf 116553869975580) (lf 44531361898509) (lf 44531361898509)) (node (lf 131404458762415) (lf 6715425577628246376478) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928551661581) (lf 116009886122026) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781943) (lf 1044931881579446308) (lf 16577781943) (lf 16577781943))) (node (node (lf 172041) (lf 1144019866924613667) (lf 172041) (lf 172041)) (node (lf 102816619585683) (lf 7527136365566029725736) (lf 102816619585683) (lf 102816619585683)) (node (lf 972894631594852500) (lf 1044926382142177288) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3293443) (lf 1044932981493743658) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3408201) (lf 107759387836476) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 7822284257551779889168) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 68723570860085) (lf 9371873826633658515502) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693605) (lf 1044932979480477708) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743115) (lf 3359103) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055082509) (lf 954863182198259740) (lf 26941055082509) (lf 26941055082509)) (node (lf 4362592317) (lf 9371873836529263165504) (lf 4362592317) (lf 4362592317)) (node (lf 1144045712696787118) (lf 765693304540315668) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 114908697059469) (lf 954870333990141982) (lf 114908697059469) (lf 114908697059469)) (node (lf 8781505959783715618958) (lf 9297996769550045495326) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 15569936444) (lf 1695823) (lf 1695823)) (node (lf 16980598971) (lf 1044939578160955428) (lf 16980598971) (lf 16980598971))) (node (node (lf 4093878285) (lf 774698303697944592) (lf 4093878285) (lf 4093878285)) (node (lf 64325524299813) (lf 7084333445201925619756) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023623) (lf 882780298319200264) (lf 2023623) (lf 2023623)) (node (lf 3293461) (lf 882798992701292586) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 127556100390974) (lf 2617368583)) (node (lf 11879653543) (lf 864777994168942620) (lf 11879653543) (lf 11879653543)) (node (lf 95509714830349899516968988) (lf 9371810779537410097204) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15638257831) (lf 936825695555420172) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863553039) (lf 819744752043212816) (lf 43433863553039) (lf 43433863553039)) (node (lf 96768634470540) (lf 1135019264605519900) (lf 96768634470540) (lf 96768634470540)) (node (lf 6778626117) (lf 950340894631034892) (lf 6778626117) (lf 6778626117)) (node (lf 16846315699) (lf 81371108704276) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 864786796906020910) (lf 10403094675) (lf 10403094675)) (node (lf 4362477613) (lf 6715389554328785485864) (lf 4362477613) (lf 4362477613)) (node (lf 1071970524325265550) (lf 134154579509356) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 14020088509751603462204) (lf 1153052357497307172) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 4362330141) (lf 7084261372214724771856) (lf 4362330141) (lf 4362330141)) (node (lf 34638307680295) (lf 7822239236948668891180) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728715) (lf 1099005861554978824) (lf 1728715) (lf 1728715)) (node (lf 3309861) (lf 8781451916583824146480) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92918464454791) (lf 3309923) (lf 140753059315792) (lf 92918464454791)) (node (lf 8560081976655523119240) (lf 1144006672784883740) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 69823216705567) (lf 7822284278442500816950) (lf 69823216705567) (lf 69823216705567)) (node (lf 16846282987) (lf 765690006005432334) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955787) (lf 94568939094044) (lf 113810124955787) (lf 113810124955787)) (node (lf 61026049810471) (lf 9297915704756752678942) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436399685) (lf 140747421245460) (lf 5436399685) (lf 5436399685)) (node (lf 1135041812513980596) (lf 1153052356423565332) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 116560313360530) (lf 927848737836482614) (lf 116560313360530) (lf 116560313360530)) (node (lf 864788446912544936) (lf 7084360464600666636328) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 680003) (lf 7674512142180183867400) (lf 680003) (lf 680003)) (node (lf 141304358887615) (lf 127554489778214) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1351717) (lf 6862963493724590800912) (lf 1351717) (lf 1351717)) (node (lf 12953510057) (lf 9371864818334892130348) (lf 12953510057) (lf 12953510057)) (node (lf 17248755921) (lf 666609717912698892) (lf 17248755921) (lf 17248755921)) (node (lf 3178801) (lf 1044949474571059248) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 548869) (lf 3195187) (lf 127555160866864) (lf 548869)) (node (lf 88255274378863047984037892) (lf 6641611572038928285712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12886393000) (lf 9371900847131911159852) (lf 12886393000) (lf 12886393000)) (node (lf 17181638864) (lf 738667308729532428) (lf 17181638864) (lf 17181638864))) (node (node (lf 92368171745412) (lf 3285391) (lf 17181769836) (lf 92368171745412)) (node (lf 90068884478223274941366282) (lf 864785690750451740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 96114251527134608856891438) (lf 9371864823832450269238) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1126030764498567338) (lf 792711606990929934) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 113811198828687) (lf 107214597963804) (lf 113811198828687) (lf 113811198828687)) (node (lf 61026049777679) (lf 6862963501421172195358) (lf 61026049777679) (lf 61026049777679)) (node (lf 180325276237832) (lf 116009483075620) (lf 180325276237832) (lf 180325276237832)) (node (lf 2023543) (lf 6494019616045590200356) (lf 2023543) (lf 2023543))) (node (node (lf 253975) (lf 1135014320964337722) (lf 253975) (lf 253975)) (node (lf 1466419) (lf 7084369471799921393704) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 738665109706276872) (lf 1990867) (lf 1990867)) (node (lf 1153061708850118846) (lf 1153052357631524902) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1335443) (lf 3326269) (lf 127555295084594) (lf 1335443)) (node (lf 30239724216359) (lf 7084369458605781860368) (lf 30239724216359) (lf 30239724216359)) (node (lf 1126004372998078634) (lf 7822257252446690033710) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892547) (lf 1044928581433901068) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 837768490630152220) (lf 26941055131685) (lf 26941055131685)) (node (lf 140200551866543) (lf 9298086856935755857978) (lf 140200551866543) (lf 140200551866543)) (node (lf 7449731119) (lf 738671706776043540) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957263) (lf 138551552344092) (lf 5435957263) (lf 5435957263)) (node (lf 105015105904783) (lf 7822230222052832739358) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939107644646129676) (lf 950373882396278832) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 3080310) (lf 7010564478907416199204) (lf 3080310) (lf 3080310))) (node (node (lf 3959676955) (lf 954875282128011340) (lf 3959676955) (lf 3959676955)) (node (lf 8929043885775664726162) (lf 7600977385056530694184) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974931) (lf 1044928581165465608) (lf 974931) (lf 974931)) (node (lf 3178765) (lf 936842186350624810) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 15570141244) (lf 11074084997)) (node (lf 26940786663461) (lf 7822347307946563190800) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738221977629) (lf 7822239241346715402292) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638241477) (lf 76973062193164) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124849165) (lf 927843783054671900) (lf 33538124849165) (lf 33538124849165)) (node (lf 17248559295) (lf 9298086866831360507980) (lf 17248559295) (lf 17248559295)) (node (lf 7315529777) (lf 7674638249566820237332) (lf 7315529777) (lf 7315529777))) (node (node (lf 114908697043081) (lf 864783498371137576) (lf 114908697043081) (lf 114908697043081)) (node (lf 26941189365777) (lf 9371810767442782191646) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644900102929432590) (lf 127557510348862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250171) (lf 1153029267752779812) (lf 16846250171) (lf 16846250171))) (node (node (lf 4228112399) (lf 864770297587531792) (lf 4228112399) (lf 4228112399)) (node (lf 12148170901) (lf 9371729710346070769708) (lf 12148170901) (lf 12148170901)) (node (lf 778333) (lf 7674701293364533772296) (lf 778333) (lf 778333)) (node (lf 3391773) (lf 1071984266072408106) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 1044949475913236548) (lf 10134610055)) (node (lf 128104447402121) (lf 1144001175226662940) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823350956091) (lf 9298086853637220974644) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076870068535266164902) (lf 1071933684510982156) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81605370723237347941498886) (lf 878307490117713936) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637904994347) (lf 1135023662652096540) (lf 34637904994347) (lf 34637904994347)) (node (lf 1026937276964839618) (lf 950367282910494732) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8389566517) (lf 1153025968144105492) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 1144021519413788718) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 7822194198753371848744) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5436465169) (lf 630578718649188360) (lf 5436465169) (lf 5436465169)) (node (lf 16980590836) (lf 1044931881713664038) (lf 16980590836) (lf 16980590836))) (node (node (lf 532509) (lf 6420223621556246741008) (lf 532509) (lf 532509)) (node (lf 12282388647) (lf 7600896322462261133356) (lf 12282388647) (lf 12282388647)) (node (lf 2056347) (lf 6493893502061884063756) (lf 2056347) (lf 2056347)) (node (lf 3260711) (lf 96764271493168) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1071953475720282160) (lf 1106053)) (node (lf 95119098552453) (lf 7822203192758487072784) (lf 95119098552453) (lf 95119098552453)) (node (lf 34638710399019) (lf 7600869301964008489006) (lf 34638710399019) (lf 34638710399019)) (node (lf 876647) (lf 1044925282898968588) (lf 876647) (lf 876647))) (node (node (lf 1006739467) (lf 3457393) (lf 140753461166188) (lf 1006739467)) (node (lf 96218878664843) (lf 1135001672419213340) (lf 96218878664843) (lf 96218878664843)) (node (lf 106115691405471) (lf 9298113876334496874550) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389501005) (lf 78072573820942) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842271574581174410) (lf 105564055535644) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 105015240155307) (lf 7822194193255813709854) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893214411) (lf 950356289807319082) (lf 13893214411) (lf 13893214411)) (node (lf 974903) (lf 1044928583044513828) (lf 974903) (lf 974903))) (node (node (lf 10671546515) (lf 918841539252813888) (lf 10671546515) (lf 10671546515)) (node (lf 92484965266054652776169490) (lf 9371765736944066543656) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12544308438262509879364) (lf 738665112927502344) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17249067201) (lf 7231916403891613597738) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 872488965) (lf 3473729) (lf 127556100014140) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 7084387473004291375120) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9224227823600260169882) (lf 7822284274044454305838) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 792710504258076684) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124898341) (lf 954862082686615580) (lf 33538124898341) (lf 33538124898341)) (node (lf 140200551833759) (lf 9372080998813587701818) (lf 140200551833759) (lf 140200551833759)) (node (lf 140203773452495) (lf 8781388850795878055956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288473613) (lf 139651063988252) (lf 3288473613) (lf 3288473613)) (node (lf 131404458746023) (lf 7084369466302363254814) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 950367285460631602) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389615731) (lf 882795691481989156) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627475) (lf 954876383787122766) (lf 12550627475) (lf 12550627475)) (node (lf 33538661834789) (lf 7822347321140702724136) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422855913029654) (lf 7674638242969750470664) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 3162383) (lf 1098971775351881770) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 130849266565180) (lf 13221601413)) (node (lf 1333091880732508196) (lf 9372080975723843518480) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 33538661785629) (lf 7822257255745224917044) (lf 33538661785629) (lf 33538661785629)) (node (lf 15369543845) (lf 1044939576550342668) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 711647910458277904) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 918839882200645660) (lf 97318390292645) (lf 97318390292645)) (node (lf 565315) (lf 9372081008709192351820) (lf 565315) (lf 565315)) (node (lf 202317522141232) (lf 801722101559345172) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 936845489248256140) (lf 864785697394393132) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35737416622097) (lf 9371864810638310735902) (lf 35737416622097) (lf 35737416622097)) (node (lf 113813078204559) (lf 127557308145744) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329366077) (lf 127554355560484) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87421510402190) (lf 1134986279256293392) (lf 87421510402190) (lf 87421510402190)) (node (lf 134702322573461) (lf 7600869300864496861228) (lf 134702322573461) (lf 134702322573461)) (node (lf 761883) (lf 1044949471886704648) (lf 761883) (lf 761883)) (node (lf 3522845) (lf 1098971775352274986) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 140753059217476) (lf 13356032135)) (node (lf 11342749833) (lf 819747494782369820) (lf 11342749833) (lf 11342749833)) (node (lf 69823350956079) (lf 9372080995515052818484) (lf 69823350956079) (lf 69823350956079)) (node (lf 128108541542568) (lf 6272631653468280750094) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 87420906365063) (lf 1144003925214478352) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189316623) (lf 6420223629252828135454) (lf 26941189316623) (lf 26941189316623)) (node (lf 8412670172895966150788) (lf 950352989795991572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104664576213) (lf 1044949472692011028) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704687637) (lf 927840490224205876) (lf 5704687637) (lf 5704687637)) (node (lf 106114751783081) (lf 6862972514117985091624) (lf 106114751783081) (lf 106114751783081)) (node (lf 663569) (lf 630578721870413832) (lf 663569) (lf 663569)) (node (lf 14093884496544902398014) (lf 91266713354278) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 319523) (lf 7600815242275805528080) (lf 319523) (lf 319523)) (node (lf 16577454263) (lf 7600923344060025405484) (lf 16577454263) (lf 16577454263)) (node (lf 6241820701) (lf 1152999579327774732) (lf 6241820701) (lf 6241820701)) (node (lf 3162411) (lf 1044939578966261808) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1153055656837546032) (lf 1597573)) (node (lf 99517413499013) (lf 6862999522521609830416) (lf 99517413499013) (lf 99517413499013)) (node (lf 94905178124558541550600218) (lf 6863008546213539004462) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 747674507984289804) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403029131) (lf 3277173) (lf 10403029131) (lf 10403029131)) (node (lf 102816082649227) (lf 837765192095219740) (lf 102816082649227) (lf 102816082649227)) (node (lf 140200686117047) (lf 7600923351756606799930) (lf 140200686117047) (lf 140200686117047)) (node (lf 110016824868412175078228012) (lf 1044949472289357838) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9346855575561) (lf 112163272884252) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318524477583) (lf 7084333437505344225310) (lf 97318524477583) (lf 97318524477583)) (node (lf 8634004080183119200394) (lf 950367284923760682) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577880247) (lf 7010555471708161441828) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 954870336271843392) (lf 12282159239) (lf 12282159239)) (node (lf 100617462112403) (lf 7822257249148155150376) (lf 100617462112403) (lf 100617462112403)) (node (lf 134704738771093) (lf 747672308961034248) (lf 134704738771093) (lf 134704738771093)) (node (lf 3195139) (lf 9002803834970951778346) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 140750239547452) (lf 1409392645)) (node (lf 127005875314855) (lf 9371783738148436525072) (lf 127005875314855) (lf 127005875314855)) (node (lf 68723839311931) (lf 9371864819434403758126) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 9002803818478277361676) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136398098442) (lf 3473789) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59927477723179) (lf 864791188308672540) (lf 59927477723179) (lf 59927477723179)) (node (lf 9371806279240076607646) (lf 9371864829330008408128) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1144045712696983758) (lf 8781397857995132813332) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5436219409) (lf 878307491057238046) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 7084387480700872769566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114362968260748) (lf 1098994319501459506) (lf 114362968260748) (lf 114362968260748)) (node (lf 17114833147) (lf 1071946878650122276) (lf 17114833147) (lf 17114833147))) (node (node (lf 33537051025421) (lf 1144052856904466556) (lf 33537051025421) (lf 33537051025421)) (node (lf 64324987412517) (lf 9371900844932887904296) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777815) (lf 7674647250169005228040) (lf 1777815) (lf 1777815)) (node (lf 3391763) (lf 8781505956480817807402) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1105927) (lf 3490127) (lf 140753863868476) (lf 1105927)) (node (lf 11342766245) (lf 810734797835190300) (lf 11342766245) (lf 11342766245)) (node (lf 95507501207548606221221916) (lf 7600923348458071916596) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16040927463) (lf 1044942875085275148) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 878297594512916496) (lf 1171471) (lf 1171471)) (node (lf 792728653582860428) (lf 1144019866924613660) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1663171) (lf 9372081013107238862932) (lf 1663171) (lf 1663171)) (node (lf 16577896691) (lf 855765297222090772) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 810743601377476654) (lf 3422724115) (lf 3422724115)) (node (lf 26941055115281) (lf 9371900839435329765406) (lf 26941055115281) (lf 26941055115281)) (node (lf 936862535504150670) (lf 17181769811) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 14020088513050675216444) (lf 1071946878650515492) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 855771350710796430) (lf 6641539514444890226704) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 134702322458773) (lf 6863008545114027376684) (lf 134702322458773) (lf 134702322458773)) (node (lf 614427) (lf 1153035862943596552) (lf 614427) (lf 614427)) (node (lf 3195173) (lf 7674647272159237783600) (lf 3195173) (lf 3195173)))) (node (node (node (lf 139273) (lf 3514795) (lf 127557308350544) (lf 139273)) (node (lf 15637815465) (lf 927833887449874460) (lf 15637815465) (lf 15637815465)) (node (lf 69823216705591) (lf 9371783759039157452854) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449976939) (lf 1153011674090078222) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124972175) (lf 107212987154460) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026184060943) (lf 7527028273677414498334) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893165191) (lf 116008409726996) (lf 13893165191) (lf 13893165191)) (node (lf 139104664330421) (lf 140753058824212) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283269) (lf 1144013272338382900) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318390276241) (lf 9297942731852075089960) (lf 97318390276241) (lf 97318390276241)) (node (lf 14027432081) (lf 7674485120582419595272) (lf 14027432081) (lf 14027432081)) (node (lf 141304358985967) (lf 8781505954281794551846) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1368227) (lf 6420241635954756255760) (lf 1368227) (lf 1368227)) (node (lf 9076653868811560468630) (lf 7600977387255553949740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 6493920523659648335884) (lf 778319) (lf 778319)) (node (lf 3309867) (lf 1044942877501194288) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3178813) (lf 97863783120946) (lf 1597575)) (node (lf 8412490009117514285188) (lf 7822230214356251344912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 138001528610987) (lf 9297978763947629002798) (lf 138001528610987) (lf 138001528610987)) (node (lf 1876163) (lf 765688906493804556) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 954858784151683100) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 105015911309487) (lf 7822338323837052616762) (lf 105015911309487) (lf 105015911309487)) (node (lf 7449927759) (lf 1071984264193359886) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140973577) (lf 116559171977244) (lf 1140973577) (lf 1140973577)) (node (lf 131403519221903) (lf 6862999530218191224862) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947140) (lf 1071972721200316458) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144050111280365750) (lf 792723701618835492) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 153933104447496) (lf 1144019869408149568) (lf 153933104447496) (lf 153933104447496)) (node (lf 133603213631667) (lf 7600923341861002149928) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098997070630109332) (lf 6494019600652427411464) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3318163) (lf 801734199408476202) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 127557308121148) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 9298023783451228373008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 33539064438813) (lf 9298113871936450363438) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 855760899175579660) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787531) (lf 3383707) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926672416805) (lf 1135007169977434140) (lf 59926672416805) (lf 59926672416805)) (node (lf 4362592305) (lf 9298113881832055013440) (lf 4362592305) (lf 4362592305)) (node (lf 1144045712428351662) (lf 765693307761541140) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 97316511015049) (lf 1134996726899245086) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959233624260750) (lf 7527136360068471586846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806735) (lf 15570985020) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114816755) (lf 855774096402137124) (lf 17114816755) (lf 17114816755))) (node (node (lf 6241624093) (lf 783705503086903312) (lf 6241624093) (lf 6241624093)) (node (lf 64325524299797) (lf 7527055302971760164908) (lf 64325524299797) (lf 64325524299797)) (node (lf 1630359) (lf 936823494652952584) (lf 1630359) (lf 1630359)) (node (lf 3408153) (lf 1153029268155433002) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3473749) (lf 1071984267414585406) (lf 9597689991)) (node (lf 97318121824393) (lf 918821190502694940) (lf 97318121824393) (lf 97318121824393)) (node (lf 1564735) (lf 7822338320538517733428) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 127552744947724) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789794827) (lf 819734301515366416) (lf 43432789794827) (lf 43432789794827)) (node (lf 95119165653132) (lf 1144026463994478620) (lf 95119165653132) (lf 95119165653132)) (node (lf 6778691653) (lf 950349690724188172) (lf 6778691653) (lf 6778691653)) (node (lf 9224480056519836713138) (lf 1071938082557100052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 878307492130979886) (lf 12013707411) (lf 12013707411)) (node (lf 3288702993) (lf 6862963506918730334248) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 140753461166163) (lf 1712209) (lf 1712209)) (node (lf 141304224768245) (lf 6494019617145101828134) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 253969) (lf 7822131135164449013776) (lf 253969) (lf 253969)) (node (lf 11437512784544503578646) (lf 9297978762848117375020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056403) (lf 140753058725896) (lf 2056403) (lf 2056403)) (node (lf 3326245) (lf 855780690384879664) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92918464454789) (lf 3342691) (lf 1071971067906326608) (lf 92918464454789)) (node (lf 1400875) (lf 783720896249823260) (lf 1400875) (lf 1400875)) (node (lf 34638307647519) (lf 9298023804341949300790) (lf 34638307647519) (lf 34638307647519)) (node (lf 16040943819) (lf 1044928581568118798) (lf 16040943819) (lf 16040943819))) (node (node (lf 113811198697611) (lf 95668450738204) (lf 113811198697611) (lf 113811198697611)) (node (lf 34637770743823) (lf 9371702681051725103134) (lf 34637770743823) (lf 34637770743823)) (node (lf 4765294601) (lf 950352990869733412) (lf 4765294601) (lf 4765294601)) (node (lf 1135041812513849524) (lf 1153055654958497812) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 954862087049461892) (lf 1135014320695902262) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 797232803100295312) (lf 7822230227550390878248) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 942163) (lf 1044916486537379848) (lf 942163) (lf 942163)) (node (lf 140204578824383) (lf 1071984265803972646) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 29140078370853) (lf 7084324422609508073488) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953493673) (lf 7822347323339725979692) (lf 12953493673) (lf 12953493673)) (node (lf 17181638864) (lf 1153002877862707212) (lf 17181638864) (lf 17181638864)) (node (lf 3211569) (lf 936845486764720176) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p35103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x450c6bb809f05c20a82308c0b91b1607b46d782bb007a080c3ed8887112e1f6444d88830fae22b43ff864101320a8c6e8874f01360ca41958dc71aee12ec02e8367045a045430786110d2e1bb428c858d019a013c6e55143811e046c058511b8172362c0f68daf057635f401e82030fb2226c4108dd50fde1a22243c8290fde1f840fd80b91b1607b41ed914307ca08a4329860f0caa371c004805d1ba635dc88d82871b4a1a04195809f0546102c6df84bb090e1dac35c46759b5e07ec05c8d8b0cea0e8c1d386db1baa451c05c8d8b0c821fbc0f68dbf077a08143ec889b22972084344c6891ba145263f787e1050a0a0c307800904591a2620580b91b1607b48818da50836371c6df84bb0e9e116233ac7ef1b5e07ec0af86750d120e9430e86250cd2373a88bc333222d1a2605c8d8b0d12451e15d8dbe8d13102c05c8d8b1afa00f40f682851b4a106c6e38dbf1b4612ec10187d9113620840dd84568ceb02e46c5815f1afa00f43f787e11b3636bc0f6860b0c1e08b4004805d1aee19d420591451b4a106c6e38dbf1b460aec25d82090fb2226c41084590d1237428a2c1ed054e0a0a33ac02103f6374433a8679228a0a8c6d251458cf219dc6d2832b1ba5450e05c8d8b03da0f6c1f38d9b048e08aa8a0c6711b9d44fe122866aa27b099489dc6450cd544e60378240a26f0eb40fb80b91b1636fc6d183af077a36dc6ea83e70db6382a89ac1b1035e00aa899c1f10fc21fbc1168009050d1ea645687a8a2631d3c34b512f917e2272896c7f30f36435a895c67b1ba544a61918069053e188c121510f835e10a287fc657221d02e687f80b88ffb1f8445587fd06cd1e5e3cb800ca24f226c41051258972100a891c1ef05c608ac11683dd00ba371c1938d76a2431a0c2f4511f824a35da88ec4cf0c7e1634270511b9ba20b0c6df51199156201288bc77d096522662f185368f3f1bb40b9879f113102e66e780b90c9219ac32b809aa22b1974335511380d6170a277c4d309dd444603785c2a21f1df435c510d80d208fa885c23b047a006431182a2910b19340fa83d304391e863d08884a21322ac3f0510783ea01543278220a20b195c335479b8f361f9243fc6170f4221fa2a9c4d500d6154c32f84faa20719e414251018fc222ac3fe50ff84e2373a44ac6db0df902e605c8894a1fb1f8c87dc8ad0fe11eb612a81f5061a43ec10f86190c361eb287dc00f002208fc311829ea1f3055c1c750f7a1c2207a87ad0e10f4d43ce26980550c9e13aa3dec4d300aa193c276479f8f3e1ef2870c8ab0fdd1ee63f188ad100d1eb611f8019053d02e60fa82d5059e37446df8d6b1b4a43cc8708dcb0c9e02e41348220817343846e5864f1ba236fc16a8d6b059e36948798679054a0eb41e88d7d01720f146db479590ea1eb205cc0370382134c04881f10822055c14487ef0f2a1e9c3dc80b902e614642c584eea1c30b546b582cf1b4a02446e8867903e236fc152863b0a3a00ec87090f51b6e104414487ef0f2a1e9c44080b90d2e07043a78d7d07ae375287ac03b099e0f2c1e68d7d1baa07042c680b909c21eac41ac89b1069438616a8d6b0076374428e863b099e36fc1678da521e6024433c81f1054a07d413482210c3a19346ea874f0d2e220444187950f361fbc41a828909c2102c208858d1b6e43846be50f3812219e40f882a503ea004c0168055042e01446e58d7d099e18ec28e81c101721e9c3d587950f361fbc41a828909c2102c208858d1b6e3754877c6db0751225613481f521da372c44a8011005a01340288d6b1afa43bc10e83ad078a0f4c6db8dd51b7e07cc0ab86d50b1a07040b987b90f2a20141c9840b082210346d28dc721e30c3c14d50ef8c92373a44ac26921da372c0fa821b043e0eb41e883c507a6186c31b8d7d1b6e37546df8dd102ae16340f986d50e9e1bb444a8795100a0e4c2058411081a36946e3830f053943b60fa80550c9e087a875c04d019543a644190e791361f62872c63d007a082a871c685014a0a82870c15f0751437e3cd887b0c2d437604f90db8d020a7a86cc5c50c01435e0f8805d05f608b23e8c8bf0fa13ab632b86688223191c334410f821e00640884dad8db60f343804da39b1636fc1dd8d7c9b3315ac83b4d959b2a3ab41df8f329b2b0ef41e08eda9b2736546c98d9f05da368a6cacdad1b320b9c6ca4dad85f20b946d650d5814a17a23d2c8a1114620b23d1c8a5114e1e8c3d288410f8a141c2d5c5ab033d434e2c1859f0b3a1b8426c90d18e521424867c8a5219b224442046739b3636bc1728da48ce319cc30c8670a197160c2e285c2a193091c6c650c78ae2143c2ab50c581320b4406550c3864a430634086baa17f1a0c14f50bd8cfa1ada85dc42d21731d1c3a28634a16f428c0eb867f835600aa33ec67f0cfa17a285ac8b310b542ce2868520a16314542ae48578f4a215a857c77d0bfd42b639e90ab851a10aa854c7430f09429e39e8766a14b1c6c3a18789065610aa35fc68105451af635f86230d79109e0d2843b0829109621385e70849428e0c781a903ad42863228668a13f06b40e8509d87120f7a84dc16f033d42663609046a12f15ec2e385928137374c6e886c31b5d025e04b809b0bd142560f88301081e0a12705c15f074d36260f682069ad3362401c80331ad13626705802f1b11) (ReplayFast.packedGroup 6 0x91489d40059baa190436a820b000a0e4a243c6470cd90cbe003832d9b8e0bb443d8db681ab001c6e382ed1b6e21ec1768db7065e375436a80b91b1619041db82e303da121c6d280d51b360c5c3058d7701260a2c3f9889b0fb220241c98005065a082a06ac4871b4a0bb46db832f1baa1b5405c8d8b076e001c6e382e303da0f741c8880b110e1f9c3fa860d1aee0c7c6e9867b0caa0352306c09300ba4544145448785da36dc1978dd50daa02e46c583b7000e371c17181ed06220c341898d771b36374c1ee805d0caa0e443dc822e865f02e46c5848722da0cba100c60d0c1207b43f28809045608041c84487800e371c17182ed1b6e02e46c581ed0c1e182c6cd83dd0c26374c189831f1b4a35dc209805d045e1f8c45687f1090e36fa309c2ed1b6e001c6e3887b05c602e46c581ed0c16366c30782ed1b6e001c6e383dd0cf636941888d7700ba08bc3f188ad100e184c8b883908c170c3418c912b1b490cbe0038dc705da36dc19786530fde0f7430547ef8ca6001c6e382e305da36dc05c8d8b03da1fbc6e9831306320c7c6d28d9b1aee104c02e80931b9e0a2c32287f311361f9489f82288fdf194c32a860b9b36373c130913a865f37440038dc705c60bb46db80b91b160cbc45687d70fe2201c3058da50fde21ee2068dbe8fdf02e46c587ef059236fa3f7c2ed1b6e001c6e3830d1b360f7405c8d8b22e207b41c780050415182e0f684130566440a197c7e31b9e19146e880071b8e0b8c1768db70172362c0f682770cd619746cd83dd045e000402e8d7706223694159832f1b7d100609d80ca865f0bb46db80b91b160ebc0038dc7081a0b8c0f6820b0faa22ac3f087ef050a459c6d28d9b06220f746b58d7681ab08bc004828a800f02e46c580d51b4a001c196c2af1b7d035630580b91b160c3c1908daf048e366a003c60b0172362c0f6800711361fcc06a8daf048e366c197832d22c1001e305824505c60bb46db80b91b1607b43ec87e510f644cc6be831506360c746cd8d771ba6017433d8655045e13141ed80071baa10046e8400783da0edc36a80070415100605c8d8b03da10026bec60b0172362c6d782471b360cbc04d440188020eb41ea90e51af944ce05c916d1b15182e1768db70172362c0f6860b1b360c54190832f065a36bc6d28dd31aee0a9c8af87f311361f648b9512383da1f643f28207000208a233ac4d30c9619d2305cdbf224636941768db70172362c1d782af2246369405c8d8b22de182c3ea8d7711560ccc8998dd2800f001c30b512385da36dc05c8d8b061e0ca46d78dd30caa448c3f088ab0faa451c1768db70172362c8b9d16f22e30ebc6df516f8172362c0f6820522db18f46e8516b809600aa8b4c0a30bd143c604c90f081ab0c7489580b91b1607b4171831b050e024c6bb40d181a2004406a516785c60c342438da4a24f449c3ec51658cba0984335515983f645628b1c64b0df944ce33d9132a2c3374c6bb915f8cf60c0c0498286a2970c5c32e82612219182e02e82fb03da182c11686090c1e08148a591568c1707b43f087e3115622b43ea87f1040a182c8ab515d83b22bd28adc10900ce170a411c887104545660af83cf21dd455e04982fb050d44ce17e8655226545560fd831507ea08f28a2c09f2289121e05c8d8b055e07b424382831ba6024c18f8d76a2a709141c151518c1e08ba8a7c4cf0a3a13828a6c09701a5452e87087d4a29307ec1e486db074d20e643a8838a28b0c4414f5141a2121f5288bc6230cd542560af8da3809605e26b5c05d045d1a2633c869685db0bb48a04673898a0c6c1c142ed85da09dc6e743a185a20a82176c1fb0172362c6d782ed048a091c6cd8dcf07ce1974120801b0ce60e841d546739b5e02e46c582ed048e366c12283e703f6373c32e8241003608f417181ed07420e9c1d683c7079235f46df8dd5007a190415d820b0faa1f64455889b0fde452a1d0c61d0cdd0bb66d781fb05da0f9c33983a11b4a1a2484a8d6a8d13102c007801b00d21a246bb86db0736368c6ea43a19b5e0bb433983a10ddb0c9404d43a187ce07ec1d091170d13102c1f381fb0172362c00d8069074e35dc1d683c91b7e375437687d50fb222ac44d87ef10421a246d282e92237024c8a246898172362c15d841b1b8e0bcc34443a188160f9c0fd862507421b6c1cd82431baa003c03680691aee368c6d2841b084244dc6e381d705e6071c58a4da38172362c32081ed05d20a9c04982830fe6226c3ec8205078205e46be467385da0f9c0fd8da322361894339823ca23707ec1f383ab0036445e339823a9b470bb41f381fb222e368c00d8233075618743358dcea22f0bb484ac65d1b9d368e17683e703f635ae120867384ca373a243c67b21290bb66d781fb1b36121c17182ef0ce60bc41768d771ba6371c04f868108360a8a243cdaf090e22ac3ea8dbf0ddb02e46c581ed057618446ea83c90db6374431e8205040e368c0208dcb0c96166438046758b3213b2308c1ed0c820ef410244879b3636bc0fd80b91b1607b43f087ef090e19d41d683c7079235f46df8dd50576446c3088da52292103c3768dc6912f1df43c946ed8172362c6d782bb03da374433c809b050e024c6eb8d77098e445a308c6110d02026a308c0b91b1607b46d78dbf057600f410187d911361eac3088d6b0382)) (q (ReplayFast.packedGroup 6 0x1c3c39151e1901e2fcc5fa870b15da2fc42e2880f0f26180a8efc50f23bb15c429951db8e161cb42fa84530dce47668c7875696bb1c2c39686e50e46227c458c8b310b622c45ae514783ea451a407c1e7101d1bb637684c2a3af12ac0ea51d586c2130a8e9c5f90e161dba8e8c73b0e7218d28e7c5730a6547363858726a397179c3b351c9914620fa8e3d1bd0a051f3e41987cea3371c2c39a8467117b1c9c44e88bf0bf222f43b74809913620225ecc7350bf211dc389876e884f1cd423b8426901f203c5f18bd917ea1cdc3c581d9161246fc2034bd98bf21cd43858727113a22fc45e876f08ee11f45ec8b09032a466a8e2c1e513fd470e3878726a383136c28451bf895e0cba8ded1ad1075466e39a85f90ede1db422f847b0d4607548cd8bbca377031401545918af616428dcc4db20dd203e0ec880ea36f13cc28351b58da246ce450916191462232427d161109d46c626d85028f3b003443a879ca35f43343e1480f901e079c584519f8e4e1a8c8cf88a490c321dc43051ad917e213a407c1e7101d46ae0228080a353195c35b4d9b8e7a366a8d3c0430195253e2fc870b234d203e39e808b101e253a6c9c4812339253e4a781ad011607948d487db213e074c4ff85b7032603d4300823b177a050c0a0807b1b2546a64a781ad03ca427c0e989ff0b7603d407585e90d0a0a7a407c45f095212842528bf517b22ef43858189044e0f8c8b0880ea34f1a943678773234b2d8c44451a38af605c437485ef0b25468603c84f30ace141a8cfc6cf111f224444750a58e3642946e9519d844e0f8a3fdc8910ff5466e0838beea31f1c8c86ed18f116142963a184a3035a465c21590a521b92bb62fa857b02da2bb25b0c57b02da2d828ccc17702ea00aa8cbc195232b06b40eb51938a1e17a28c8c3e707b146362f6918c8017002c391439189161e3c1c8518f9166227a3e6c7cd10ee22e28c6c70b0af62bb63728aeca3171ccc3739139887a1d5a6e5c71b16d71e348bd4b658af62d8637285928b3f160c37b859e96bf128c1c84b5b81ae372a576c59314d3216c459889f0e41279685a889e811729a45768a690116065489c8b5f03ce07945b089e5092a075407a80f716b62d948c5878f16d619c435e847b0d46417a8c5c605028613323ecc70b0fb146261ef8811882a204440cc8b31031461e3968806a30b22fc407512f8e4644bc407518396c622728c0c4f310cb22fc43285aea2ff1c5438c8634906320cc418517d918a21564488854a2f71cdc3c15177870e06241ef408b94d2022c576c1d915d94276373872296d31c3c84e4b5d8bea15ec37287570376164a045ca6916ba022c2db85b503ce2d8489e8b5f16ce2dac3c7912296cf1c3c405c5f90e6a11dc8b3876e811729a45ae917701162dac3c786028117022c0f289e4811745e45b485f50e5a17e4387808b16be11dc221876f117a22fc45787570eb21b945b390d90aee202a045d17916d21cb42fc870f035a123c0e980d701ea03dc5ad8b6509021aa4045876ea2f31e4430144278712109a8bbca6903ce2d828bac68f208d45ce82091718d8a3f9a8b7c4a9213d45b63c58602a2cf22f48b0c8bf113a1c9a045c8c511222154300855f0115362e2fc84851b15454626d851ea28f192410e513f892a44fc02f81d4a27f12546be8653035200aa89ec48f213d44ee2bb8600a273128484f513787be204e45188128f83228c3e051338d1e4242895c73d0ec51bb637688bca247127488fc7830bce074288dc04b02f2440601080d2a1b7161c39f86de9bab0c0c7f44dd38e8612a43c44dd18b06167a6e5c0a70299166e2c1859a9b8f057c1d1408b89e6151a044c089001e022a6dbc6ad0d6218d26d7c3950849369639984370ead366e1ca84289b171a943b84d7d892a35de0ca81d09ad706ac07581ce96c722fc45e487b8bf21c4c235876e90bb06b484f8429031e06541d3480b8d1e2d8a403c5f90e26120c3b74805916622c23f8c85d0eae228c45a43c387120f0a3f7c5090fcf216c3f2c8b310791f86451885c8fb712840ca909e8fb317e439686650ede22c445988c08f8f216c45987be8f8b195c3c047b991661f1a376c8bf1055199639687568ca706ac0e842078082081a309c099064a436a305c6650cc6170a243c6810d710e463a1832f8e361e0a06ac1f70cca44e205cc62b0c5e058c1d4400581aa36bc05c8d8b228e0012176c04b01a500160028dce84030f5437e400b914e001e43b87c4800b0bb46db860b1baa1b5405c8d8b0c82001c0058d9b04ca19740fb8005065e03546d7861304ca19741768db70172362c0f683db0722121c4058dcb110e0104100460b800e002c3058d9a8c270904034911e8c1b0264065460b8cba44f21c7c04b012e032a003c2ed1b6e02e48b88d8a800b03546d780071b8e12fc002400b81aa36bc05c8d8b048e0bb46db80071b8e0f7419782e303da45bc3ea88ab0fc22014114800b071d08063ed820a800b0cbc06a8daf000e371c17182ed1b6e02e46c580051aee08046cd8331013508061ee824706ce200444d82012245001606a8daf000e371c17182ed1b6e02e46c581ed000a366c1ee824700ba0d9c8808228800b182c44d91370009182e19780d51b5e0b8c05c8d8b0fe6446c3768da4800b0cbc1768db70172362c0f687d91012373c32e800522de) (q (ReplayFast.packedGroup 6 0xe7c36f52118e26484292ac64f09dd494e34c8788a4a31364370859aa2c31e2c8b051c58b7a1572543c4af03a11c2654387092389493e2f18766a49b215446287728fdf136c2f587ef0b21492e5348592a49317e40c487130f6e231c3b652478a8245f43b65245812a033a921c525248317543a9523f8bda05bc3758592a47b178c29c4237846e1c74333523b8092020a91cc71b095e1e2291bc05f010548d639692278e16489a919c0832463006c0bc522f8e861e0a3e9c8550fa548b68e885e8a4571a943b852298e5a1db22d6c5ad0e45489e351876ca44b0124021853aa44714cc910c04f09d9487e02580caa43b1504902c5d50ed9451614b842a97eb16bc866850697e717142ff4bf1918220148fb47478e8e45125f7c72d17db1c2c3b64423884617a2403c8072306478a5e5c02102f12ef602185349613191485087e78c4a1bea1cbc7e70b1d06460c883968aa319f42a8851692a313cc2a1494d809213a2427c5110bd11c26384884f0ad62fb2455c1971155213e384913b0b6615945f790c701ee2c22384d2050aee15d45f68bef09e614343848bcb0f862fc42e2916d17ea1c2c351884f0a811efe43787268e1348142bb8bed0aea2fbc28684f3022a1efc1228951129a2fcc2f8868f0e1248745f885c50c061e4c90b8bbd16132c240ec8a86977b1a9c5de80f50d321a9c5de84b103aa200e0e985c10bce1e22384c68f0be21434279819d0a0e20ec41e91c9219a46b4423888d114a150428f86d10e4e1a9c34f869b09ba1c244018366a43b136c2c8851f1096217a90dc54722fa1dc23e1c5eb09b61f0c2c852198b8a45b290bc5410d92215e42b889296b7150c5ad85249797059c543816d02d62fc42cf8bca8fcb140c3f2851ea42b063c01552138e164846396876ea41f07540e781ad0965483634786cca41713fc2c84397872e0592904c64b09d54816904920b240a2fcc302878b17ea1c2c3d18726a41743645f8816d150d27964f2858ea41343645f8857b033a066c9028bf30c0218142d9878b17ea17e43858727113a227c5b18865216a13fc279859117de17342f5876d17da1a64903c50f0aa9481686c8bf10dca17b442085928e0b1a9c2a346ff8e0a187437f5203831e0592900c661048521b63ce886c8b3f17142cf51ff8e6a1dba8fec0f90ab5442e3c5910aa3f71e2c5af51f98c8e13aa8fbc5f50e66110c3ab51578d32453e118833ca207440c390513f8d020a82401c87f100544a602a864f0445442e38d917aa20716a428150f98e6e1e02878c50d0a81439602984eaa1931a9424087729b271a8c2a04d8b8e5a362a3dfc7bf150d22fe02280490b3922ce0cb88ad80ca170a455c1910055228e2b1868f0a3e15048d688449143065489f489b8e26364a103c643040d22460fc910a910f07e4894487d85a243c21d0c1f9074121e60f7915690ef18ec8a7487584964322439c1f321f121c60f89102906707b4872422983de08a21c9c1f3072508b60f7822c845f07bc117422b83de08aa143c1f1050d0a0e0f88282851307c4144428583e20a12145c1f10515138626784e08b2b15ec2ca420583da0812105c1ed0415150e2fb85428b2715ec2c9458f8af6163a3b7c5f90edd07262fd81c88ee317e43b8476d8bf21db22a3c5f70a8d15062fb85408a8b17dc2a2420983da0822101c1ed04052076419881c8bb721dc2ed47b790ee1eda421c8771085003644d800c8f2f22b43cb47d7915a1f5a425c89110951fb644887ec90cf228c433486f91462282434c8b310d105664598158908f22cc423480d91662032435c8bf10d5205e45f88168f6b21d43da47bb910e1eea30bc8ab0c2d20a645588288f5f22ac3d7461790f2185a436c87d0c2d176e43985da90d721bc2ed486990e2176a2d7c86b0b5d219e43485ae8f6f21b42d7479990ce16ba0acc7b702b100363cc800c8ee717e43b94dc783f6371a88ec03f2239457e0f8915ea28b07e48a2510d83ee4432309c1f90c2536b63268daca1df07ec87750c38cc2430a85fc1f9217d1afe0fc86be844707d4111422183ea0882273c4d309cd13b626984ec8dbf161c36f41658b12059210ec1f50439087e0fa821e843707d410d424183ee0902121c1f704850a6e0fc829a847f07dc11f423d83ee08f211dc1f70475168e2c185a28b3b160c2ce45a18b06168228bc4d70a2d13a626984e889d7134c27544fb89aa13ea151c1f905450a760fc829c854307e4150429f83f20a7a1d4c1fb07510eae0fd83aa874f07ec1d343a383f60e8a1d2c1fb0749382e0fd8e0aa32f12848cb4dcb892e372a86dc71521b5452e0fb914aa1c707e487147ad859e1eb28fac0f9218d47ce2878536a3e303d48f7c1ad094a074a8f5d1830e45478632286fb0c4a19aa8bac18907c51f1638c87c4a2c31cdc8df50d38d9e20fe8b0883e97c722e4426c877109927fe43088b88fcb1f94423466d8c9219b23e1c7e70a051efe4078bf301161f0c3df85c517e11efe03d87be90b71b945b0884193ca1ca23e1c08b101e2fcc8f0867100f61efc5f881e521b21f0c4ff8be30aee110c8ba8bec8f8743648f5855f21a6059c0cf87a30f861c9c44885a91082141a3dfc16d16c22bb442d85ad11661efc0cf51ed81d603bc01551eb830a061c8b78b0896c317d45b051e98ce23f928f3c671208d479644f8728a3c7) (ReplayFast.packedGroup 6 0x29a40c4818714b149de374924a8b2b18142af870b0e46227c85a859503361e8a6f1cac10e1e378a67ec4c70f1e1e4467e86e902de49dc95ec70f0e162b0293bd2c5157e378e0c48a6899fb2af496a8ae915ce0624373872d0e46201c44e8a63230a2d8c96192350eda2b2457086a5035a400c54f4c3f8b8e4b441ff816b1bc633f498784c70f1e1e4437f8c3f19ae3b963739276987f0ff40b592d107fe476c95e8c8f035a074c61f81e5149530fe07b80f519a230fc35e8ee4a61f33f46f185c702d64b440f286050c0616dc89e930f146610ec771530fa4ea15d498c86bd261e3bf498dccd30d4e310298cc49901ea0752987c6bd1dfa4ab635286a3187149d630191238b6a16dc891520ba4ea1c9a67ecde30b8e05ac96883fd03b22cc4905860503121c3c67e8cfb2386079444e89df10ca15d42798b50a4171e3c3c8918196ae476c5aa48419082468a6f1c5c7154b468c85a889f0dd21ca242dcac925862ba23dbc5f72301171e2e387b725a20ffc55286ff1bc60ffc1fe885b18921c3c0c4816d0bde15ec67e8ef70e4e09ec44e889f1b02219485a920a9bc72ac43728eff163b06746f1827b21192a962e3857b0f6e0ffc1fe86050abe2c74552870f03124ab44e0807717ea2ab42b88aab09b6142486688a523852fd62fb84f317e94ab62af857b0aee15d45558aad09b617dc2798503219a16ba58ec7b70c0a157c8bc85b70b6a171c1ff83fd163a1c3c30283ff261e07940b685ef23860624387857b113a227c45390b5000e16440cf93190bf24ab298cca2309b615dc631530f82da17bc39b87630dc2492a58ec5ef02da4c3c625912303b22c72987c57b0bf21c2c393889d113e1e8c85a819b255a1642986c73d0ec931ae0dd904c988f1c3c2f7816d2495171e1ff85c710de0ff48e18c468b8f230c1ff85c7189e2abc1fe8c470f6e4c3c635930d18da4c5e24887430f064c562da8602a61b1c3c9869187091e2c9a987d1790b6e44f498845c787fe0ff46238c65116a171a632c70f0f7d171e1ff8aaf07fa311c3db88c303121c3c5ec91c318da22742e3930f08864adc63545c78b8e17242f9860510ca317c2b884f318c94c3e9878c5f03ca287c989c5770c094c460ec8b26a61f15ac461885317b231b40f28a1f101631ac8bc87370c0a16d42ba878118ca1a6492e480b8e661a3c3ac47b7a5a20ffc1fe878f0f221bfc3db8c4718da4b54987880b189d4c3e1ff878f25a21e4437f87b718da31ac1fe8c4725aa131c8b3930d8e5a461c3b79235164e120463281ad1822400e08381d28f6f1e443c783ff07fa1edc5528c4916ba312a3dbc7910f1e132c26383ff07fa1c3c98687b7261e17b4372872d0e46227444f8b63100a1db43a98b5d0d1e48d436086c315562ab42b89002a61f0ffc387930d18a22ac40b681d903ca2ca451081ad03a603d407b8c130d7a319c772c4810d4e3b923dbc70f261a2f64461886f0e461b943db8ab0a61b31bc5768ab296d306345b4530b8a2e17a2984c38908ea10f480c47d38fa607225b4c47516d14c1e2ed88b8a60b1ba45344113822615d408453038e1e4b12980c29b05420cac97fc7410f114bf687387aa99271c3c3858c92a5f716dc30152bf8dce4afa97ad2f525fa4bec7c582c71c354bf615382bd0576387a97dc2af056238ba97ad2f51e2a380c15a8f06a5eb4bd470082c11e154be615382bf05763eaa97bc2af05663f9a97ac2ab0552381a979d2e50cd24bc63128700a5df3fac71b82b51f2d4bb602892eb8c9a088a84bc6a520c929a653485948cb703e40a845958af6425c2ca865b0016067a32dc4ff10ca227439246598cb619642e152e98ad61fba973c64d0e014b963228768a24f0abc15d8f9888bb0814893845ca5c71c2c3878a2ca5c31ba42f5924aa59f4b3c59452df89b61642332c9ff0cc94b760ef8a42a5b71ba451052d98dce4b5e39691eb0edd4b56385870f19214b4e385924aa5a30ffc0be52cf83be2882966c7e1116a1d6a965c48d21554b261ba82e0a58f0a5431a52bda57a31aa962c6e50bda492a961c47716d10f0e21e83c2a583478c8c18bd8a57f463c8c552bd991e335c65592bb831244de3878bd908ee0e2489b88c2918f1c3c57647b78bde15ec6248c6f03121c3c5ec816d0bf2060e46088c3118e1edc85a87c10b2213fc0cf417d8306004c0be52b98dca1c8a8abc0d722ad4ade39b8764a56b004404152b38d4a1dca958c3530d4a1b3a957c09f0055221e04f8886a55b13fc43252ab8d020c9414f47d38fa6151a954c73508f61dba953c86f23c54a9604c829ea547012427752a189ae17a294fc64d0df54a762d98554847308e4015529b88f648aa94cc36300ea09426cdc1ad1b354a5e0268222a52b126c3c151398e6644e2949c39525231d0c214528f801e0902357c6af0d5618d2946c1ab01fa073a945c0d7039d4a2628190cf0e414a1e27d85c2a50b05c477152838dd229a48d15281909a231a93fca690b1d49f6399886aa4f71bfc93cc6eb02e249de2298ee0a4eb1edc45352738c8a4284938c6250df9207620a881d117549be36c86fca4db0254065526b8e861e22934c86f2392440a920c68f2482147a933c32b2181499602784e8a4c7179429b5261809e497e32584eca4bb13cc878525b83ae040607d81010055496691e8766a4af151c09086ce8dbf)))) (q (q (ReplayFast.packedGroup 6 0x4ece031823a96e71a943518b72a28345045b753b1a5fa02c29d7c1c701c94eb602d93a4a757198411f53a985fe024c14353a7822a03325b7c05d060e4e92577cb6f16f211f457753a58caa08b29d1cb4703b62b5a9d0c9dd03b2271a9cfc09f0d7d4e765d1844317214e6e330910ca73336c46ed86c31bb14e5e03780690aad4e56195829e98d7126463553938d521dc24d3c9a9134e00aa9c8c6db074d4a563168c69252a1ada9c7c0611c394e36323804909d94a6e39a929aa717065424a81d4a7131a8c67d871324994e1e7178f1505963f9a9c2c29d054602641705383809247e29c0c2d3009a034a391c70b0e454dfe189829ea6fb0dac266537b8c961da29bcc64d07a61c029bbc68125493c267848f331c8a0af47f24f099e1238cc15d8e0e9e130b1c1608f1c9c7738f47058dfa9c3b01140434e059c0a38ec7cd82c71c3938ee15782b11c7538167848f25056a38129b3d37726ce387c1598e06a6cf0ae49b353779c8e3cd41588faaa6eb4dd415a82c71e214dd671482af1c214dce17c8284a6e30ae4820536f827605242ab536d801e006c0bd4e21a6da38847da82b51ca1388615b82cd1c414db68188fa3057238fa78bcf1726da3cfc1618f2ca6db0aec15f90309e2f3c5c7f882c91fbd4dae2b885fea6d3193410e536785963c2a9b2c04d04354d8e2ca8404a6c3104c71f535f81f610129aec01501952dae5b585b522f14d6e189868105394d66135821aa6af025c99c80caa6ab012c0c053538be602bc0e153518b8a180a3a3c1ad085210943a381d2a3ff1c2c8ff534d820603f40155335809e025406652cb8132033290ec0510b45352602880550b3931a6313862d0d75318e31080150c6605e437e8dd098c3195c3348c498c361aea5e9cbd30d221a3c5e64bd398c21a4c5e949758ba215023d1c1fb03f210944b440fb87fe16542e286030f1e03ec55983ff0b2a17148bc80fb1562165486c83ff0b8a45e4301878f01f60ff43d189750ae215d44e08aab0d1e17c4396859521b20ffc2e291790c061e3c07d83fd0f4625d42b8855f1892227c42388050ea61b842cd84d921e614a405380ad25922a02624c7130e4d25d686c855f12e931162f8934c92eb1c4c393889d235a2d8c4ba8c670d4613cc90e4c158baa15024bad23515591e8e6248c4b0e161e8c4bc8c448f47171486c855f0aea285403b87270f4622940b390cd0b3a136428440fb8b2a1714301878f22f20ffc1fe80fb1892312c0f2897492f31c2c6a449758e16436450a85751a92311207dc1e501f525be0ea85e50b7e157207dc9750b2a1714301878f098e43642af83ff01f6288c4bc897703b244ec2ba8b2b18c631a499a84f30d1e143460a86a7242d03ee1ff85950b8a25d43878603098e25bc0ec89d7263a4d3c37092c1268a285c35292cb01f6281a4b7c9750e5a0ffc2ca85c521b21c3c30184c70aea35244b789710e4e076444e8b2516c64cd43b78481181d35268b3923492eb16542e286030f1e131c8bc90d907fe0ff44ba8973192631bc0c481d903ca17e45948a21266a15d460986bd18ce120435284f31a92482a9a6c72d0d1e171486c855f0a1a48d44608847100a147c9288752a5031434351852525021db28a4c5c526961b6c705934c81f716542e286030996131c8bc83ff07fa4c7489e81ad22924d3c0c981d3084a10a407d81f9110e49bc30f864b0c9a19149a852cb8b2a171430184cb098e45e41ff83fd263a44f40d6819325964524212842903f20a4c9a7926f0c32187c108864b0c8a090c9a8c02b0b3a011413e534f8b8a4d262cd93491ba145262e29148a5970a3496584250e8a0e9a8a4d14926954d3637e864b0b394d2e6e8859b02be4d260298178a68f0a3416c53458e5a1c8e39191830ed94cd699a91eca687182c1215341a1464d040eb90b70bca13dc2ab53418b7e064c2ab933f8a2a00aa99ec6d307254cee3118668a66b0dec24c9319266a16dc99cc04b009e16728f6d31d23d94cde1198334a3db47b433fd31d03aa074c0c9867ea66b4c7498c80f50326074c0a681ab00fe00aa999c07f00fa00aa998c7330ead4cbe04a810ca65b18741d2532b891e1332994c5e30a654c9e0d681d2a64b13dc0798556a647004c1d353218c561c0298fc10715c14c760d4818f03a14c3e38983dea40706a49014811834e10f43998810a5e7123c0e952d1831e44f2961c72321ba1d7293ac28d05b948562868544a26f05c47704ed1851a10926f1c73d0851364e36e83a699fb064c90a4cfb8ad614342798d9298d703d40e94427884e20644608bd890230e2423a881116d130fe6358ef6963b15d4302485b875e3b422e3c78f24e916562e383fd187e33f42ca8abd0312216c37086e715ce44ac564913715d21cdc3b1485b987e0ff42ca8abd03121c3c1ff85c719fa33ec30185b70e4a22748c28de310b6298c95b8ae9163a1c3c24183df07624bcc826485ba4ea44f442d4de38dfe2c7267dcc3f07fa4b442e38cfd0b2a378c55e81890e1e33ea6f1c5f90bf62ba493a8a6299f718142af8725113a1e8c03b89cd0aea2b842798cfb10c916561fe83ff25a2171c61f8cfd0dd205bc2ca8de325861c1c2d4870f261e1cdc5b58605098a126c2af876325e62a5476483530f86270c2bb8ab8a61f1bfc77f52c387fa30fc2e38cfd0dd205bc2ca8de324ea) (ReplayFast.packedGroup 6 0x18c437e54578c4e18c438f9456a9bf187c313866898db1b9463654038c4e135431684d72805537604a94da8a43175429054db80be042292ac05524a9536603d8ddea9af4dec27348bd8e161cd423e88bca9ab0f44a69c0510441534638592b2a99f025408454cd8c3618743a454cb82be0ea2a64c70b1179002e00594b6a98f43cc9fd54c5847608f4036860aa98747e493993faa983071c2a154bfa0a2404415d8f58a97b17146e894bba412506aa5cc69306be02b471a54b7830e067aa5ac0a50545418683081c71d4114a60fa81f905ad148e29185cb0a5152ce3c692b6a62f1e3c98b54b186a6253aa0ad415116d52be0af8428a95b077c4fa54ab8c8a49c433554a98e9e421aa53c61b0c561bf29f3d3e708fa120c51254a580be0202a51c78f2943125c1974b8f8e1e1c2c5c7549f8c9a0b549ec549da1c602642f487410541526e36d947ca93350d48c5512f8bf644baa4bc099019d5256149842aa927193411052d98e164b62953d2a7116952467d88f9905763c4aa47c4f70ab952360ab8392a91703e42ac5489851a0cdaa43c105005542a624890a8a90b085c170548388fa47fa11cc33d04720ceaa40c491245d51fe0318084a8fb193437e547b884a0f9c19b50d58e86435421553218c364c82a3cc49b16d551de1408416a8eb19343b354738dc21d9aa38c6e7286a5182417c35108c61a9c26186cf111e20baa37c6e524f951b6374927ca8d711243738756a8d31a9c90a88570d994856353921486b70d841ad808aa8cf46d4393546586c20d7404554638e3a13d486554618dce1a3c3aa510b895a442a8bdc78b22f5517e39090dd0ea5517628684f3287d156e30085b30ab5516e78f92f71f25408e387870b19013ed67da86e70dca31627dacc5b0dd232fa740ce8f1cea0abc7404f9f9f3e3ed4811841120613e7ea2d8fab081a3e7aa2dc413081e407aa2cc2a10c36088aa2bc4d50b0a170aa2ac0bd018600aaa29d00b210a0ab47e44e379c6e16346fb51178c36445aa28cfe11e320b247fc544f9fc23fac2c68ec489df191c277544d80be010c042491f923e248c015544b920e2414015519f8e16467a1cbc3970a055126351877322fa485293ec5eb09b627964f28728a25f069c93e4b698e1e44bc5b4544781fe42c249fc93f128200aaa20c6030b6a5102a22c4a5213d510e97d81d4a8831cdc2588782a87b15aca1e543f8e161cd43519246a87b17ac26d8727113e229485a90cd0b220674284543b88660d7426154398d1e50de2b5850d09e6485a970c16f25c150d645a886f0e5150ce0ea94318b6e1802a17c46708c22b028ebc19523ad50b62d98600a8571a8c2b186cca85317e45b188650ba6474aa13c5750c0216cc2db85570bca073aa12c5eb25bd508e31481f703f218bc35b8336a8430dc4078807d02994d163859344901717c44055301813e4c029e6c14b2799507e38990c8a83b063c0e752f7854e4bda949c4a3252505662c0815890f71cb443d537f8d024dfa9c0c09927014d660239358950f06545434d9b8942366a103c1ed040d21f60fc887c90ef00ec43b541b8b8a1672976c3d725d9506639a846723a50e6e1cd90daa82f1a8c60a8770a67f156c2ac84f7267d505644786d08aa31b9493f40a18bd202842a8541380ca13ea451c50d0be2228aa08c1ad27e54a060d681cea3bb10dc4054f0380f64fba4d6c79126a125564a989550d2626aa3f8c6eb0fe2164a4a9c68f0d22254a4d3c563250125e64bc93fc934b134c26b91dc92f33d9c4d3878f280a503ca068f03135a25e44d24f038d1e3c0a9fdc5c50b353c0e313862d0d6e187c33493fb1e061a8c841540589ae18b426a86270aea50142ab540f89a6135c2bb8532a81b076449349a789a618c4313861f26a24c4c37d8669134e26cc8dc89aa934f005c0148025003e502c4d386e52119502e3479086a81327fc3aa5407a0ee3ff43619078a80b03e435c8554a8071ae42ae540184d6087a94ac5e70ec93d9e3c891790b6a18149fe8575252a3d9c30f85c50c620fe43808768a52b189c39b92950f013d9e3c891790c4e4ff430285751e06171431686b71ece16540ec88fa9ecf187c3138669002e007c1228087003e189c1228241002e187c7b3837906e6087c9ff89678d4e1a8c4b353ff9bb63dfc1248f509ecf007c313824504824fec3518f66a7fb07640ef88cca7f707644974f679bb63dfc12590089e07076448d48759ece21d4781824d1b394fe60fe936705924dd220ec41d0bd119be337808700f635fa9fbc49309994fd69c282d8a7e71cf42f44f679b623c741248f66a7e309b49ed43a181320e829f7c565236e20fe41f86d081db03b428a8556a7db13cc0b687c2a41b15b4906475d815202ac58547558eaa17343ae5395813e1a049ca43e18e1e06248e1889d230a0f829f5c4ed0a654fa600c80caa7cf28dc23a8a2ca7cb051c06553e383f20a84316802aa7c3005406953df8c36087a9eec09905354f6e32493d9809a087a9ebc3ed27ab197411e53d38c9209cc9e8c047043d4efe13393bea79f078452953cd84f20e129e5c1d912814f2601c808f27634ec410553c78cba090211cc28f04714f160ec8ad6a787136c5a153c193c6119451b53bf8cba018c12053bda39246da9ddc6a318754ee6330823c904b1e5441253b780d208ea9dac063047d)) (q (ReplayFast.packedGroup 6 0x1a1414f55bb8d463272a26c019054551069b18402a42b1e2ca2047178ac6485236fc7170dbd507609c944c835306a4a0e54b58d0a52d292bc56924ad4d5e2c1935698c7009c63147c38aca1f0a42ed57510b94fb62b193eca3bb17c48ee46878a221a1a130c261070556e6359855cab6f129c935544789ea511aadac2c51c0d56ce03b89f0ab634bb43b355af851a0db416e55ad8e5a1d62ad5c6b50ae5505e3b985a9282d56a63488758ab4f16dc1fb52a18b0a4a82ad2c2b51f31568e8288faf055a3faaad0c61f0c621c022b9c0f90ae620de28785588b3314ec29b8599249d1eee3dd8836aacf1ccc348956689cb13942ce5487811216f6338887481ff03fca4340718b7a01c2acfc35324195676348959b86be1b4224bc71b092e1e1aacccdcf1e9209247bd484d8aca2132453c8a71181565e1a6894ea68f0db49a3559589ea170a926c6a3249a43c2ac9cc570876325aac8c7352991451689a91450055563e21f8708aafb1a8c568556da6da3872a39c16d0b25426e053957c8e63005401381788e431cac43794730e41001e0ec81e109be001c0c3909b262615dc89d878b21b216cc56b8ad30e1615ec3988ab72b2255b2398c1870bf6120c8e195712992227427985d90fa207243988ad0a13707840c385fb159e426c56b870b2b162b442ba90d9287a2b4aac5c56b19f61a8c28684f310a6491c2e98866a96f43cc2d1509b83c22b3c26f87370f164d44ac78ad2909b0d2442648a79032105a003c1e1296e2aa453981872b162b5c3858727113a229c8d680072b262b3c2bb90d900f6426c569559383c251b456990d90aea33ec568558b83c252dc55484df2b26562c5675593a8da4864569559182de4c12a5bc1e109be17ec53981870ce201ecac8878b15ae1c2c393889d114e2d8c00394b702ce167c569857b287a482c56784f109e62b44a9790c70d3203e43b98485153156469a8931329b22b4c567894d237147f602881808f8b15d48fe42058c7a08123b0c7c521421d82ac7d27d2b1b1b843b0467580a619d211ac23500e1562e3c59312ab1316cc2ab558788ca11c4566554f818e553aac2c0510435560e27985652a5556060fd81f707ed55fe1b6814caafb05340a980d70abe150a5b4c6e916d155161ca9544a2f745b42da917aaaf7085c16b557984964eb2abbcab302de2ba2abac1fb03f21092a73c6f70ecd517e28192aba19e1c9a949c5750c0122c645888c0a35f13cc2b08504a33b43348db4911867601a4120490d831a11fc8ce484d89e6038c413c6a72a551f4e0cf91af236d1cc606b90c689bf078426f81d915a91c36025817a89bf076426f44fd8aca13cc07187d289bf061c0f085fb109a4c4c3c9945f081644ec2e28ad30dca17b42bd890d122216dc2da857713ca1ca426c84df113e42d4402923f155255d43a987550e621cbc27e920b2ae21c3455b887f2526209c152845689fb13f427994e72aba2b42949c4a325260e5493581b107ee4aac21255758d2214ec0638708a8bf44ec2e28ad30aee2b0c37285ed0af6279439484d9113a44bc2858532909b07844268ad30dca49f456752178e5a1c2ca2f484d83c2061c2fd90d929ee157c2ba8acf15a217c4347850d09e6213490b86990d4e2a643f284d927f61b843a985d30e5655c4a818ab6aae708341bb82e0aae31c3c905556f841a4d1aab6c3fb155155ae23c8c328fa711e435387d28e0b13cc382556989ca14d2aa1c4512a85559e22087588fe317b43f852df8ad64b7aab2c04902a5558e3689561a3661ca2a8dd51b0e4d49062f89240aabf1efc45a555d8d3254baaadc4f7218d556657384db15b9555e2d990c6aaab15dc86c53df809a026416993df053d554e3728da4aaa31be427185a2aa9f143c2b98536aa9b0d8453c554b89b22792aa4c4a71da1551e321820aaa8b127c76855438d221d52aa0d339019953f628f94fd0ea549762b0925caa7f36dca815119a23221ca5b2c5ed16c921b62b286ce81bf037c436553d818e14eaa9dc4f32a7315ec90555378dfe415aa9ac5ed1b4954ce338902eaa63214c2a3552f8ae250b4903552d8ae21802223c447159554ae36788570a8d54a613b8670aa4f1ad4a8151638b3a458c6e855258be21d642ea851eaa47154c2e1552190de49442d48726aa374374405458f89b617ac2c7485faa3617a2290c85910be2d8c42585210edd547e38d84a324d5547637a86f10c6946c62b591b0a207163c42f90b5219a227c881551b8e86435421595198d0a145aa8bc86f0e4154568e485028b5b21bc2d6551391161b42a88d4fd0a4d2136279850d0ad622bc45c88b7235a2134421888f0a8614948db86d101ae029c039834102990fa61f485c2aa1f17146e8550d84ea1022a85c21905b131b63738c6ca487211c4029242aa13136429152df8bd64b7c3e190b50b52227c39355078b8a4ce4a5e550584ee1022928c86f23921ca49288502aa071c6c2568788aa031a4c29245a58b4a21a2929c5e724a553fe2ba9324a9fb1364a7dc6e127f553e62ba90d88fe305bc3f842a7854e3ceaa7bc79326a153d63968733193953ce3728756a9e308cc13e54ef8de63742a76c6f30ecd53ae2b586cea9d3158c0719214a9cf1ca48d986c8a9cb14348d6886b0b4a43c2a71c6210c661bf2938c04d292544e630c9270903b207489c54e18c3e) (q (ReplayFast.packedGroup 6 0x2252a69c64d29a558365388a7d14d612142408a510fb629bab01d603088629f423d8a6aac072ee423d8b76abff06b43a184a90855002632a867b05fa002286bd10921c2435c3078878aba31c2c3b94d69806a35a2ad4d0551f620bf47b9558f8962041c3c485e30bce15742df81d6a9a30404193931c960f01a4191823a83071c2c2fc8a53135a2c3c2bd85ef02da49dc58183f9160a062492586e10f2244ac583818317b152a637b920d8f221da28d0c569233d46269d8920ca19f07ec0fc842e904f161c1d4481d88ea207240dd0cf2341173e06e88268b5b1b0c3aa44158e661b9c22483890e1e10542e792be882b1c3c20a91890b5a206aa4ad4650e120d641af89eca41b483459453b18dce1ba45aa52fb823e04646b252f79c664b6e0948db0a41b1b9459351cd811e0464165863d27612f0e5e181c89bcf07dc0fc83389ae735cc0948de68a9319f42a4851697871b9496d4bbb8ade3ff24fbcbbb17864c4c4fb4bc3977647345e2920d178655544fb520d8dca17b4394889f216a51cc53f51cd8f2257425ddcbbb13ed451e8249069a13240fa7a1cf4325f24bdc7c54f439e2a3cd41568f0a949b03dc9c549ff8dca47dc4ff8b64949706ac0e74a47a952423251ec26d228d28a62488b6a943f00ac89a9494941f283c7a5863b1e85283e321863d20d127c635185690e5a483444489dfa35a2d8c4e6d0f10b521db20e4c9df149657fc51e89cd148e122c5148491149a1234507845f143e072444e91e30dc244aa4efc9cd2bfe28f45238491149a122c5148189091e277c2468a0f1b16230c409889b13e1291e50f89cd2b1e277c0d692fb03a128ce2fa84552b51287e5198a1f149527c62ca89f0946757fc3c88a3c943f57fc51e878f149a1cb450f8a290e1e273439394c9113a120c2408b6313be283c91a81ad2006291a50fc9cd2b1e1f6c4ef49cd943e230c43789cd239a293250fc9cd149a28ccaff8a3d29a2287a4e6d5ff147a27342e381d913bd571e2ca8670a9a32f641fc8a28943f287cac789de943f57fc51e85c7149a273450f95ff147a05f48ed816b14961e442ca8ed522ef02246c047d1834a10fca3b41c996c653448c295ff147a1c2c8e992a90ee617643958a330fa228a40e489df091e06b48bb84288fa357fc51e848b07f2580a0e4d1850fa20634ae3830703915346aff8a3d0f1a5344526522b8e5a48aa856c1ad2159582e8df96098bce2a1a427c84f0c6942b625290acac0f02843c4560586a2253a8a0c3fb2281580e4e68a1f02fa05ac773560180de08faaffc1e713990b6e13f82da903b1ccc1c4843d103957f62528428ab67414c79d82b31f611e763ce87f6ab1f07644e653a9813243aa9bac8bf29794d9e06080c90055481623d9590a283481438d939b07ed44b614f848d0541443621a958e9e5744b443c43338efa0ccc35e4eed864619748864ed580f656ca758c64709d93a9633c93a89c2f16dc1f8824090670b244194e0781220a2633c828884830354120806d0b8537de2468ed09be745041044df19be2381c0dc81bb1c2e091c7174df19be637c40de8ea69be737cc0de8ec5048e3aca6f9cdf7048e37ca1e0cea507823bb41de83af1da9381e0dc81bb1c0d3a967528eb11e720ee47924eb187620efc7954ea59d4a3a9c1d98eb09ddb0f0476783b71dc10f061e083bb076a4082700d36726ea0b3415b8e008f77010401e8eec82e71eec0b955fb8c820f0401e8208845b024c8af80e70f6a1fda004c22d00120a1a801c49920054e4e8be9392abf312049c455f7893a2daa2a2cb63235a1a8c2a281c7282d57d64608805101551a6347835128d157ce02f932e8b4f041c8eb41b78d1e14342fa86a30e5a17e42798cfb248e21442d38847100a21a429281b70eb151262b19448abe30acc34447bb8f761382af7c3e5074557b60128017019d0f3e1e78e0aabd72e045c1918d16fd57a65d58ba9231a2eb2af3c15d036544de3759136abcb027c16e55e385b21d9c853873b054557860318242abbf0b7410d4c4b8e161c3c62555dda3ee576e45a886f257157663248220abaf027c14d55d58b12160c0c055d38db60e92a69c3d729a546668cc950e9c07017c041801102190af615e8e0290bf12a40d6874310bd574638481e714fd573e34182a08a8b46b45b18544ab9b1e3c9a855b58aaa156427b8108a70f0f4ca4940b5811e02d2708c05d05de08b215ece11270e0aec15e8e46a70f384471a82c7270d384616482cb057e38ba701ce112b6a380c1669386ab6b0b0cada4e119e3e38441608f34ab97182c94355c9891a127c20147638e6e1e2c3b155c78e260f8aae2c6830539570e0ae8178ab8311bc95955bf8e1e24329afd35f0805481638d87888a8b151c2a285a92409509e07b94269eef12041138f76a4a31d0c3c043018cf60c04142524d8026003c1d3862504810a0e0498282a38f0adc4384bc182e2113c6fc4bbf83d61c224fbc9f703ca29fa5ddd1c7178e1c2c5df8bbb178215d486c943d17852eee2b5870b0bf25174279958b177649340c2818708be427c58051c7977e49445e2878b22da1cdc9a885b50c0a2f0c3c0855f0aea136c34c8bc124ba13cc8e35251977e17c434795bf178643649a885c50abe15d43c78bc10e1213cc28687e509b249449fd888d116a1b8436884c10ea956fea378bbeab7b) (ReplayFast.packedGroup 6 0x17dc2d74be9a84e123c24a8499093a117c5f58c171842306c39a86a317d21dc25f5cbeb0932127422f8bf70e1e2bb46008c411807131c9a84c0188be2fe639694c897ef2a8c389916724212fae24c849d17d6310ca1391790f2230f42e29313188230dc9f68aa28b5f1584279857b0bd6136c3cc88650b5e211c41d885521352fae247849509322fac60b8c290e2645e43c885c52626309ca1e8c2497d7509c39a84950932117c8e98be9918623144378855098e4c4c5f38cfb238630625f3d1c318352f960f7865510fd2f6e9968220978b03d48f88c6b26320dcc5e285e1035616dc2e082410c461984150833a978b03d48f88c6b06e60cd419e81ab227d2d6e44e91c2961f31944614b0d837a06ec6fd480fa06e06f472a44f1950613c43ed847b150917ee23b8481150a47c453f44f19506581c53f418d8d46277a0c1ca03031a060c278880f161e509c2fd93130f221c245458a910d4611ac5ef45fb901e2c3c3879427161a1e443848727113a2d8c5ad89f70bf657042b28c0296b747c4545856516b52c364078b0f284e180c30285b70abe2c344fb91f116b72a2c5428a9128ba2a22586c55f0bf61c2489e8b0d240a2a42587d427242a1e2c2e389f726261c2454488571515203e4078b0b8f164ada407d4271616203c2e285b703ce1c243c89319262627dc586920517892c365f38beb2bf22f92407c6010abe45e4407870922da1c3c89d8b0d08d61c9c44e94c9235a2d8c39a8c1517cd2c363848beb18065874230910d0e4e13cc2f988570a1a227444f88a5115227dc8d68847219a20c41b8925d236e130c361807316b517ee5888c0310ae5872278c183031a280c27885fb16173004580d1790b6e44f23e2c4a922f517ee60085c703ca27f45b38a0489e3280c27887912b961c22278c18326a21c3c2788a8d287a2a22278c9bd0c0a157c9a8870f0ae22a34545818900ee15ec5fa4183830613c4b16870889e306340c18a030f22171c5f0870b26a22f745f49313287a2f6a0c6c183031a590c582418d94063e1c27880070f222c749a893130e1e06342fd87c517ee2fe42798c048f8b0764a1e8a8c89e31c3c27887090f221f12278c70f09e22c4c3c587c5a6a24c4c587943d161513c60c4870f0e4e22745b191ad08d62f7c60a95c128521a645868b0109e21f127c3cf8714a607944ea4f8783be59125f4c9fb03ca2a0a0c1ca0303062fa46e5878b0e6e46fc7c381e10e111d8639b87609f0f1c240f38a5297d32a446008a910f2258f458e935126262f166018c0727da2ff20c1ca03178a3e1c5f493050e1207640c1530583ce2fa260ac4f30aca1a8c60a8bec9f0f2fa4b038f8718021c2c8bc83f90b8a27e494181c89f0f07945f4cbe92c0e26f403b81eb0e121e441fc93510f8e05f46c083fd01112fa652981e10e121e449a883f917d13026a9088529803079c3844bc5978a27dc2378bfb8d4a2f7a5e2ca03178a1c241fc8a030e121e449a88be98f8e060c0c381d915022a343859304978b27dc3528bc517d21e4424a9442978b27dc5e2855f0d4a18143c88be98e1211bc5efc70b22ce57425e2c9f70d4a1dac3ed95d716221c243c884950c0a58448328fd305ce0be480a8f872296422a588c46f2c092a3e2f2853294072fec5ef962316221f6c5f48a8f03ce07943848a032716171c526960701ae30246008bc50e6a486e279847b0aca486a5fdcbfb2c5130162bd957097f706243878bfb140607945474bfba84e30042fb84f317f654e46024bfba84e30042fb955517f6562c60485c72c4d53ae8b38bec90af13cc2b083510d4e53ac42b90f0a82f2d8c8d686a30ad2505ab27c31f070159362b1868f0e5a56b435189df115d592e396870b0ac6143491a86a30b4a491a983d307101516962d288c0ac4b041c8f75101809644040bd509ba35e01cc84d47c78f8e5892b24c86510b2163ab23cd4925d559160ec89bcac87076454155cb83d626f2951c64b2545444688895ca872f136c2b084f3072d59060ec8b0ea4670c44aeb43cf8db60f3a44dc189113501160229232ac5358a4547563f9ec63a0c17d8f8aac7b2a440f28a04ac4b5894540563b847a4ee438c90f8ac7308f49db823b0c4e003c33f41b3804a00a40d992a0ac6f1c3c9415635a62658ce0f281c88fdf01ec0b687eea5d301ec0b692e8ac5f077c0e447c782d658ba0cfc7c7033d58c60f28a90ac5f05b45e8562d83ce2a0ab15d351288158a60ec8b10aa231aa4a8856278e12079c547562582de05ac546562383b22a3aadad3510b2902760e6809d2b6a043ab10c53123f1587e0a4853101a1500618c93aa8f3f05241c24401812a100236ac04728010ee62c6803f02ae1b541dc879eac3b079c56f561ba86a47daa3bc43328ed5446a889424a43b015490e5619950e179c91c560781ea475a859ccfd0b85426e279850d213642ca2b3c4f30ace151a90dc6a924354b5e372870b25ad35563618d548b2305b42c847d188f61f42a88c859235a49725f1c0f523da4ce445f814c909745bc25487430b82581c0e947cb97c61d62211c7cb0f9e212c45d87590eaa1754a8844218842108aa39c5ef28e5585e021808300320332b0ac7910c091f363e681c2ac271ad43c245ab8b56141299ac531266958462a686bcac1f583c23c847b15fd583e5798485173522563268425079a))))) (q (q (q (ReplayFast.packedGroup 6 0x8064bc81b38366005c0148547121608048d7898502f6495c0d98547121608043c885848403151c0d9820111f6262c48589870cde2d744c2466f8366151c337820111f6262c26993fb0dc226d247dc90b0b8e16160f389828a8f08043ed866f040206b42c288fb1236171c97980d71282250c2a3892e928726a42a3c6a30a8d250647681e5124d24ee3729344923723ec48d894891f7246c337820112fe17042db81ad0b0a44ec8f88c691ba6259c47d899b2872263a47dd1f1002e00a449d817b2882007c313824329be0ffc4a088fb120e24041138f7e9283537c77981bb2091246e10081ad0b0a268c25c866f09a6005c31686310052189c30f840312961bec35b879302f6250c48d86a32126250483a49a3840206b490a497f840245bc10081ad0b0a515c2e2897f227a427c4cd89971346117c96b454789e62fbc46288550aca151a4bfc20128ae17140d685850cde511484f845f12fe117c25c8943002e00a4012801f25ae079c48f497f8bee26cc4bf8965192626dc2bd81890d5213cc43388c32ba1305642988c318292196387818910c94c162cd83d70b39395615e808a927744f42db84d31276168472a84d30b3539561ea859c8b43134c00b802902f253842d049439caa268a4a0c58d1df924de6e989338b8245ba100c201116324dc0f388f6840322c449e8201235e2502100c8b1127a134c9fd941b0c62187c3a58200916323dc49988b1128124ce2c588f7002e00a43c8817b24ad22c60d989330cde4c5c4a1872d116248d22d4c6a321e216a4914458589ae16149f952a18d461dca070c8892855037e07080dea42b1d0c95051eb889a56b28ecc58d1db93e1e0d692f29a331cd491349a983ca23ca0d9c1b30cde005c0148025003e3e1c4d4891f235e573449384d327f61b8449789b58e1647ac91a49a98cde06cc7c380170c5a00a431389a91a321adc49189b302f626d43c886a31dfa44ce0dd90549247134c00b8029124534664d481b30816171c68c93ca935319bc0d98f871352171cae681d9127926a60d284d313524fec370961a935317d42fb89b52c9626a40f2940f03913e1e2c586310c3e48543a586fb0dca1ccc0d9866f1a623e1c3c791d89f0f3e1c8998916a42b005c2c5802902f606cc3379215260a05b498394df0aca4fb4777857713554c1e0f288eca60b005c2c5802902f606cc3c89257a9be05b477b5215924e1e447c3891709a6537c8dc4f87802e007ca6f856520fa15dc7c388cca3b324bc35187229a3357dc68c510d84e25352173c6e523b106ce173866f09a6005c014910d0366248ea0d93fb07aa05e20d9c1b303ce249c491920b8dca50d4a9a41b3a9be102c2fb80170052009400f87370f1606cc8df920b289613cc6ab9211831255c2905c78b086a41328d7c4d3002e00a4a0d93fb22f71bdc0bc513f8e6617dc2869306a21b0b9c8cd8e549f0f020c7afc0771bbd39560f3892e9a8b118ca3b4c658ac21434279925d1a8a150a4bdc6e52bb90b9e173894998ca239a173c2e71f0e39544a4866f1ebe25ec2b291c3213722948668fdd80f646da7c3c66f13460b9c4a480170c5a189c30f801f0cd61adc351808700f6376a7afc62d0c4e581c35d96189aa71b944cb4d45860e0bdc1818f5e9a6305b44ff42e798ca239c1738e549a331cdc0d942e785ce25ec0c4870f081600a431883ab0cde17dc316802529be13cc68c82a31f0e482c6a28d31081a34f268cc66f18ca239c173897b09e6537c0c485f71aa6257c07a83711f0e0cd411281890e1e482c1f08d19082635127c3c45f096256444d14d5392f61c3c337862d0c4e007c17182430d761a9c2fb94df1f8e3dfc6a984f30aca0bec433953085cf3194473840b0cde18b4012862729be3954b03895f05461aec3538fc705021c241bb900905ce0b9482f83ed1efd395600389369c03506c97693fa89fb069c27e4cdb99b62fd2632c1e5122530f6351873517da230c8e488c510aa30a6447856909e630a261bcfe908223f72610d3f91c0126c6221880a9327078c46647718e6a1a8c3b8491b83ce248a337c66f1236264a49dc73d1275246e0f3891a935f11243f84971a5721b9444f88052a6924ee0d692a08cdf19bc49d89b10e7a4a8448d81ad135d24ee48d874b0cde134c4b894e103b24fec49d897d8fb651024b8c66f12e225f43ed89af83b224ea4b8c4d312961c3c57689ae8cdf19bc4d8891b187a25f43878c3712e2134c57689af1297506c1ea93fa8cdf1e4401480170c4e187c00f891b18424d440bd85950cde252a61ecc3707f225c261bc6310c3e0eb461b89af187a26b437e4c3d89a64fea61bc0290c620eb41d483ad0b16568400b80290c3e1654110817f0781309624c810c9843134c0b3816d283626ba60fc0ab1cbd306665e86a718651b5616786d4980709bc9c34be98a6203325f3d5db0ea5127624c849d17ce2fa46128a1297cf300c6108be9092a126422f8c3714122f9c96b8c1e97cf15bc3c8860523fe01dc461886f239247048db8c190ae22f9a5f8cbf1142130de5b38c209853495c8db4c0398062fa424c81c903ca2a7a612c1e515453086247849917d2282c0f28a96833f067ca124bf797ee279a60dcdab182f04946ba4c059536136c54f4c0189e6136c28691af237a150a5fbc1e514d52fc60f28aa097d7484c3728bf08b5f) (ReplayFast.packedGroup 6 0x171c59452238e6e07645585125802602126aec5e7135f2a1c9af4465a24a179c543846503ce1dfe0f08a5688cb11942f38a87224911963bf872b08ca17d43738d5c88cb1dfc23287790e564d440f089af14c51196232877f08921cdc39f86e7206a1bf4322902e88cb11942f39125150e1dfc3a181e703c2296c25f81eb21b226e42af85771a42297a232c5e7224a2a1c3bf87370e8605f423286ff244511960f38464a4471124375816f1dc13dce2e2916288cb2b242328a629abb50d4a3547cd8bea06943e691f69a971b9c2fa94988eff079c3a18737088e1cfc565877f074a2afc230838920321de4b15477f8e6e1d0c6a584470e6e2a8439b87431596118c3958351098620ac40b8d5d206e12bc1f6877f14ca3dcc82a81a705fa105a6aec7370972179c3bc8d7714ca078c00389ce9a971cdc2f384ad03c235dc53244478862111a226c44d086e2a9a413c589104d348e2b8850f244647ca690c68f282a477268ec68f1511196e2ba865a9a37078c5294d17894a496a68ac17d2509344e13c867097ff2ffc3518c06929300dc0e381b91291344619395d69a1f0fec259422b85e208aa686c64709cd33fe1628d4099df33dc6ae858d1a953386122867099b32a0c548848314a525963be86bc8c2309649da422b8caa08aa0bfc61119fe25941e889651a26184467f817f07a634843a78d1c82ff184467f8965265a343c6898d1d0586177c1e987671406083469083c51a2233bc0dd932d1a1e344c0bf861119fe3474161874f1406160c1dc8d1724aa031c4e7836314f505fe4b28d130c2233fc2f085df0b0633849c58cd902fe0f141e98cef1a2210b469081c126ea160c2c68ac9081a348c2638d1499b34e2c2c1859519b225949968d0f1a263384160938b05ba34323fed33505e2092c3fe4d0da65a343c3088cff0116092c68d8d0d0c9219741fc928f043d4e2e9968d0f1a26338416089650c2233fc9c5800f042e011c109808b0e12336412584bb1a36343468a83ed278d4e2e2c1858902f6344c6708cef038217844b2861119fe177c2c183c507a634442168d2126ea16341dc8ac9086e2b4a4b2c5e10bbe161c2c48965085610b41f283a692cb2594670861119fe013468d8d1f84e257624b2d32d0c2233fc053896519b2011c13795de92cb029c2c3858907523444689932d0c2233fc4b28d0d1a3e095c9c582dd13154e2e9968d0f1a260b040538cef03820b745404d1f8c2233fc12b938a92cb344c2c38589075234443088cff0b0625941d993791a4125969968d0f0496346c3088cff0b0619249cf827112ca535468b8b7f1a3e34829cfc61119fe160c3de539b87ca10aa9c5c61119fe0ec41d98cef29a634829bac7bd1a2d05fe02385830b120f440bf511d8fba20e488e4611a65a18440fe82d8a66b0bc4abc46118c224cb6a948d1aa523132c3014d898b0e160c38049658b0e160c4b246118c22343a68fc58d19dd2f463728bd08c23346c68982bb1a46161c2c192911a1a091c045827b0b2a33643848033097634549968d1f05e255e43f187d70406362430883ad0c6e1c04690532d8efa4c1e3c992f38e96060a948cd13057617842ef82650116093466c93bf07da0f9c68a842b1a2212ec1d7840d0e120fe45e4460985de182292bd2571a160adc67f525785920abc68e50fd8b6217a27c9cb6f0fd21ed40734e358552391a70dce351f26386c15b8e2e9f270b3415c8f8a9c6b38d47c982b51fcd38de87994d30b35153eb0e8cb6813b155404e854e9c63186430d86b89b9b007c01281088a9f16e42a785e8983f136c65f49658c8a1c024b1c7a10d2d0a1633d82fd0509258611490fd10e1107e33d82fd275a43f4143441d883e10724afce371c6124060d6929091af06cc979890112c215c4302878f281e257c0f588d692034bcc0d984d3002e007c480916d0f1617143b0860512c615d426d88d7010601dc6e6490192ca1a3c30f85190366005c01286271202495c2ba88d7019a19a460f52f3a0ea235c0f28900a4af189c30f89610cd236628f5d1eb12be0d4c47351eb86a20d9446b4e178b82385a116c3030459473601c91cca3830254af247c38ad647022a8c5ed0aa118fe27987c28bd717d48f543b98c7e0ee21cbc5eb072d48ae2e29374a42b18f4af851af898e56d26b4c0731ad145f609e9334a1f304e4a6e4833877620ca86ac26527ad424ea0181b2a0eb50140d94c03808e300a7bfc2d527e1379e0529518934b0294ade434f934a06ca1a3c34f068e1c2211ccde704713d9e2fc958a98d317dca7249b7893e51ea4dac56328b926ce0d890d493531db48be85669347010c936474582da2aca36fc7450dbd264e021809927c9262e02883d1043512de259849d096d0cc6198939a930f18f46c449859ef63d241238ffc930703d4aeb497f8bd216ec0e8497983f20044012809f0cfd06aeaeb829b0356074a4b3c1e514f51826123812506ce2004873879b1b12182470849498232023c02e80b10f4f03943d787a692870cac9cf4941aaaa4faa47dc46f245519be1b4956e89bf1ad4ac742018aee50ca0d9c1b311f619bc10081dd03b6137c473491b8e16545a485c57b0bee13ccb24466f840219bc48948fb836619bc47d8f67122523ee0d98f6703b6001c473466f8366077425c8007132516162da90f88a8f4244839858d1df5)) (q (ReplayFast.packedGroup 6 0x44e49398d49048621d413e8b79175a2ecca8b8bb8a9cb1f6c1d6944092fb0eb486c897d29c9545e3539438a9cb43645668aa5195953861d690d92881537e0fc81fb091a1092a6ed41b0a622fcaa56c44d2959531e02695d897a31b9c5e844478892111a226c44d156210d4628522382d6488aa56cc4d18b6110c55454999bf23b7415c8ebca923393482982b91f61522e0a88043029d4c96992850f28e151ee2c19339229951de36b871ea8e3003c00c80d2a8b716cc2da8666a5f33eb417b8e7ca24f1cf42164f439e863ec41608e2c9e870aac1548e4c854f52447a182a71fd93d0e89382a91e453c4626a84d70aaa06ca783cf4325f23c1c15482c31e213c1e78f82b71e0d4be67a192f90592516aa35c27127b50e661cc910ea8570264a15545d81320a829f0cab915760e5c55e52ef813244b271ac485152538ae01193e09c534bbc7148e4b05563eba714c2c1055238aa70dce1b28ba38a41558e349c5351747d582c11c51517616182c5055a387aa2bc0210026034aa15c04301a53d861778f60a853160c2f45415849a40327dbc6a51f6d503e080867ea80b07945114c11982205b454952a98146073a453c735050211ec45392a8a8071e4498953f9a252591c2cd530b8042004c065516b8c9a4a5a6c9c04704351f9e30c87e697ef2f2cae1930a976b03f404546b18d621c64adb4b9783b22bf25c1cb1b03b22a822c2c5850c052dfe39f86d70f112bee57f8afd231a2bea5b6d35103012bc62128d930855259e4b389f295df2eb43478bb891a70144a65861d0441203e57881d914d903f62659351101e03f41b5837906ea510446a8aef0dfe2db45bf8b83176e2ee43759057087a234c3ed8b9a96ff11ec2428b7f176a2bec3ed8b96976b1b945ba4b7f95fa1f6c5cc4b758d4a4d125b6cb6d16f22ddc5ba816f23192bbe57784cb0ec92bbe26580fd06ea0dac4079351288223542f38d7d16fe1cf4b078aee96ff2fdcb07840b2c1a45ac5bf8bb723b62ed25fbcbf714d545ae8b581d915fd45ae242870b15da2bf25fbcb7916ee2d745ba48d588ca528a407c37506f20dac26584c5101e274a469d4ad15fd203e2e394430c0a58445fb909727e5040e0f289f481fb0de41ba89d307f20dd49fc8b8f06f20dac26584c517ee03f40f28a6f14fa459ca0f40fda63a234c46a89f5137627a43528481101e419481b86bd0376510c07e810322d63b9a9fcc5c706ea0de44e9c9d303be07644dd49d393a6079452853f393ea079453e4b73875a03ec04445eb8f2618122d4c72d0e2643642ba855f27e217ac42888c10b52461c3b68b9515f247c45b945eb8d1e1cb42f990d90aea157c2e2913b108e20142f58a330ea6022c37093fb09b243cc291851f014e14341708379173d4fc65ec84432be94f9623d9032a7af47749e5d52111694efe21e9470a39f143c8e753b18b9a1c8a9d0d22927174694364529d8e164a1e3df8c14a307460c5f7442f8e8610ba8d1c5ed05cf1cb438582e6853b15bc36741b1853e269414e81b10bd1448e9fd90e52a1d24062548900a06b0cac02f854d0282357277fc3cd2925357604f810c8f9704ec99745d783b22a4a292c5d70bb21f2c29249af8bc64a7430048618aea522a24bd441080a352499c92c888cb119424b91231a962182232cd5d08ca218424b91230f1e07649a88d31164d0cde0fb81f9066d0b6e05382da8f9b003c918477583ca275a3a0c0c70a6d119624b84650bce1d040ec89af16411d0639b84972246218422184650e7e179c8d18eff0e8240d43708fb50f9a4fec9a890d90b8a555402984eb0eea15d494351a3892e448c430844308ca1cfc39b874329961f323a0c737092e448c430844308ca1cfc77f87410f9a1de4810d35102f93bfe1ed84028e83125c89188610886119439f87370bce40d43a087cd9ee605ac9424741979605f40b387370e86125c89188610886119439f87410f9a029c77f85c522762c7c81082a32b9e0db41704bcb80222f2a81ad035150e0794513503583ca4e82810d0211e153bfe13f8eff082640d4a3e8f2d20430b7c9fc87089dff4084a3e8e0505be1c2258fd47d298d218689184970bea11943a1872b10c2313437384530eae22d44378b1f166e1d0c2f38a8723c631c258fc1db000e28ba430c8610e86125c2e381d9163d2186891849708a617d43a1872b0dce1d5c45c8861234607642e395cd1675125e232849715521e3c89187372b9a1bfc55786e501f619c48464497a716171c24b481187fa19c224bd38b22461cdc3a193b102fa1bfc4088a5b28820f6c0ef84971389204639b93b10dfe05f49c591230e5610f440887f114c5204621e872b1022125c3f8962e892f1b9c3c78b1d26263bfc0b78abd15c22b6c24b869928714ec6ae6938b88ca100cb048a5d03be001c4e3522382de2b4a891d1230e6e4e2c2328ad507fa488c3c7935102fa1bfc573816f0dd24e7e3388ef4a717448c39b846527162b529bac6470c8a166a891d37522461e3c24b938bab9a51029bad37508ca1cdc0ec8b44a6eb171c2f38a870805448e23287370e86448c64d85c7265b076459e51238eee4d4489152878c32177c9a4801b02b64a1a891c77702fa488c21d816b08ca1cdc30186ff250a448cb1583fd03b219c49d88ef4a51f07940ec89e0a50b1bfc7da8ee0a447119439b8c5b2446) (q (ReplayFast.packedGroup 6 0x2b6e083914e93bf126426648b98e6a1ccc66b4435888610d465f45738d321a8c2b98ca48e0b038c38248b381925212450c7db1685203e3528b188f9315740d947bf8a1e1ad48e295b68eab542c31a471f819255ea37cc3950e8645022edc0bf2375174e29882e08ba3076459d45438f7e20b20eec54303ba1e3c38f41dd999a174465981dd19962b6c8ed8c5f0ba60fe464145d3999a176c5a585d308ee120464f8c3523e258ca2e9c1dd19962fe466645438e3e18142ed8b4b0ba630d424e944301ea150a2e9c5db1696171c66686f91f0e510c64f84952536320c46192bb1026174a37cc5db1696171c66686a505c6584437c8c9f0fb6123c641848120c91be62ed8b4b0b8e333435282e32c224a6c23d88c320ca204c24a8c832576174e44d8c5f07fe2ea22a1c7c9039107763aa8b4b03ba32cc3c881870df233342fc87c903922c7466286a30aca13cc3858c1510ce174c2a147558df2333438587c90eaa07223e4c1e515b51d56a13928719891be637c871f8ba232ca37cc5c71696176e0ec8ada83bb077456d45d183ce2b6a2d4c1e503b20724a138b56848707645ab42418aca4aac7ee400b8b8a55543aa800b0bb622e2005d3510996002a0ccc19904823ccc1668e0e84830b241658e448333397c7a782c7208d002e3aa8671001643642ba855f2b9a55544d685c50b0609042d4800f002622fc99c814d0e3e1be417082bd0ba2090c1fc860b298a03d40cc471f8b8a16a445f93390eaa19c443a86f985c239522d4c2412aaa26b4a5e85a907aa538a2d4c5a92aaa52f4120800b07aa4d7a2e4cde7083916a6aaa94bd0482573483a90d90aea26b42c185a90df21c7ca5385c88e3f5554a5e83d504811be6aaa94bd04821d5437c871f2462021a38fd0d90aea573430c82410df21d54338800b0b8a160c121880e848322cc1fc82408b5312548f64241aa1e171445095cd2aaa448c30c86210c3a166c26c80530eaa19c42c1871f048221d43aa90d90aea157cae69555135a16a45d98a7d17722eb457784f30a1a17d43f245a9ab9a1d545c7907521b215d42af93512aaa26b44ef84c723da2c4c3e485a8962729d40ec8af693bf2eac5c68bc7176116a65c585a914ed22ce005935f11421714aaa91230c3a186c30c859b2a1e014c3aa8671001643642ba855f2b9a26b42c181792b862fdc00d8d7d0e9222cc9a3823f10ea203a459cc8b0ba1228686c85752b9a555489186190b8a18742cd950f00a61d549c780872826432c00d871f07f24d223aac00b01f5176e87993048ba32f345ea8a030f922f3a2e4d26f17ed150e2e89246892f4674452424390ea385c88883f328ed002e2a1800b092e1b9c396955521b215d42af85c5048617c49e587528a87555486c85750016125c34782438dce1cb4394889d16c6489c8ed8ad88017125caaa89ad21b215d42af95cd0dce002c34785db1992090c577909b0e51090e24b86e72aaa0eb4ae68b791946586c56f400b8b920ff42e2935121b25554ae689ad075a172426584970dce2d4c83a85831172090c9158147117e22840b380731c3a0b8415e88b316261c1c00542438b8a55541d688b926a24364ae689ad12fa132c24b85750abe1d545d68bb30a1a13cca9093bf10a6131c121854320ba071c57f45c98b920eb42024755a00e37641268f4e8bb71a443478bfc8b93125c1d690d90aea157cae695550b8a176c348868f1992321c5fe85f709e654845bc9211116a328c2e4918a8bb74d4426389ad2aaa0eb44be849721b215d42af95cd0b8a1d546438c8d0a1a13cca9085db20ba214ca608b348eab125c37383ad2b9a478c44f88050eaa550c21e8453159a2de4548497d8b8a49cc9ba9122908b491c2e892488f931a8c39685f10d1e14344ef8845115e53f224bc5c5135a5554ae690d90abe15d43e4897d075a2d4c83a8583163e30ec1bc9347092e0b6417082950186541c5fb872b188636d45f68dc7aa42230a6dacaeb19e707645ac4c43995233543538c4299531a949dd4c3b830626b4aaa83ad163e4d442658c3b1917446c15e4c3baa0e0af25e3c1891ecd2de61bd89ad2aaa2c7c86c85c50b064b249a380c32a0e051ca61817904fa006c0ad83fd26852c7e86c85750b8a160c8798d49163e506c9fd862b0db22fda45ccd491c6e524ca5b47c9ab9a41d486c85750abe55544d685c508161f2445c4b538c42538c89147c9875a318c3e445a59a3214342d2943e8f9305ac21d81a52a421f244298b5319aa333c27990f126a61a9c5018c4303b20de45ac849d17c52d4e2138c15240a22f46458c3b2c0e2d4a4beccaf194e548460a48b995d62b2c56e89b515c5125e3ed848f092e47b2398cd7d0bca12540ca9427036644ec98985770b6a56048f680c50a6a012426581528bb7176c2bb94e08bb7090c21e874b08160eb4a1381b30bb61cc40be8dc70b8a4d4445c8389098e132c98e8be323da40649a78d49267211cca5382bd27ea2f1a45cd3bf190d176e121840b075a176cae9950f2881176e12194270e6610f44be8ac1191a321c0b581a50bea17dc2868cf30bb622e48c5497d875a0e247679441033a48ac6da4243a84e25f42af857704862b346548ca327da32b42e289ad195e548422988b528c1090e2bb83ad284e06cc3ed91f125a23e1c247913d160203bc0a181410b6e5394631934f23da) (ReplayFast.packedGroup 6 0x46da0f4c1dd01be14d4660879303d22eda29ac5810a6a58ca2e7c4f30b9d16a625781950e362a1cb0c81d50bc2179c2a991bf0bfa170a29ac0df03ba079c4ca8997168615dca138195150e12bcb0c8cb90bca07548f6869909e6159406b80c52a5614d41a095648b03076c0e480df000d15ce96582d886770d34806427f936222bc45b8817111e105c36482eb0da106d624d961281bf06d406f85c715d209fc0ee833b15ce2c043c88ac9136a2b84a13885111aa072219dc1b501be171c574827f03ba0cec7c387db01ae2af43898573153e1a94a0f8481118a51244478ae1284e16a22b9c0df067609fc8f88572867706d406f85c715d209fc0ee8ac906762a7c352929b118a215444785810b53567c0e44581836a037c2e38ae904fe0774a138cfb15c10cee0da8ac9036a037c2e38ae904fe07745a989b5263e475a06fc1b514c658bc06f8791036a298c0c38b1d15c20cec5648a2922562ba4370891b18290cee13f81dd09fa26d454f947915d1037e0da8a632c5e06d4573827f03ba1a3c06f8ac914c60cec1b9837b153e06d453c827f03ba15ac2c08ae10aea19c483b45818ad653a48de8fdc867706d457381b504862ba413f81dd0d1e061c2b5833b153e1a949c58d8a867709fc0ee81b50ad6090c574868f091a1c2c7b393a115c21a642ba80f910c20cec0a7948b0a2a0a3406940df836a298cb1781b514c609fc0ee81b50ad62b9c34780df15c215d45d4908081bf13cc13f81dd0a1a15ac0da868f034e1ccc2f88187124224742ca8a7900f63f7441d87d30fca46b48978c69007e13744a8857f0b021a6c34f80de836b06d4b194573891e427c2db81ad200615e430041b584fe06d42b981ad18d6171ca1386bd101e123c84f81851f0e1f6c58081dd0b5216549db85d118722ebc7bb8c888ae715cc0da88698f224c32407d2ad2635090e3c782428ae758cc0da827f03ba15cc3c781d916aa2d5c38581b70d1e15ac9d08b510d32203c2ba80f910c226bc24683732916053c19d85dd051a45322d4ccd70b522f322e8c70b1ecd15ce0da827f03ba4c5c0ec8b5516ae1a3c0db856b16a215d484041b78ac606da121c491099906d60da82430b8e1744656870b2c66509c2b948518932041ca2145d1834a09fc0ee85f32c6645e42db87910b8e509c98c86bd0ba2334c61c847b212e2d9c24a8c888ba358542af87910bee14342e887350d46357c4348851118227322e8c79118821a9cae3908a848706d42e8827f03ba58cc3c88b1d048626d45c742438f222c745c78791048616146e5869924ba214c43791c3163d06d659385c7166206d46558c8f16ce335a0dac27f03ba2f54b19872d0bf209fc0ee85f3284e2f74652870b0d1e592c0da89a697bb09fc0ee81a50bf217cc9f8964b19112f562e38cad1922110c5e34b31964e171c13f81dd1afa06840f281c9284e581c5ea8cab1662335a5eac5f3179a17e45e7964b19492f3e2f984430bf2202c4578b632536592c61c4bcd99a6545c6204b31a84e26d46684b2783b22d5459d844304fe07745938b31178f1c3ca8d4b8f83b22d42593c1d90a522c9a5bcc5e30bca10a258fc1d916612c4e23294a0955f02bca8048b981ae1c5a13fcaaf04fe22e458094032c66298a45cc27f262e2c4c58f92d515ce2ba439388b923052c7e557827f262e2c4c58f913d0b6e44ecb194b1fa5aa2d5c5aa8727113a21bc5b18c1517de55745a84b13955e09fc98b87db164d2abe55794032c5d2abe13f931703b22b9c574870b11722fbc461886f213a470c55783f9157922e634c86a32a5e2b822b9d287194909fe13f8ac90ae6500cb19457384fe2b24655857318e60fe40be8c4f0dfe05ac77245738e1e470c44e8b6303ca0724989878f195a507c9148573184d229e9de8c148e6303d4100427f84fe229c58f8731162607940e4931328061e3c45c8cd714664b54aaf4b138e6209fc4538b1f0ed61cd40f281c92276500c2db8b8f16264c645bc4b8f9182230c402886f1466324c3934731914e2e3c39881e503924c4c3c782428e631cc4b194b8f914e1dac0f281c928061cc445e8b27971e0fe45934b1f963e2f745b38c070f1e58d25dbd31303912c7e0c18443163e301c3c795c720992c7eb2081830ed6110c24a81e50392581ca1389f70d7a2ffc9f248a7914e2d4c57485c70f1e298c989962e914f09fc5468b1f114e298c0ef81c926262ea63c788bd15d1229e2e38195092a35f457481d503421cd438580d7114e2a7cb03810703922b845a5c6a313512c7e21c8b1e8b9f0d4c2e748d595d22a7c1a98b4a84ff09fc46a878f0b2a5104338931316e63b546ef48d584fe14a61fc88d484ff09fc2948ae919221c3c2ca8bb70b520904669452984fe2d4c0f281c906f215dc83a9313098e2de406381530a5248948f64b7996a607645b38b3096a72d9c55e427f87f209fa5a5ca9f0ade11ec4a744198ade52c213fd44116964c4c3c8817d16962de41bc80c711721bfc5a987310aee054c0a7805f171e069c2ca8087008e0b5c1e0827f070e106440c88c103b2520c5744b8fa302298a5bccaaf0e624c425a5c17d03922d2c5bc87910ed21d942ca873901123b543808d811b8a19341dd8d9096f32d4c2ca867101123b546e04b53887610f45734b4b83ca2aba58fc3f9155d2c6698e810103a92c4e5ec929b1839)))) (q (q (ReplayFast.packedGroup 6 0x32cc39a8dc70ed932ce6be8c2295b7079c384840308121f6c0f381e5148228bc38587350e4e5324902889d10de117c5068b63182a0da45f68a3b0d322b6a625c07700f627b2612c5f30b03158c2c04c0f8d4a1a8c6164b59ab76325a4b1ccbd12c630ca5a9cc9316852c660f381e513b9109e2138d5e942b037c0be816d1dc51d6635286a3181d109e213875916522cac2fa8a150eeb002c3ba4759884e1d645ac8c9301be002c0f289e08eb32d4c213800b23b607944f14427884e1d64637935f0fb6314439a8495032a075406b81e51442509cb038c672436304a50ec47b083127fe005950f269e2f2c3e681a9184a4c723acc5f5084e1d643ed81e5143a037c0b68cb313fe314a50ec495263a1f6c005934f13f2288c50b86e10fb22c6423d8a068eb3109c62585f503ca1d6450ac0df02da32ca3acc72d0b8a002c86c8a150abe2114a908a1d116a15c460487589897312c57680df00165012213cccd084e280a552c28d1ab9109e0f28427154a355c06f8c938e164a0a552ca4f00162a92213cc932882171400590d91456157c2138a352a42123c0d692d111862bc4a0f828d1421324e5278c932506372a6abc495263a1f6c0058b19269e28d450886e10e6a1a943914d239456109c51a4ccd83ca348c8ed8d570fb633326e5c00b01bd355e5028be100161c3c6ab4d239a461f6c8ed8ccd96a6171400590d9146e157c9e58ccc9a47476c2fa8dcb1a464b8c95f8a369b9717d424781ad1f0e44f49688af100ce0a346e58b5381be05f45a94dcb801643649a792e31aba1b842b892c30d1e29126dbc565108b1c4c35184f31089362e0f28a189037206c3944b4b8ade1c2c5a58c1509e6467c8e481210a0d35f6a909205182a325a4b1c54f0d4e258a58cd1d7020e06cc249819506d617146318b191aef4ce46a482e0954b2a9406f496f8932400c083896e9abf079ca7b8fb50f2654da6adc1470109355e94180de969f2d64a378b4e9a2b345406f4d23801651023ecc5f50fb133060f3902318ba4a0c6604717a7261c5a68bc0ab17393446387818908d20f7a587c70b161e4aca67dc1b301ee424a66bcdab022e3a0a669c02326b919ae9ba866a99a315bca904ccd8bea462a519c72d1465332e2f785f303b933267188d22998b15948cf4cb98aee17aa659c6e50cc932b623087a5a3861e948ea4cab83764b7a652c5650da1328e28985368b9f15a42e74c9f954a07a2648d515182915062b284f312a2455c2a04045808a48aa647c56328d12fa60278be8991b17c4b2645498bba1522645cf11267d113630c92f0888f111c2264bc589322f12644c5ed2aa5234e68893008b0b1e2c2c243cb8796234a4d1c1391345320e1e6949a8b2317bc2c84ad381be2b4a63ec04f2c41108e2f8842298e755d48a249418aee25025e2d607178931ae0fb963898d307e4a684c5f82de49da20ac4610829313ea9691109883171417082d90132550261dc0972a8130e6298894a986b172419e4c27a2523802604c68f1435258e2b185c5181249723efc9630fbd2f7667e8bdc909706b44254be381ea2f345f14c1da6ea19a2603c17709c930069a586db22b2458a5ffc5770b06143c8c994ff035e176cab49134882f1c74aca42db85b6105a5fec4d509ae1f225fcc4b106e22f8a082c105226a464a488c28d122110be89a802b052610ba436c6a710d92fde1cd891d2b6d2f760d684a5219e345a427d0b9109d2f562359388979f155c0d94bcd83ee07e419a4bc78b6e073a2b0c56118012ede146821705b12ce626d8b38975f15c49034105820a556a305c5c30c1658025d4c1ad094a42aa5c7c5772a792d5e2558d7696ab1bb447d46658cca164a488c91129112d4e37f9136966312bc38d81952b020e54598954921491c162b2870496a315c48f94b31832a1be48cb4b27853e004410f4b1f8962137c98e81b3281d137e25884df020e17040ea4a298b6a16dc88f49cd9e863fb24d7ce831baa3e2a4cac6bf12864aa24bac52d0bd1248616c94c705b918ae312862a923b1ad40d98db6923743a490a48d5829614ea315c62b0d7522e62b28fdc8d971a3c36548a18d6a56da42ac5b12325159e35380dd0acd1f4e2b1919e8ec316a430045bb8e1657022d2c565162107a60f380df0b4a07a4b198c7d0e1e06242dd8761198207645a194271ece32e23b0c70f0f161d84393856b1ab6355c44e907d10ca15d42798cb88b7716ec0ee45d18f1618122ddc1d91686509c9898cb90f164a7466045a58fa6037c0f48c9903ca07640e48b432c0e30bc8b092051981160639a85f90b4910d68b785b7227507a60f380df03d231f465f843519821cb42c08c2f090253222c0c0df18fa58cc0ec8b4316ce47c464c443583d210d42c09633014312a40d68743264e45bc49b85b70b7644ec050458181be160221ac0df197e31f464c843503ca07640e48b43284e32e42e88c2f101f1a9c3f2c5f70e1e159439384f3113a48448d689748ba312c43988bc703b907a606f81e903ce1dac3c98cbf0fca174464c47e583b22d0c3f29632901715bc60a91c90a691f960d29607284e4c4c5e781dc83d3079c0f487d381be1746b198007114116060ec8b4283d3037c2c080df03d2079c21a8cbf1982202c45791ad03ca07240ec8b43032a12bcb03942703aa30bc45c8cb88b03079c64c453580ee) (ReplayFast.packedGroup 6 0x456e32f8556a16742cc8ad51c580d235728decf3705663eb259dc07716751f2e03487caa37740ec2808dc0a3034604823519d9b0e370c1598da0a29f453c820518b823204a46ba5189847a08ec30c800f043d39c67478de9059639c271fc2cb1c7d460e3c092512b89460679982b31f5139f673882b31cf915567998dc104923db2084d5cf0f09019e4d29233013e0424033806b0aaa44f40875157a0823cc41658e428213357408485550b7e44f28a7cfa705663cc28a2c01720ea03328a0c05d0f3a21e288fca7b1542089c55f4cd799ae38ba889c1570019441632b8486a037006400880869cab379c2e48e549ec3372c56a4ed983c226e273cd3510e010d6e80d8f31076a3b621abc64922090d1e1ad834706ae2dc2174ccfd03ad0b961748e7d05ca39e2174c2e91ec102ee52a80d9137d02de02680550a71000e05b80030175042e085911f222544de37280dea25f0f4c20442f185e23012095c12b1ace046c6ba412b824204ac6f4512384e244863249114a23f019c085511b9a8634ec2c68cf4801343840044c178266305a748d2f905d60ba47485111857e411a878c0631ab504de09b9040a1d30bc49d250d5864243523e4c4d50f91435e0e389dc976b09dc5da838282470c4c34090ce81cf016409180e6a19f0b44952509780be425a133c06304ce356a85cc2710ce142ae134821e9ab7010c6ad509ba1ae1f54103509782820212840c9bf13961aa44e8506580ee26ea82bc9dd06a62c5a810c54d24cd400e3518ac69fbb55f456b4f8b9f1650bc566846b15690e1615283849f172b0c56b8477156d38c67188f779eee118c2378acc9eef2a5c2338aa29dcb3b9454c8365137d3b961a98351138d3b7e76f86a30d4a2a72771c07b13d52cee03d89e681b74b5c53d40d981b2036c54e4b3996722cea76fcaa30d4e2b92767c4db15bd39568b482a2817302e42f44e37ab0e2b0c23e8ad69c632a64561847b15ad385e37590569b971b945694d5f8dca50d268eca5d03be271a660c46713b532662f895ac98132cfc3478b4497832f0452e81eb13712f060ef81e1138d2d964e886a5137d2d4e5a981830d262b725a9c6911a392b6e51e868f1487273c0ef8a64947b297c0ef89c8944752d48904a1b83b22d3250ac0a9015e290a4ffc007166d25b60f385f30bea32d2443c00716891ee69e18b3e8a4b17bc5b288630fc21f3c45a81c30bb253ca16dc1a50bea2f6423b88c10f72206416d81c2884f32643728c9a82d705ac810842702d63b8c0b6935103ce285462c44278a4a05ae211842702d627fc15281e70f2231744b6817d110e286a4b6c1e70f223174385896b12da288c62c85ef02da33d476e869318aa15dc76c86c124963b6c76f86e10cae472c3b391d1217a191c8e74a2383ce1e4462e82a50b8a543c3af8a1b2aaa51ea50dc2a5184e1e440f382bd0682286c62a80af16a5286e3c88b51198a315a4ffc16b0846079c3c88d8a8ccb0a9485387672b9e3c1a0b5c427084605ac332477582f2570ca5747478a22438c8968b7882d70a943c8816b02fa2f2c3ba8747110f555488d477582fa1dd40a490d88eeb05f41528c27081209dc0cc416b82d61dd4762888703d20a9476e82bf058a0ab47538bc11d7a01348b58099214e5162443c2a5184e3a9c15f8edc8eeb05ac64f82a5184e506c70b961f21b119962118665084d1d1e1528e1b057a56c439e95ce8ccb05ac3c8866502fa07a458c87471d8a3b7415282bf058a0ab47538bc127523af23a3c791054a0e04332817d02d60a943a38a3d1db51d1e0be816b1dba07a475382b31d7a0c448eb8c93198119963c882a5184e2b6c58c82bd0f220a9456d84030f220a941c08c2718420c448eb44239abe108c50a842700160a946138f3b0cca2f2c90f86538ca63932332c2a5184e3cec3298e4d29ba0342329c2cb20a5125624a84cc8a4b05ac8108ee28847109c3c98423001605f406f86ff02da3b840ec9189284e1494b0393628a4b1af476f86e51885108e3c988870846037c2f7816d03ca1992211c793110e288c0b3865321b2157c0f28a21143630242fa80af08461492329c2a5110e1e4c511816703b21dd4329874713fd288e1528c270b8a543c8b186d926ae372a443c16b110e05f451180df0dfe37563748ee0944738c4443c2a5184e1e4c0058dd502d61e4c00582a5184e288c5e5921f054a309c6e5465380160a946138495032a1f6c98e865313fe4d3c06888869c6305f40b581e72509385e7538edd059637e26eac0d11b97132c15e49ff80160a9461385c52a5a288c4ff8bcb243e221ea5382a118411d1e2e285a118c6452461381ad091e3e1c968913d0e8e1094214934f032625e4443926f005610149ba88bf04f9288e2e28ea71dba139415f82cb05663b146fc90c51d7919965e18a230cca28826e3c1d9231135f68ed89e09633076458c4c67998a319a6abc6910d2632d2666c4db18a932ce0f380a9015e28e261dd29d16812d4e3498e4695b7171498593570ebe4d3a211c695084514962929352884f076421349638b0630ea3b6cb5d01bd109e213876d0f2226b450a476d83ce1db45908c5d12c6509c94e8c5692c7079c6c5476d83ce1db45a38b1916a6079c38585c50e4e21bc60a929316811db664f81e7080617143ed8adb284e581caaa90d90abe258c0f38c0f0e16)) (q (ReplayFast.packedGroup 6 0x157c2b886bd27fe42040ef919e81ab4eac0c783e107a22dcc338806d10ea274a036c23d04760354331936d00da432a1f0c18f13a65124266878f2756063c2de823d04764edc06a866300da432c06f83e1078a10941698d6113c24bec9a089ce87c308f411d806d01aa198c86587e707b20e1c96d82251a8a077c1f08a589a8b0f844e145bda8924eac0c782190b7a1714a0d8e53212516f60c793ab099a512410c878f01be16f41e983c524aa10941698d4525b707944f04d458f1e35141b1895f0ce24b6a4f0c16d03b2278c8c689e0843319c443a83d3078a085c10c950f16f2109427682d30a7151265b993aa9a8b351497d53ab831e10129cecadf0d1e2baa6a2cd4513854dae30e83a6a69f08f411d862500360e9a6a2c9bf069a35129a0c9c3242626fa84ec70b21392f9e385872d0dca2f9a909c89b0902204c4619212a64b121454a510f88a6108a729c3d107a6374250fc025003200440108a1e9bef0dac6fb418f8b2a17148bc818e9abb3cb41da9018942317c43a9418fa35e165486c8a1101f60ffc1fe9149084a0a3414a910f1ca64524212828d052a443c2e285a100160dd47c3913d0326063cb088d5d041e54bc6204e5380164bec7298a5903be270a729ca430dce1cb440392d909022952508c595135a46bcaba80fb07fe0ff42ca914921b210941468293052a443c21184530b8a168400581e5037a4a3c89e9327149e28445158cfd2c221a9424093391ca5443e2e283750e861e3c8878785245e44e435d920700164dac620510fa696443c9a452adaa820b82849c573009e0b826e6cdcd21254a6e9cb93aa9bef0a346fb9125878a0b6250fd575143d1f26aba87430f920e6463947c9836603e43e442db82ce0f4416d4169803644920acc16902b11f2630f87c8a5170d8c1a98b70a4e30a9406851d5894255d28e2c7db144d15ce2b982e08933126498f4beb94562fac5165163a4e21da2691cd231442110c50b4d2388a6348a6ffc1bb037a37fa691cd23149d2bc62da871522c5063eaba81ad031e33f41498af0a32b10ec64d4ef1981e3bc28a2c4811fe543c60f3939c9eef12a466049af83ce11547bb42e5935e0b927bbc43f1935351611384811ec9335e44891d4998324dc9a795fe831b158c0c64c1199824ab2587c58b1821298e01291448e8f144c3a3426384c643c24a4c4d526811f4639a87d082130b440844347854a0d1a11ac1e71eed065e0cb8234918b4c9466b481981be298a3fdc32323891f2e18b87ca813b02742ac423997fa08e229ac56f0a691be625186f8860b0c144a44101820e06cc08046ed89022c3a1a2d3b70476064c8ca430b8dda50620d0c2810e6a118c1a286a52536230446288190ff6351418581a125154896aeb829b27ba4892a1fca6703ce2d1a1a1c343044e094299dc4672675330e66181e715d550d603d8250a85f3b2c7fc858d2021503e1a4835916e14a9e23a8ac2a3ef4a9c8fb475b8d2a17c43ad513f8be244fa084c099021150262c59440945312c4514860292170624387890aa80b01e483253f583b24efa9f8c72d0e6a2b2a9f4c70b18bd4f96385943ca79f077c52953c38b8a32fa65dcae303ce32ea9dfcb4503ce299286ec6e50bda4ae486e9330a77b1cb45a5523b8d321f925ded23b1779019603290c6a54b17b495248bf8b8a22fc04193bb80c2019486553b18e16317c37493b0a753171466853a58aee14ea453c565114d4d0e3729342a5870714961519f94ce467c5304c3b98762d1a965c4db1cad125e24b91c29687079c965498d83ce245a48ac98d03ce2452531cb4303ce298a9d0c1e714b54e4e51781e713894e3e4ee81e713714bee4e881df14cd49462ed853aa1a7001c57a4d73a1a622e26afcd5f24a135866b092fb1ae535860998125025e358299dc47d08f62c5a60cc61b2675303e6078c18833f01ec0cf538b82920e029bac007167d4dc652092ada55a27722d6d3450b5a227a9b1d29d15a11d5e2e58756a6bb1a9c61545ad900a16b22b4c56915a14d3e9ca9326a68f17dca9d5343a8122d8299fc00714b94c7e98e940ea637301c2bc531197de1a644b752d5815e158c83f81491ccd2f3625880f525aa2f34061867e991f035c64751758e1e45d2980c1e71396078c53052f983ce0d841b289baa5974b2c5334cc188e23302978c847100a549264cc68f19314b5607a957ea597078c4e852c383ce12e40038bc0a56b331454e52b3ab1254b2956c47d145d4aa60f589cea54b17c40ee4ed983ce3b62636c6e12a1e31b2949d273147d4a1624292d8a4ef11c452a527383ca2b52933c1e915a549462f694f2a493079c9e751bba37640fa919c1c70f7148c60f389eca45704e4af94c1182de30427d7cfa51d7a16347d75225a03605325e7cedb0b1a412a26bc0470441135626a84d7179d486e00c92b48747004c1d14df99bf239042c68e4a85633ccc72282b11f51481e36b947ca3ab4edc4d7d3b9135d3a463308325090d26be74889ae84b7096c023947e99af003c9f4412b8256335a038c5c100e1306e04c82d321d5305e60d8c17023e3a0a721cfa726e2390a8c5ca0d03ce26fa456c06111590b96172963ea2b7011ca4950a9854a032a6f4d18b1bd2047c6b34da1934a1af4243939522b521f66d08dc30572359a084c123215221f485481088f9318c426b891d0f91) (q (ReplayFast.packedGroup 6 0x9142e294c51ed6092c5b98dba89231ccc221878f26a2357c06f448d8b8e044e0f281d913b5036e03680db098a132c1b5849926a2037c1228113091a0fe456d8c6b0eaa3de45718aa3044e2b02246d351048a05f433880891bbe067477b4113891a0fe45218491022512662e3935101be09141a583f90cd6290c3728729113a461424c81df14aa2964113847322e912664df89c32b7e26e2243c24506972c4c20240db81b60fe403684870696133422f849b09324fc4a64434b890e036c1fc824500da042c2d684cd08be12dc9a8834b01be3da41138ac115c74b5c88f4adb95961ab65668a9724262ad22d6c10b090e171c9a880df14860914372901723c24032243c0db07f201b4263878f090e1ab424c85ad16ce2afa2d6c3f9257a16b45b389b786c6270a2d6c3f9136e2d9c4e191a10e4e2aec2d6889c936f0fe41228adb12cf11f423b8a588933091449589d1158224bc0ef91c314ce229424c87ed042e4a6411294868d5b27145658acd156a19ac1b191c32342227456385ad96c64c42243c78f098e0fe408586ad090e122c1228ada89170e4423d8a94890f0914560848b1545036e03684870b5a4fdc06d466b938a077c52d40db93be4d4426680df0dfe117c24d80db0cd62b2c55f8b6914c919ae4db843d1c2d16b603684870f1e21a42d68aeb139e0d8c0ef91a114ca169c57145ad80da121c3c78869164a19ac5918b1b087a1b9c2d6909c8cd72c944b382450e162cac21e86e721ba3fac06f91390b8a19ac7f24b2b9382077c52b91a123ae041c5564967956610f44b34b25938a2b341b181df2342296c2d38ac696470d8c4e84b1b86c6270256dc6711fdd26de5668ab5154e4fc43738729113a2d8c5f79187244e224634c8a5b12de2b1a246cadb03be299452a8a5b14ae12345334487821621a44db8fed1626121c4488acb240a2baa4dbc78f136e2b2c5759205154126de0858245112247a24b3c24515661b9c7f594ab1fc922464488487087a48145594891959a2a5c55393f10d4a1b9c3914869848a10123aac391152a11ec56046ad848a2a5c55a848b8722122a246c47b25b1122e1138f6511224ee49db8f8d1fe60c0c742434b91224ee49db834b1f31121e54b8aa1087a2a4a1c8c39108e612045664391952e11dc551434ba02a0c0c7444345891606d219dc33b180a41ba10cc5570ab213d424341b58f221332036c86900d9063e1e894b682170d341b189be80db01b4246828d06d610940c7806d06d60a342468425224a042a0c7d12500da0dac121848d051a41d421294df27560e741f3833501e25154ad7410b843206d4036848d051a10941b5818f080a1f6c4db83eb07ce1a6419a91c10216037c6da93b1259d0866036836b29be063c10c87db1f0e10149688bb7020108660da806d091a0a34212836b04320fe44db83eb07ce1a6419a91c10216037c49d92fb147a2c6a085c5830b8a43642a6810a843301b40c78df7080906d6036848d051a0daca6f818f0e861e3c35881b5072248bc3c2840503661c54356875480db01b489e819325a2123caba85c70fb6063c10c80fd080a2cac036821901fa171c0c7840b0696037c591896701fa0d2c06f8b5d06890d2e3ed818f080a44f42db90d91296394c2e98b24868b063c2e393f2843301b489e85b7252201b489e819325a2123caba818f0fb6171c2028b2b043201b43ed85c7068a2fc41a586ed03ca2afa1a5c6ed14550d1652781e515d5086603687db031e123c202913d03264b44aba85c7165601b43ed818f091e101489e81930b6e3e1c1a2821906962c9406f92a516ba1b945f393450d1e1a9454d434b831e01b42478f870fb60d1489e85b70326101410c85c70c022c942af80df166a0794551834b273a4af4a334b3593a24b8c5764b2b99f65154a4291ec964b394c6204219aa5a2a947018425078e08621f0d1b30e4d01b60c7840b00da0de412183e10016037c5918b9701be07645ae8afe9647583406a489b964a4fb459143e180da0de4121800b01be0f841fc889b165633cc0b685ef0e16371c9254b2b81be28f45ae8b1b83b22caa44dc6ff11362a845758ab10d4a4ec244dc5ed11362c6c9f48a56963717b438592d718be38d244dc17d154655dc636834d1d990f86036800b01be0de4121818f07c22cd467981d916662c6c6a2889a966b2d740ec88c716690f861f08a65157e447c5508aeb090645d46a2c8131186507a1f0c00b01be35141f0800b01be1cb437292d7100e4c926a2caa314ce2b04adf9185113a16f25bac17125a5275e8c2889d257101b65ba81e516ea01b41c883f903b2278c6be89d696eb01b41c883f915b6077c5338a6514ae29543738b7495b727044e889b9139e4a144df4a3d81be198e0be927a8b7b4af495c449183be299c1f0ca5924262952036c18f00da117c24884c726a2037c96d80d50226290c0ef92d714cd044e4e789c3137e484c4e840db95624b5c55940d581b629f2036c18f275603541a084cb01fa4d4406f86630b7a0f1c036936d084a4c5c302829305a20224338811307c241340de8d711bde047c4f043e18ce202241f08adb210d198e1e282cf084916f606a84cb031e16f43319351047a1f9c9ea904d210e290c3a7908c8b7b512406a84cb01fa063c98b85bd0cc719c461f45bd8682290c1f08a3d0ce2502a1f0c6710c0a) (ReplayFast.packedGroup 6 0x37c2f686e50e6616f42a8889f09b220143a98b8f273a4b5c9608967284e4f82089c00b01be171c3c79313099a19c424d8113157e2e0c532911f0e1e24341a694350fda2052089c6e50bda552c19d40fd8216036c1bc80fd080a14a4005817d01be044c3c89403163a125433881d90922226a089c00b01be05b40be86ff02260b6c63789b9240a581c60942db9a62037a089c43b1ba903f6202800b02fa002c06f852902261e440da9403163a1254a6b849307da19c435e82db02de03f216dcec91dd23ad41788ef2822714a400580df0dfe19c40898ab10dd205bc77a41138e66044c6af8a4d087a03f2089c7330dca1ca46af889d087a2d8c5598d191559042e06d800b01be0de4036810b07f2044c005837900da0dac3c881b52806535c338816d241a0f5416d8ec9069a12721b5c3f900da0dac1c4870f0312231c9a38375284e329a1c4cc7716ba31d21bac16d26064cb21b5c3f900da171c0ec8b3d118e2cb2089c00b01be2ad4387818902261e44a018b1d158a16bc56341138016037c56586e5156a1c3c394889d230a2d8c0898acd0d5a1cb449d8807246a2242089c5c70f1e296c266890d09362a5a085c0db0016037c1bc806d021610140be852902261e44a01849529ae19c40b682db9dd2076459c41138016037c434848c8217036c00580df06f201b455384050a5205bc566918d15961e440da940329ae124c338833a82070e8c5ed40fd956622f452b40db81b616544d680db0b2a43648d780fb07fe0ff407e810b00da121c4798c7723b631d206dc0fd0216036c08981030f22036c1b58404820703f408580db0206044e1fc81128207036c08580fd00da040c1ba8388822707944f4410397322e141fc852916f6476c5cd40fd81fa16544d680fd0b2a43648d783ff021601b424383db0846079469140fd81fa042c08980db16ce040a07ec0fd01b657dc4e940fd8216036c089837507120e4406f83c302061ccc22184770fb21b84a8780fd05b50e461c883c383ca27ca1c8c1e516ba27d21c4c16b088610ec5c043758b8e036c4e941138216036c03681e513d5042e085859507fa044c4e189ad07fa24140368ab5120e165486c85c5235e0dd407d83ff157e121c56081df25b22964245931f041e4ce41704113821616544d6810b0b2a43642e291af01f60ffc1fe806d229216846318113090e0e2495d8aeb087a1b9c984870f23c6406453392bf113e0e442f8880d263e2b7c1e1816709c9121e2e28c630b42160c2e3878f08ca1e0c3c28af11796579c2f4867d0a9245fc29682112591044e56589c50dce573456681df25b24d1452d83910d3225bc801410b81b601b44dd8a71021629bc089879106d7274c07e8494822714a453e870b07f229b453d8733087a1b9c3f881df213a4b649a280df257e294444e845f08f61a6486c85cb032a46b40ea8a6b12de157c06b895114ed042e06d806d14e2274c2e38b6714f9036e08981e501b6042c1fc8113090e1e441b58b6703b248144df849d26fa28221b5c06d01b6042c1fc8113090e1e4451281d90dda276c1b58a0a890f036c085811303ca121c1fc8245145a06249719615135a157c33880df16e601ec66d87ef149215c4522411381b61e4408583f900da126408985ad0f220fe40ef8b67136e29648d092051576214454a45ad956a1bb43358a9706d70dac4ef41138226271224cc0db0216121c1fc824500da27445668b2300ea19c45b98db1098a0dac3aa8dc8890f1e441fc824516d651e4b1d8763098a0f4ca43411396ce270a085c11301b60914036810b09960dac4d6867101be05f461f8486892305c421d8eda890f0914044848709223bdc9028b0e89232744559807702de35fa243c0891ebe2712239d02508223ee2085c0db0216044c3c88245080a26b4266867102fa0fb4a439163161a05aa085c0db048a10143c88245099a124c338810b2019044e06d878d090d036e03680db08e6132c089849907f24a3c2e3849089334d4424380df091a0794510843b1a2912362f78c51195e1ba45ba411381b611cc265935101be0dac036848d07f2044c2e385ad03ca4b8c4bd41139a62044a246c24501b611cc246806d099612649a8886981be28f40b6918d18a51236265834a88e7036c036848d08e621a41fc81e511dd26e60ec8b2911e710ec21148ef944228d446ec43b02d521a6239848d01b601b4248c1e5149e28ac5b38a3488e7123406d806d08e60fe40f2849088e711cc0f280da88e7036c246847310d2277c9a889e101bd21a603680db091a11cc43489b90886131c47788f3137e036c22191a301be17144a584d316ce237498f8011042e301c95649bf96ce2762479c4c7048a4f9ca9948ef945a23bc479870f15da47dc06f86e12a1e05dc0ec931f13c526e651b872d144a1c4c8e194c9113a4f9c5b189db2452489c34c896f1461124624c8a1708a605aa239c0db091a01b423983f909221266221816a8923108c2298c0b18a61cb438586a529d511ce24680db00da07942398869048a124422184cd08be12dc9a88cd701be05b45f582271ec63acc1e8936d1e0209348d58d9688e721a426385ad03ca110c24c8473141211ec51644999fbe12641a680df16ba284a239c47708e6284a2d6c1e50923289451b92131415123606d848d0b8e4a3a246c0db00da124424644999a72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c433480ab065606ec48f891709b641bc3c881e3122506ee0dd832b8366032c2b88b0b20ea108c474879108fd06ee0ed80ab8c3e189c0d980cb0cd22c2c2b88a6320ea06ec26988f7127a234449c80ab2595032e58590750376373426a8f1106560c7c06588b1161641d49fe40cb802e009403680450f22032c1c444f188de474a0ddc4f100da011458581b3002e18b401480250c4e007c3c88b1d22f22c04302885102f6032c2db93e30abe235c35c81bb07120dfc94a86a303a2095422f95a91bfe253c49744f18366509c21181e50366509c21181eb12250e261c489cc88ff06cc28c80170c6200940368b1d019e1da49bc82de884723340f388e687fb0b2479143899e86569471c42df808a18b401281a7057a0e2414f42dd9c360b7402241bb91ae47ac03683490089069e16f8c210089060e3598bae81bb069c40e408b83764632022c04503b2022a022d2f301ba022c50180450846443c0c1844316061f6c5e44045808a037404581e70e1211941fe94a316090ff604581e70b8e1c22022d2f30116079c38480dd07b6060c1fe963700890ff62e38b028307280c21184430305037606e808b07fa060e0f3870908fe2f5c0c187070e162f843c794808307060c576804488ff01140c1847f113e42d45b0447f8e1e060c95c804487fb0114698818281bb022c0f383f90e11022e045872501ba0ff4529847f152213c423f8a9101ba0ff452985fb0e4911fe1fe85c714a50ff639280dd038a0ff45418cd908fe11d453f875515090ff606e81830e96002c1fc83fd02fa1f1c37f8bd1273d1d561b982428e4b022c06e8183008a51bc96b8a8915221aa63c79312811701142bd81830dca1aa454585f709e648443948a83113e229485a90cd247e22e454083fb01151aa606e9427000e294a06ec0dd03061aa4548872d008a1c2ca3792b915122274a978b630d322fb206ec9bd0e4a1c2468d87250e12060c06e8a7f0eaa4c1c2588cc1150a482c022475581ba29fc5148a9103061cb45458b4b13791c960c18a8b137a1c942e393bd15211c969e789bc81bb037454886a9937a4f3c4de85c7177d037654581830e5a26f435480dd0e1626a2356c29717b90116356872503061d2c2e2858326a243642af8045284e44ec00581b30e121e4c0f3884b15162a2447e8a8510ae34844fb8bf928c9011602287550e12079c4de4755808a060c3a585c70eaa27e488789bc8eab01142e38a0521b2157c3aa89fd16ce0fe44fd47558306171c502872d07f23e1c4fd884529922804240810713ed1c96356804524921c24005964513a91c7e2b2903e808b0114ae68bbe808b060c3a5871f26a21e4c03b811501a258c4392804512fa37046ec8d6d037a2d4a392c11501a243642bc80770ade077c0c1870b021627dc9d488c324521a641ff896f0ce20224529875d1ad91c7e2e2952d0e3e0794545471f901658c2356c6ad03ce2a32356c0df0e11124e1a084928d4756cc3518f5b056e3c4a351c2af05923f4233ec1db000e238a335c1e715b118364cf86a31321172e4b581e7120516f653b8cc514f916be4a381e711f116b60fc92c68b43377c1248f828abb3df41248dd88aa3113c21c84451585152605f8ca289ef2bd40f38a50896f2dc40f38a6a89333ff480386c12011124ea0386c50d8e420a248ca9915ae121452e448d856e39ba245c48b1bca0b3473a448b85920b1c6f64487855237d42c68e2288fb0b0415a8ebb0b1a3e3a23bcff71d921634805440586220dfa1f1c2bd27ba3c1a1e1c2bd0c1a3c1a1d1c74f20ed0e46876930487130c4c1888bfc81b3038c74d40bb8176036406e8a6086f34b948b243758bbe19648e8436b8b8a43642cd855f2a110cee3c7842285e3288c15142e993822acc20c8a928227044c2df84f7216d044e858855d0bca0ba2085c6a52562469491440fdaaae54b206dc743226a10aa036c0db00da002c2ca406d81fa036c00580df06f201b4085816d02261e440da9403163a07640cf85c7092a1274113942510b22d8c9f68b8b283e2eca113cba7175a2e2439a8db6833f2bdc31f8af88227036c07e806d02160de400580df0226076400580df02da067c1138afb284e0bc49f68bb085e32d7457782f0844f171c6988afc833f57a42e38af6822705b42bb80c70ce2053c0a9805f1c3a2c3476d410b8016037c08587912806535c33891b914e9042e00580df14f6042ca378a74821729ec399800b01be4c4c89d878f0b6e357c06a8a7d2c0611f498c8a5080db03f406d800b01be0de40368a7102da042c98984cd1726076457985c7284e12745cd95111729042e3c8878f17322d745cd40fd81b6002c06f810b01fa044c1fc857b033e5854a59855f03b21fbc1bc81b508be500c1139591190d089e03d94032c2a157c3c88b1d06f206d4036870f0312089c5fa89df16910bc62f78b610dca1ccc22192cc833f05b41fc837905e234c41b5819f25be32120cfc189033e0cea1b5c577018e053c0a9805f1c3a021c10b871f160e37c219dcb67199d0bc60b685c70f1e4c4c0ec8d3116662d340c4819e822703f41fc810b01b6002c06f857b02261e44a019615163a535c2af867129664af416d91b915710b6e0c4807b17ea2d9c572422788be12dc11383e3230a227439286e10ed1044e1bc811305b62afc5b38aea85b70de408992bd0016) (ReplayFast.packedGroup 6 0x6d41fc92bd158206240ff807b23c6227444f88a50f6e42d43f68ae50b1e0d0c56f8aa3227616cc8fa41ff833e033c0da83f915824af400580df0b2a29f42bd86e10dca2bacb0a87912256157c2ba82db159906d6067819f0016165453e80df00da01140be8ab32aee07fc37481b51d4e4da477041b5819e067c559800b288201b4022845108722bac1a28acc833f033c0058595033e1c2c06f806d008a1c9c4378c1514ee15d4b0a81b514f5067e00585950ce219f40cf41b58bda1a445f3419f80da011403d870b0e4e22943f6825303fa172a067c41300161e442ca8671019e19f480640cf882606d40058791280658542ba859501be01b4022816d03b2067c5808bc5092a127491280cf044e17649f68bb2844f089c5c945d9a84a216440b91ad0fa231945ca44138016165406f806d008a17643298bb902da104c266931317560764a128afd10b24cac24e88170fa22e62209c00b0b2a05b45dc806d008a131c20995eb07f22e340ec8afd178a509c5bb8ca90d7a0d248a2467d80da0d6402246538016165406f806d008a05b4338807b06b23b24ab68db08bb301b402284550ca61764005859500da011433883591fc91766036804508aa002c2ca80df02da076457f942717661b945b088630fc21f3c45a85d9175a15dc338871e8bb311549a985d90eb5194e005876c8c6718cc7a782af1f8918ce16482b71e1d18c6338904c86570cac8ab462da07e0b3472d40db802e036a195c32b05920b3470646278a720524299461f828a23522fdc6472651172e2e58f3322223f922e5c5cb05760b2480345cb9e9e0b0c78e452780da4bba26ad0071fca0b3471944d3802e4942247c2b71f1d11fe79c8f5905863c821f1c06d07c6011200fc3ad003d108e228844515a9104e1d6844f06750f0602281a726fe0af21c4cb3f03ce297a1b7d33b2ad62d1a1a7d0a3232e4e420e5d32712fe072c84f40b9904e02e219bc3371e7638541668f5a866f194c16482c71cd50cae7a582c71cb90606348818086171a4c3488c8485f31a4c3488ca083031a4c5a640a986a211bc5aa407583ce23fa013c71b03ee07ec257819507ed007603a863303ea009c00a862103f6172c0bc83c10dfa009c00a80750b9607ec0fa8179078200743c582f8803b01d400e896b03f207ec48780a9126a05ac229843b133226040d69126815301d400e867d121d007619b832b05b200740f388f500ea079c00381e31191007603a85cb03ce0d04013801500460074054944b23aa2424066c431061502a60f38181068207e40fa8015004602a42c185c521b20d3c48c952d019a069a1a7c1e7119207e40fa80150046505c41581a70986033422484310a5a2494a088908830301d4a138919015255549c48914815307d4013801503f6060405483c0866f01d419b432b80ea0cac19bc99f03ce24aa195c1f903f6117c2128075065625ac4c088dd121d0cae0fc81fb08be10940f3846712110b660fc81f5054f0b647838044815318cc310870080eb18cc0fa8027002a18840fd80a900ea0a9c9a88b6d0e060f02153c4cb065501d6153807485f318cc3108e7880eb07e40fd8425015201b4022834f00ea113c484407583f207ec2128b6b131218bc31480750d72256417c86a51f5901d60fc8b6b03ee01d4a118335066e1534b0a407583f207ec212806d008a07d400a801d06e60dbc470894503fe020403a8d8685f307e40fd8425131218bc0fb86290d722564352903305f23dc21a7c0a900da01140fc81f503f610e4195834f07123c941598f9e87130d3c054806d008a10e40fa8027002a104c79684cb076a2db476b434f815201b4022843903f207d4013801503f63e6c78583b51d7a132c5b6432b80da01140fc81f51e0d02a6036804503f207dc05482a70f460cac5b5834f06e6508c07c8334869f25dc31781f90c52255c35c828108f63eda195c2a70f4601b402281f903f625cc3488f9e854f131c036804503f207d426282a6815323641c4834f12ae537c4b488d900da01140fc81f503f612744818cd3065610fc05493611c090d3e211834f12d2123c3d1442391b20e260ef8930869f01b4022828106572364036804503f2240c669843f0152387a16fc619189106ee05385268367005c0fc92ae81a32a4c0f38c0c819f462478340cb8e7a5712055d15929961b743b34029858e3c3a012c519015a1a540688e46803f113c0b5401792460d3c06780ab03ce005c0148025003e032c93e891e819f2634055c34f019e02ac0d988ed0376266c03680450c62187c37d89ab2bda02b44aa8e68836702ac06781b3002e00a4012801f284e503449f41bb8156033c0d980170052009400f81bb284e24fc0ec80ca8377033c05588ed133601b402280170c3e0d3c4d595ed05be42aca5c40cf819e44dc6a980cf837618c430f80ab0df6005c1959075069e263c474806d008a033c1af89532bda404416f836f043d0cae1a781bb0c62187c05586fb131e01b43c78953212106ee28c86310c3e02ac37d8017065606ec036804512a64244828878f20ea57b473482df0582087c1b79010865714640dd80cf8c3e02ac31686310df6005c012806d008a254c14f90511f9e0ad47349091019e1e3c83a41bba8de265a065c0ab002e00a4012801f124e1b9448f40ab8366134c00b8029004a189c30f801f0196)) (q (ReplayFast.packedGroup 6 0x1924dfc3f5269d26f62cb86fe937311948df49b78e360fda4d7c1b52b6d26ae03684b69353079c0f589c088b72a9c0f38c4c88b3116c0f38458934b1a0415044d39322134c07a84b10401134e98989910efa269407589a9134603bc0fa872505b64c7402a82dd0286134a4d4c99103ea26a402a897a93531df416d49a593221df41004855935e21524d1c681053d26464c893128d1318ec344499f84de2562250d127085612849c8499b835a12946f149978dee100a4c8c00b13211e363c6806c93231e4c24c8990932712140e7499192f615dc30085b703ea14ec29993290ece179448f8815079a073c90180ef0b1d1266aaa87bc8927124c24c43438c4614441a1498f900e087c994947480c306a40a78151250201842c7485590aa2b0c2208ad487af0f5c6419202931b00ac4c5c3d1078a480a42ac44b08662b2a409c6e1214d1f6642a952c854b230c40987d8804b0a9401247b7854a1eda442c2a511092626152945c87830a941e040cb854a032a4c1c2a5271525fe1528f768e830a949b24405854a1012022c74100890e46152839092fb35dc02245ad8b5a01121e1c2a5078525ee5c780448dfb1bf402248b3916601122b9c5730089174e2e9804492ef287c022406d80da01124b9c2a5248925beab9804492d70a948d346af8d5e01124b4c2a51b41259e152942a92bf0a948c14959854a4f424abc2a527b1019e15280668e8f0a943a34955854a56124a9caa500892546152921e929f0a948804947854a2d4a4a2c2a528f524fe1529356885f10bc02249119222011249ecba9008924ee1528b26924324840224939854a453249ac2a51b2524c61529456925f0a9471548c5854a2312495c2a528e1249e152946a871f0a941c74923854a380248fc2a522d5246615290ea83630a940d84917854a268a489d54f0089243615293f8920f0a9498541ab854a06aa482c2a52929240e152898291ff49d402248fd854a262a47cc2a51325100615284008f3f0a943cf48f7854a587a47ac2a5225123ce152964e91df0a949b448ed854a4a5a474c2a52259239e856804491c30a94ae748d9854a571246bd5e30089235615289a491a70a9497548d19da20112466d549008919be33780449173551402248b1854a525a455c2a5293908e611c804491370a949e94891854a4f32434c2a527b5218e152937690a30a949ad484f854a4dfa422c2a5272920fe152926c90570a949ac481d854a2f4a40bc2a511a5205615292ec901b0a9485242ed854a0bb2309c2a50c25201e15290ec8fe30a9487147ef854a42fa107c20f0089085e10b804484470a9411142d385a6011216ac2d5008903260648044859f0b3c02242d185a20112148c29100890a5614a8044851f0a3c02240c181820112106c20d00890876152821c843f0a9410f421b854a086a1bec2a506f90dfe152837e85370a9414d4381854a0e021b6c36d0089034e15280d285430a94150429f854a0a7a108c21100890b5e16b804486ef0ddc022436986d20112146c28d008902f605e80448187030c022429385260112012c115008a112c01242bd857a0b861708044818f031c02247e18086012c6e1819d1db90cbe256832e8fb311ac98747d1949600aa3e3c66501320a9a3dbc145234d1e8ea278faf055a476481e478d87fe1e163aa85948edb0b0c72f4755854a309a384c7090eaa401a384c2a905863f12243c0df08fb1c2424382c105863964734858d1bf90aae714847d289e37e41558ebd0b1a3e923aec06d110a4832243d42f059a257a23ec47d090e257a3adcf9f056e1d6c2068f9c8eb741747d982b7205d1d5615b8f908e4b031416d4009a2120022384d44f1bf20b1476e903d0b1a4142381d0411e620afc7f146ad8d02033a00bc0170d590dd600b83748b5b005c2d640ff802e03fa089c01702251bf600b93668dbb005c9a646af802e2f3233fc017263d19f600b90b28ca7005c427442f802e10ba31ac01717fd176e00b8bf88bb3005c5f14105802e04122c7c0170bb5132600b925a893b005c9994495802e5472242c01719f9114600b8c688873005c6394413802e46621bdc0172a7d0d1600b88aa8687005c91642e7802e44d216dc01723d9094e00b867e844f005c35741ff802e47420dac01722fd067e00b90ba819f005c31a402b802e00aa005c0cf033e0dec00596150f220524338904d0ce206f4732400b819e0dcc0da86bd033e0dec03680450ce2002c2bb914708aa310c84182c9056e3d447e390ed134a14ca005c19f0016037c0b680cf06e606d435e837b068201b402282531886089c0ff8693198a331a129c69108aa479a113ccd5199e310c34992d483ff3be48279101037a399a0dac5752c2a509c0cf80cf06e6002c06f81ff036a07645a741b580da033c2ba961500160dcc0ff837b0ce2509c0cf80df008a089c0da8a1a844f17bc22a82e6836b15ac3499076833f033c1bd837300da06d40cf82270aea509cb0a867116a641dc84384c920ba094c2428d991535094e2b58a5e844f06d4067837b06e60d0435e82270f2219c495a86a52115089e0678373033e06d41bd834100da2d4c35e867121061a9495a41ff999254ba0dac00b01be033c1bd8a7d068201b4022807b033e2b7c767856b0d2620fc284419f819e132c98940cf8016037c2bd806d008a1654067819f14fa) (q (ReplayFast.packedGroup 6 0x201c91e42e58c0a15dc036853105ca13140849351262e1654338863326a21654044806d0e2a1d0447e8a3d078a22bc76a875b09372f3c81d42e58c0a15c42bb861b0b8e01b4293833b009a249c2ca821b01120fe498b84cd1312126c51e810f16761c2417245278c360a9c29384cc91cb3a7474682b71cfd1e1ea40806d10a21e1c24d895e91bf052493845538aa6237c67883bb1a05237e1d883af19d912e60f384b891b703446c586a8919f108c465c681054d22be03b8ee2902324940f389988aa734b468383b519e912e69c98443147d10f621e8453158510560f384b9139e1ccc21b81e1271e10542a9881113a1154e0f38553139d21962e28c008aa71c6c0ca8d5f0392432c8eb85532c31105625c81e7139e07849c784371192270c23084150e1e40dc9af89710392171486c867f180e1e4c26f85789023119c3c990368f2315c42f5457d80be00aa268c7db1385068e0d188e503ce232a0d1c4d111be232c2be88eb00da1a4422a905307f2068a2bec8cb09a2237c3c8857d102241322bec06d089e0fe446d44d19196233c47885f90e2621944758189099e15f42688799216a16444d681c890cb233c47885f9119601b42be84d11466219445748cf8b8e233c0ec88ca8d2b095418c83828b0f247c16a41c1a1ee11620bfc1c104d20b543a083c5009a087c30d85870bbe527c3b388fd0b061ef40bf8d4119de037c42a417f83820b54134804d043e186c3a083c50b0e26240bf8f7f056e34fa2c3c5e10bbe10b4214830f219d070650a85830b12161c8fe81c08b0f161c2c192e6838317742c187bd142a14e42f085df0b0e16240e08695104e0e9c167939a942b0f441e283d3038317842c187bd0bbe177429c87670d2a01b4167817f085a295c0e08a4b149a350c50a8d3708222b120e0c5831a82070469a8cef08222b2252bc5830f7a297c0f38cb5197e326c60f8a5694bf160c3de8ae72ab22b2c52bd11b082234ba529c1e715b9293e5278ce519d20b0c6714a4f949e33fc6924a4f85820b346954a4d8b06292c3a7911b03b907066748d41038233da525ca4b0a3a35343a78d3a949733943a78cea8d2b177c3b38a4b0d2a446c6778a4d059a33aa34ac58303ba2b9c569869508963502525c5df0ece160c50a8a4d01be292c0ee4a4da23633bc1668cdd0b1a339a525c58303ce02bc65f845519c9285667c8ceb0382350a1a6c361069a2a623acc1e92a9a2b4a3a2c7590e89281e5038a1515b90aae21284c505552926036822307fe087a155c2d700da487402a80510556037a522c3c7299525e62b8952f21b2332246cd31d0dba094a163c78924d623620e5cf3f1ca20b1c81841ab91aa06ac4bc87ef0395290e2808e56947b37646e082b71b4d28de3c7800a946b288c823448d9d0239f4164848c9463453c516ca2d056e0b247864a2d9f860abc7a54a2b9b060adc6c7448d891a3a02514ce5d056a3f0a512d27100d9288e3bf8e27059a3f123bfc2b7056a397a158d3150f0d00a61588029056a1dfa1f1c00b0486133424d83e2940f285405689ce93733f3482782af1ead26a6733904f058e3d5a4cac1810d261a4496e47859a8233a41638d0a8eff0abc707471791aa107414d46338c66460219dc06d0b8a1d541ff833a8e2b01b41e9878511090a6e46a88d922d20a6a354c0d11551175e354800a8b4b037c62c40298052389a245c48b1ce10ba610d821d00264daa16dc0cb0ec90a0638a8e0b15e106860d08a0701a2303400585c70bae2c520d0c1e5152503460f3877f26be26a41748195003a079c25c80d115661f6c22d84670e6a0b6cb0381d103aa2a4c2f280d701ee0d4435281a1155a1af406187171fe62aac0a1853681a306548b780d103ce119491c82e9032a12e422d96071526118c8b08447132a10247d1828106ed03460ca916f13720ba425c85a52c0e03422d2c4b908b60d442318fdf0f1652b2174c1e7095e12ac549845f0b4a2ab4a1381e705d116960f385a515650d0e30d83428d5f0db4357401783f2005a05dc115017512464f084908f93129c3e4480d8eba44ba211d385054d0e462278422819b119c066433b872224320d1c791067505660d181588e8f1d1c0364027804e20324e6c0412a8d07de0fb89cc8aa307e42a842438486002a474c8e900d90b5e97a82d6944307ec36d80ce80cf019c03648d78cca235a50fc5651ae5286e92a92650579285e0f088189403330c5008ad6942705fc50982a9056e34aa509cd25055a3502505c1e91591083e064820e9413045462581e7280928160f38455089e316a4f1c1e713c50196287806494070eb48874a0183ce443c62e49fd83d626ea4fdc453174527e653d844914e527de4c487f10c364faa4fac9f51a02342c1618d0693eb27d415d82c91a5527d66a082bf1a4927ce92b817f1a820acc68349eb959e114c65a49e98c9e4fea4f1d10f164106ce02f81b282d305a464540d583ce03524f0c1e713c249dc551420f841e0b824f0c4b908da11bca1f40d581aa29e24edc9db1ffd277e2048395080d27664ef89e113b236124f0c2bf0586361a4efcdb31b1e0aec6e149db85923c6a4ecc2c91b55275603689d396322f024e6c09500d200aa4e2c2e7085927060f38a9a8d5b16d4ad345518cae1ab221fc26f126910ce2a8845b087e10cc554406580ca2ef4041406580be) (ReplayFast.packedGroup 6 0x120e56b8ab709062972519c98910a20af2515d05b20b214046e44a278ade064a512c8630ab128666a88d551a511d067f582c51c95086e51b821a86771bbc37980ce8437086c265833b057a0264036895109960cec15e874100d91fc65bc87f08f1b445c2e5433b8436132c036878d100e221447e8a190676121a50cca371835121e243806c942b1a0487f4a13858235ba506c2c3059a35924abc61b12ad246616182b71d75131e48c84c685530aa46d440ef812a20fc077802a93cb3afc1548eca93b71c244a7d03f0d8e3f9210dca37043601b426582dd054e49c486c85311245086e2ca821a8f47246415382dd129e49543d182c305523ef42c68ebe898f568c26390109233568c16182a91f9d131e15b8f968437132c16e82a7009a01b410d875d12ae284c26383c5084a042451b94cd012e24624e3c3d9003901a603494ce857f0afca5f447f8fe202e44c442bf88fe0b2415f8fea8e830f0c02784cb00da506c3a049b99fde4174361905e8d7f0a8c35f92fe936f09247c049afa9ea1cd464d49ad8ef6548a4ccc27507091e3e3608f5082131e3c08449978aee2fca4c7c2770709088e02686490445254e257895282bb05749aa4789836a1e224becad328da2b3a4afc00321ea381a4a9c195136d247e265950491e3079c1a88aa091d723ac16282c120a523ae73582c31c99233e68b89ec90cb0e2400389d287ef0fdc76983bb1e510fde1d883af1d55005e0d684a50732005c215417198b62b541fb8cbf0dfe3ed40b8817d28123b84475919487ef2b5420188eb10ca4fd438d8465032a48e4257840907ee097412b8231119d23ae56a87db27e90e4650283910d51132624284c88eeb012cae195d508ca22ac2f48775094e235245bc09f012a0b5a3f4c91f05b90cbe1ea8409065e0f5437f84650b0622dc47080970096007447582a70c9a095c3f448eb86e242a41b448e1834e0b7440a836929a522de1ea8465003a22dc40a864d29a6095c028828f0fd31fa420148b787aa119447088b7051a4564147832f07aa1bfc4de801d06260ca4192897d0806238e1a289b691c30f5423288b707aa119419794a706260ca415e804b0eea262245bd50308051fa6256837b068a1b6c4db432f8f160f5439b832f08051f6612b94d28f0f0d141fb47838fd21ed49d74703a47a1d9236ec1e5003d1b268ef857117e649822fac35f06ba064a2f6d0a701550c2e1858f3c897317b44f244179aae079c4a342f58aca32ea13fc70313b60b0c15d8f4a81ff03fca47802a8327274c00fc01f04fe29044e3819303922d7451f427f832607244e382f5147e09fc3728b61216a227c8f191c484ff28bc0c981c9138e34c451f419384fe064c520427f8ed6007ca7b41938b8a064c3b08a26832709fcaff84a9035a1d0c2c1884b22de25fc3ec93270326254a13fc3db04fe265c3b142f583921d8c3708c47144e45844e9427f945e28fc38789c704fe2bb40e4427f93a628fc2e2870f138e17d4471935123ee4afc3708a192a1e05dc3c98b1f04fe283451c952d101e28ea00fc9c713a6105c520870b05ea4e4c3ed873d144e429c37091e3113a227c5b190b50d9251cc00f81c929ce286220bc78b0ec645849a886e1144e311c0e442f5938e06944e9870b0dba28e42f98581147650f45b381c9144e160c2e284b9032a105c9468c1d2a820bd236ec76b253a28eca9685710a1e16cc2ab810712f112e686c85190af217148b68a410e16157c34984b91432548446186c902d610ec51746c991ce1f6c50690c9144d12e62e2916d1482238c37b859f02ee05d485391cb0dba28bc0e78b67032a289a17ad047037a397a13fc40b0e961a3c4e389b1116e223c69881c913a64d443c990d90abe14642bc86c904fe137c36882f5141909fe26f8a0d21b2157c5178a3f0e661a3c4e384b9034a09fa150c2a106da0a8a293ccb30a4d1d6e62581e700f641923a4cc1127824dc238cc7650e2b1cf447046078ebe1d222e3d19d14560b241578da88abb35bc1648d628a530b247094527938e02b456743e3a46226ea1b9c1f9053226ba1a5cde3061e449a185cf75049237220fec2c903fa0c342ae41fd83fa18ca17cc45514e50b968de89b88397072c17282cd05923822172ce3f1e590ac6026898e8557201c29d42438112312c00241819e6640ec8258edb223a57ea084c06d05ca042419d859504861314158860506ae237c084833b00da16542948243098a0ac4302871505ca52cc2e382f90aea0dcc1f182df06961a0452483c51c420aac0c08a3485f3042419d806d0b2a090c26282b10c0a0b941bf86b50af1060617c830b08ea06021f1c109067601b42ca86050486131415882e52966171c1b9857505be24ec51a82e9830207644a3424380da042419d859511fa0b9492a8715090e01b4084833b0b2a23f417292550e2a249c293861b144a01b4121898901be1c243d1945282130b9408482bd07c62892084c06d098a0ac49a885950212069c3c383130b6a1c6430390c10aea0dfa172c2e905ca149c475875b0f0523ae17482e50a4e0426036810926a21654457c6710c651e0e2eb82e905ca149c1e1806c8eb701b402594dd0e83165433885ca8a4f013452442e980da149c15e82dd06761ef42ca8539247a1d1ca5183c505d1149e03684c505624d44301931710a216542da81a70f06)))) (q (q (ReplayFast.packedGroup 6 0x479a12fc2631edd0506122825f0281196e0738dc3008203bc4cc40e784c23a3c79a804107ee039c24cc0e90709039e1688fab01260c0c8af87f30fee439c3da90470932081c81e8c7d208214fc073449999c2411a1fbc041099603ee14c83ad01f618c2130ce8f1e6a391c15e81a7208e12646e180ef022e01041fb82611ede0c1c8c543f780b2045c04782e3061e0c3481883f71edd126615e84899a26411a0b4c16913dd0fde124878327590cf602e83071f250bce324904682832dbc7b7404189320102074c277208d01060a08e8f1fce010482782f3067a09141fb8f6f16de1f8c3eb80e90cb63cd4153848904fa0264362904118fa40f460c829f040d199636290408cb70cf4304c271208d0fde19e8265208d0cf6823833d1ede0fdc6e184899fce010482786c52082051c074c0e905790fde0a08e8f05e63f9c020904f05ee092c829821b07ee26aa19ec2f302823a3c7f38041209e0bdc32e823f222a4ed489180190c36370c79a82a7053e09344d542f3a3ce03a479a8041208e0af48278fe70d8a410463e903d0c86051c6e18033049a050474782a704ca3dbc19e8b6f1be61f8c1d68c192b921f5c4c4820681d342e4823404180823dbc0749123208d03a60208f6f0cc23f9c16c81411d1e0a9c15e88cb064a0264748861301860a8c036857d01d20bccaf084a3206103a60208f6f054e430c0a0857502a101067f381411d1e411c07484891e6a0a9c15e80c70cb6182401980411b864e0c81e465b897e414c818852586522852244d04704e20d5a074d0471fce03a412582471b86226c79a40e9a08e3f9c0a08e8f01d2370c44d82a7057a232c519886323e20ca48299031043612fc0e3827b15e903a6823865702823a3c7f382ef00ba04540398151029a31f481e8035033a3b744938f35054e232c519864310c6102c1949031097e071c07487d504120eb43ba865b0d6d03a63d78829091203a43b5853d0d6d09ce3228a20828309cc0a08dc3027a126415e90470c9206748868edc84e71264829821b04e643643de82bd009e22dc1538a1b09da4984297913b008a186c2da88450cca27dc14f95b70bd509ce82082732079132607b80f518c109ce24c85011b86411c09c867104e60af224cd529208d109e24c90f287af093482388691e69088e44d8222858f051c87982bc8447259c15341c384963dbc776904681df086c82940af815e0d7c0f38192815f13242bb82c7018a029c0578b0b10aa079c2e292670bde16dc1a082d913ee0a9c3de8a8f1472088c29281cf163e03bc1eb95a3084e16340d281c30f9e22ec1a49567186114960f389ff1a62221a264c2c7015e2c2c42a81e70b8a499c2d883410992149404b8939134a013415345258b6a1e042fe8d5720821b1482744c98682179c39f88ab054e4a7c3d142c7868202bc47585b50bfa053c40b82dc815f1d0c26482c7015e06340f385c524ce4c4c585892f12560d0415387a3009a320c4e244c9815e0b1caff80a7031a079c2e292670f16149444342c7815e13242da85b110c61c5c16344c9815e2c2c053818d03ce47c426485c5110e07a4292c4550a2f05b429244c9831a47c425380af16160d040f387430c0215dc09e88872702355c4a28a1b08aa3c5c7479233207902be58580af140a11541a0818d03ce0af41ac834905f2145c61840af8682079c16e82bd09921d0405784171c8d02be1a082bd015e06340f3835906922e7461585178426145a3a0c18d0aee4e9429b8055100e235428bd4210f9113263aa8fb50dfe1d04828418d92fe274a013c0272bfe24040d684a90e86160c8a489b30bd20e6446a86850992137c603851681c306340704a37917203421d7cf1b075e3f5a1fbc35d281d0d6e1fb835a888f21140a8443da95a111c21e46318c6201b4338908705920adc7aa8c1b1f95088e1119047055a28dc7d44a39a07a0ab47d24a37887e05444228492946b079cac949b7a63a0eaa3c2c78505920b3466f48e991d23f441668e2c91d30ad415b8e6a8c4f144431348b19bba26dc7a9457d890a4a0204ac043012a15f226bc26f09ad22be84590870d864032179c2f3038e12fc58b443d887a465456a481d8c4a18743c6c1ff0ecd1c6682182c91e991ba60a2838484174bf410546df9bb200143608dda8d0714c402788b0899b29d453b8a7b191a29f223fc26907090dfe10d95b48533086c9a886e900da207410d806d066e086c9a886e900da23b414c8595115e01b214cc06d0dd2133410d9351003a026409187190dfe0a644c490cf0b2a0c3430186712882516c36f80ce85331a0c10d935100da1334084800b0b2a13141bf8299061a180c23f86ad2881133610d93510dd201b42668595043a28d4153809911d21e340364a358dd201b410d93510b2a087415e4a0782c617a214dc02111aa0a6c3f781af0bd120762ca821c8dd3086c0848a350c9a19240368755001628dc84680df0ed21ba4036927101be20743728a071cbd28de0848a350c9a1da4324806d11ea1d5400591df211a2f0c036835f01be1ba43728c6718dd28d610d8a350212002c0368a370ca228e493885310c0928e60cc806c946f01b40cc93510c3601b437f930d131218ca51ac21b26a2571a1cfc57709d50e762e2828d11a245241cf839d26963dcc6d188e09453390c51482cd056e389217cc2f91745) (ReplayFast.packedGroup 6 0x19e0208498805f00bc7f3808500ce010c0208091246e3a3a048c02f024a3f9a033c067005e3f9c000904f1c8e0b7408d90351d1d02160998dc280cf00bc09b8fe6806f0c7cb08403384d20e1416a402f805e12246e1402f8002413c09a811f20823a3c18f854d18c2411a000c02f208245c4000804101ce09a40194001805e410401b8e47026200cc0338dc300da0004020808504d60f8a042c02f22e5019e0179041010a3dbc8b88033059e019c7d54085810a02447f3914b005e42648204091805e1992042c0371c8e00bc820800100661a640208e8f011e14fc08e833d1ede02146e18059045a3eac1679170810b07d4023825902d100de017904100660b548b8402f805e370c01b8fe7026603bc000804107c61824019402f81de00cc137808500be00dc0178d5b05b9021601b802f05ba097c7478fe71f560bac33d800100661a6402082250caa0ce4795826f012100be01b8fe7000200cc04282d31c8e02547b7865504de02c47478e110236023c3f187a9005d02c6023826f212d0256019804104b6411a042c03304de0212048c34713cd021601b8fe7010a04bc0928e47122e3a3a042c00100820f8a01bc0ef006600dc167804108fd00de01b8faa805f0004019804113da079c0174067800200cc16a841f0122391a01bc0371b8600cc13480ef000200cc020838505aa391c09483e2806f00040198041008e09ac0778067070a391c84b8e8f023248c4048803322be04643fb8795005f02c4001803b0a3243cc81e4001848a010401b802f01de0e140428e8f00660b3c7d5915f0fee1e5418180671c8e023c08c918b012a000402e80b11ede079c18a801f21ae40c204ac245006e00bc0778041010a3a3c01980671c8e04641c282cf1f560c0c8af87f70f6a023c07281c513a500be01b8033024200bc1678faa805f00cc01b8245010a3a3c04a81211b86391c017811700b201048af822d0fee14f429f8795208202d428c85788243091402080e781de0e1204ac04101cd00de0428e8f048a00cc0208fe7006e02546e1805902420f5c0d1904705a62484324910d1f560f1476e81f10126457c80f8031028102561228041011100de01980951b86011c0428e8f1fce391c08d8245008204b40b784d729aa0f1476e901f0372055c0f980370236068c04791430f56003402b808082df0bcc019412d9806391c7f382450082256447e880706aa24d423e81c92aa203bc2934095810a3a3c7f38e4702360b7417b82450066010402c824b005e411c7b786490cba43548868095043e08741aa800f278e0fe40c940959dba09140428e8f1c8e023c01981f50d320104036918b051a0a440678095078a0f9c0814095a06201040d1901f03e6055c3cb87b101ca07143a48b7f21b502161228033010a370c04a812d1fce070c16e412d806602146e18095048a411c3368041006603bc1c28dc322963dbc02d812d1c8e18940b782e306220c6c7d590310cf6024414387f30f3608bc1ed83dd203e0f149918d1e82df188c01986491b86452c7b7805b1c8e00bc1158fab0cf6024417e820302dd08ae49d82ce84070104339416f8c4a19248868edd22963dbc0f7816f078a347c14c801313be0ea20b7cfab203e10947cf81570516256c3ce4141a2261fca04ac245008202547f380e785aa0fdc1c24095848a092c82391211edd02161228033008201a602f80470109019e07786e905a900ce79a80e700ce00cc12280691b86017c04a82bd02de069a04ac2451ab501a61268249028100ce01982bd054e019c07380411a8208ac04a8f6f00d21f840fb40698ff6152c03481cd26390256115820300660af407382611b86025487c426180660af47f380671e6a098c99a40958066080c11580e705b23f9c15e809520620a9c0338d412456152c0e6409588be12fc1308dc3012a4c7487c422b840600cc15e82a71fce0b6403380e71e6a0b8c1918327051a3dbc81884bf04c2370c04a931d0456098e3f187d704c508ae0208fe7097e09941308dc300da08ac1338af504f6411a133c1db254d0996036836713ba28bc40084750f3608aa130c1330ff9080e0198fe70082414c10d85f4806700cc10180ef00820e02096c6550259080e0198041176a411a0e6c09f039a107417840339e6a0b8c2448dc301ce0c5c7b793ad0fc61f5c019804100ce0c440d38263040640f43218209075a0a6482382770f3d080e298804f12e5019e07380671b8645cc13a816f283a069a0b7c0ef00820c441c141419fce04b6823914b1edd019e83480670cca3f9c0738f3522963dbc1248141025a3eaa0a0c24900da00cc00487d504060eb4a82412d84ee01b4820804105a2391c09683e280cf19947f380e70d3201048348141062209dc0338384828301040d38277070a132c31840e781ce3f9c3328e8f01ce3f9c0a08dc302423cd4126803304c20a9c04c804104ce1a0c81e864304ca3dbc6f9895100823b740b7941b039109960738fe7208e099402080ef1209099e7f38121049a016417b82630faa1f5c88487ff21d20d9c7b790471fce12fc86a903084c7081c8238c7d207905060738fe70cca098402180e7054e02647f38e8f1e6a01040a08f6f00ba091c87487e30fae098c1038be92079098e0738041078505061308267208d039e1308e8f01ce370c32d82d11f56457c3f9879b0282)) (q (ReplayFast.packedGroup 6 0x477464c84b714e205a451b4203801603ec53d8a7304061e4c53e846b25ae4d4453c4203801603ec3878a7b0406039c0e290dd03ad080e00581fb14a229cc4fe800b095206b4539942723e210d453b81d3096e323c53a41d78016101c0058a7903f629443ed80e703ae43620fdc00b03c229ca0f9c00b0811075e005855f14e629e453d85c503d64f5c4dd857714e9071600580e721e229cc21b8a7a8387208c22c41b58a3a39120d1cdbd0a3a359a0cbc043008e0af20bdc00b0ad105be15e8989054d05a6005816903ce27ea0b4c00b13f1050600589d282130c9415340fb801629bc0f38b8681d3002c1c8406d8016101a01ec00b03ea07e401e400b80da0424005406d843601b2064c671033101b614c83ff0c62032419b806c81bf03a480940c981be03ec10d80c900d9037e1bf806d110a03ec403892311fa121c26280df0282086c3ae8405288626542a3414186fe03ec036880702820f1414c41418e8e14e207dc21b01f504de2df85c10ccd04c616082c50001048609080011d7a0ab47624125824a0aa46d94125856e0b0c6cf41219232279208dca0d1b650406348800081df255c4c440e985860ff2064c8e92921025674382b71cf500de01b803d043602142eb94a90b2a18c201bc037007a02141ff86710051019e81f8fc1055e3d22020c1ad094a10aa01ec2a70236019c01e82a7034e03bc01b809513e60a9c0d380850702064c48380c90ebe025c3db80770b8d00f60338b0b0082064c01e81db1875010615395290081019e15381a7006e079c0748067029228c40f0856514c1019e0748b0b00cd03a615381a701d203be062813b0292555489d85b7039e01047588a8e81d300dc58581e7012a0a9c4f981a7010a241c1c080c90dc21bdc3af80970f6e171c0f5819d033627440e4870b14d103263b391cb214e1ce45ab83ab07b21c3461c8120812b1a8c01b4085812a0a9c042891f008102569898085853200dc153898f0c6500f6033936315ad00de004878b006d002603681a7018e03bc042803d0192002404a867f13a502560fd89c6807b00f415381a7018e01b41c1403d834e031c03689d3034e03bc0748009010a1d9c39c80c9018200f41ec83fb136d00f68e5801d0079021615381250dc203a41a081a7018e01b40988085032602541fd810103ca2b0c9608ad682630a9c0928369001203a407781a7018e01b44e9808503264c74877812d00d60794718412d83ca1aa2035c06b1aba3b5a092c1a7018e01b44e9806d080e069c06382a7070600241a080c90262025433f91d70f9619c4092812d063e18349ff413180da101c0ca81a7018e002406494a503a9039e5c881e714e101ae0358ea907623c9a035c3bb10b500f624281d0806f1da40d386c90e9614640778009007a1d942ef8769252a4adc07481a70192030406382a700da5374930932913aa01ac0eb9237006e04c40b480e7046a0da43ad8d811bc2371409b8d9081cf01b45ac8c0f081e0da43ad8dc480d701b40ca84851f1618a40f390bd0c1a05a4098403d9dce3d047dc9037026e418a004c06b256e069c3b486c901de537493080e9018e1464153814100da1d2c098816902de1eec004803d00024854440888321c2439c8af898701ce3a4a004c74b1df63bdc90a837911023ae40048249048a45da0b7c06d0e963d1c7ad868911023d54870837922be3c1473b800901cf0c6c8a9403d80da00f41dd813720e6190c4e687d50fba438441c915f09c23a8c18d80e70e8905a682a8f5d211e04dc77e41319f6204c47e94141863a1af2098cf131d863efc7e888330c76047633b87de80d71e2c03540e79a1e0e0a035c0e700d603a40d380c7054e01b409884ab023904c603682a709660da4203410198f6331464040e781ce069a035c1a700d6039e03680c713a501ae0d380c700da236c0d382a701de03a43c5809502620504036878b003a0324063809501ce040425986fd00d604c406084852bde0fbc2a990cb0cfa021491185fd144e3bc20a0c1a7003a0a9c063809501ce1bf406080c9090a03a4077806d039e179c8e5868721de10242018085048a0da413a825d032e289c60784f906b60cec29892231dd639b475b8eaf21363b02092c5bd03ce2e946628b9e81d303a485383c9224e06b437b81a701920a9c92f8a8f0abe2c2c04a80c700da02140924137923620ca098c31d12c903a639e8131035e069c2c4919301d104c685381a7018e01b44e9873d035a1282096cb0b01090496092806d16160d040638085032630ec36793a303b622242a28ad0824b064c61d81db1fb903be07781a70192048429880b527f605ea090d0d90e1904761fd838282372c2c04a40ef854e2c2c04a81a701d30a9c06389d501cf006c0d4932f03520c6c98e40b5a2f605ea058c06d06d2090a04ac5710a1e54bca968979063e5622042c06d018e274c0f383410192031c0f589d1119233144e5952f12f20c7446c4067a6024a745a14041834e18cc063402f854606d46e9400180020104077802f032500060778067010a2c2c22f8001008200bc077819303ce2f7c4e8408581de0004042904e8123086c3c94085912e414a033d031008212fc7f3806701d20e0a033c4bf1fce00bc000904f05c60c7c18c83131d1e3dbc7d581c700ba024c03380e50f661ec43cd90fb10f20a0c3078461045d) (q (ReplayFast.packedGroup 6 0x1c6c2b291c9111a567441e8805107646b403b811509620284399840b000a090c05888bf07f615046e5843d0ead039e0058b0b01aa086c1008cb501ce31fc949800b1616035410d94272c1632ec0ca93ed2785039e0058b0b01aa086c1008cb50ad625b40b888112386227444f91ad108e079400f942719764fb492e850d197e1a9c55780e71861080600580d5040216dc0f2913b003d08060058b0b01aa086c050840b046a509caaa8d6b227615dc65d82f503d216d42fb84f30af6484463f84af2c0e586410086bf09923f0438f840f20b508d60058b0b01aa4a4a115cd3103d1086e10d81e91a62028210dc00b0b8a4d4406a8235003e0654a13822b0436028403d80250496245463c8cb10bb64d743f2424ba1b2157c2e293cb136108d603b822ba6a217140ca800b01aa1b7400590d90abe509c10d80d5045632c424b8c788457028410ec443030506560ca84af0439086e00580d52aaa1b7206ac0a104561ccc21b821b03ce03540f58d5f13862af42e2955521b22ae42af93d681ab002c06a84af014208ac21b8b0b046a092c0f58565105e462a11ac0d5095e0654050822b161608d4125c1eb082908d60058733086e079c0f58d5f2316272c0e4846328c6171460e902e81ab12bc0ca80a104561ccc21b81e7284e581cb05961918c203542e285fd0e3e357c570422b8016086c0f38b0b157e065425781eb139e509cb03961903aa32ec478869901ae560a10ec0d52c31086e0f38b0b04360874954800b15ce15eca138cbb0bee13cc908421d8016079c585821b124a0284230840b0b8a43642af9521105a087421e87a5098600941b288f10bb6273a10ec00b0142118410d81e71616171486c855f2a4220b4a1d888d124a039c4788aa110da32eca1392a881cf4d442e28b0b0962039c1b685d884371c3c2a180a10436009421b846109860874005870f12e2079c39383511dca227c54f9555100a477454d421d96160284258835d06ca40bc20a827b0d5d086e21b8cac83a346b48668c2881ab075406a81d0815f3f2c2089028814302843e2821c8143087410d81e7015e0284954421d8016086c10e821b015e079c56581e7284e45842c28ac724762ad210dc00b015e086c00f80a11936509c8b087630f164d449898c9718e21b84933890b1929086e05781e500162c2c56a40af801602bc10d939304560794561422d8e1e519a115c00b043602bc10ec1eb2725086e00580af2bfe24041c3821b03ce1f6c10e89c30e1e06248e1889d114a461444783df08d2462c26f828d13960d743488ca4843b02bc0f5821b801624cc6e98699003e086c171821d1dca15bc367888d0fb621bc8e18ab6843b002c36e421b8016007c0f2800b2bfe2a6403b84df051a1a441af93ef15a1080e2b7907c83f701e401240af814202ba0ebc217057902be005942703ae26045618c9709e615940fd8c71032a12bcb059619150e075434c85e101ae50e44d6952b192a0d0405784d30e4a0b820fdc00b0e1e075ca138c97158626043f288c704821a9c9338b91184617142ed41d7a84e079c56384f30e9615940eb9619156a470c45290cd111e141c03987e50d4e2a5c25886af0e62251c1ae8ca483af509c0f38ac712121a64a1c8ac5262615dc269877d28661c944a181a6838b002c1a6802483071a3c00041698d22041e225800081fb13d40c140fb8882000200bc59f0e7a05dc00b40e78016171486c879309be4c6c58f40e190f6062415240d58bc226b2012c00b004a079c070800b01aa00940f3870b01ce2bd4a139287173d039e0ec802481ab002c01281e7174a035433880fb01fa436400580d501f600940f38ba50ce203f40838ba30b062e742ba90d3173e217c07381c5034a34f489f41078016035401281e7174a19c407d921901fb002c5ce856b174251bc26d8ba30f161d8ca6b86e120ce0e5c2ba8b9e81f7002c01281e701aa2e745d280fb174251bc5858ba281f7002c2e2802503ce27b406a88cf174a19c450480891ada37044b187370e8643c206ac00b004a079c5d2800b004a079c06a80e183ca27b206ac00b01aa19c401281e72b5615dc5cf85f70aca13cc0058d4f207e00940f3907d24221e2c07d90f102d20be445c8b7c81ab002c338802503ce03841c1857701aa40fc2b28b9f284e434a070c00b004a03840f3867116162e8c5b885af01fa27b42bb80d5207e3f944a785650d8a4d0c5cf90490eb2509c3be87770c6a2bd4817847901cd0356005802503ce2c2c06a90f081fb002c5b8856f2516173c7fe8571173d038600581e70ce22c2c82690f101c227b41c1928b2019038600581e701ab10d48ae4025804a03545858a7c81ab002c53989fd001629cc385872710de305407e8a76804b002c53d802501ce1ccc0e28d5f03ad009600581070f26002c083802501c215d45398a7d03f611c45f980d483f729443ed8202820f002c0fd8a5113be240207ed42703c213da070c00b004a32e40058a7301c2130426640e194ee29ec53e872d01fa29d434780e081fb002c65c8025804a002c53992f90b79009600580250f2229d2012c00b040629cc97c89bb14fa29ec347856d004a27c410d8a770d9a03f435284b7020e087207ec00b040629cc97c89bb14fa29ec2b780fd14ea1a3c012821b0da108760f184f68437002c53d8a731112222c5b1880511f6) (ReplayFast.packedGroup 6 0x1fcc3fa88090206208c22c874b0e9e398ca6982011bf638f40ab933d28f9040e16782d51c4e397c0c287f30f360b8c722840b081e10447278e3d02060f6c18d831d1bd6398402e8655045d116e72b836d03420bec6f58143027e396c2808d6c84030b3c16a8e271cbe19e477f86db00260ea41d383e5081639147138e4f112a4dcc3a581c081c70e1416a8e450402389c72f846b1c9e103c18087f51046038c71e847108de116410b874b0e9e116c44a8e6288e338f472283ad08e2398c1df8dfb07ce535430e8e3a88e30eb477f83e72499038e72f8e271c8a393c207838701c6109422d83b30762398c3ec8dfa81c7391420883ad06021fd441180e286030c047528e61066237aa237c38505aa39141008e271cbe3bfc731874f08d6393c2078459103e438418085031cc111ae18a8382869f05541c282d51c8a08047138e5f069e10f60e483cb88220f1471e434f870a0b541008e271cbe06141c1415587060e1416a91071cae00d426782210c3a080471381f11cbe19e4722801705c60d3c205840f0822393c71e831b062a0ea46f58e1902aa024c8a0434f9c8a524c731874f0442187471391c70fea208c22c83bf076638f471d83e707b6386402d807912c107263fa88231c8a0eb4071c0e308b1064e722840b082238f41e58eff1bf62c3473183c5077e13da0c2c6791c8a0b8c4388879081e37ac18d8e4e81c319e472280470ff21e84070915b0442398c31b913081c3391407080e38e9e0f4c73140e1875a1fd441187f90f4219e4722869708b218e42088e63079a38f206ac389103212cc2b584db0fa6419c2ba85ae808302449a8402781c63a6200bc193004e005c0f3870f13861f6c76c40178e4e01040e480171db10106454883101aa079c0c2804113a20d3c238846b01c10d3e4548831113e211c44e8b6303ce1dbc26192a10ee617342ea89cb0d321b0c362952f22a22722020c0411db1061606a81e708fa10f4261846908da03864e187db091103560f38141002e1f6c0e489c301aa11f407089d112021f141c389cf0e1e275c68840e181aa11f40a081e70fb61bb44e140d58282005c0e4857b03ce1f6c4e184bd288a58940c289cb0bee01044e887132542230c279886680831d0c4bf893c802f005c013c5b5092d005e0f388c901aa129401389d1002e1cf44e7846f11a20e1c07084d0802f035425281ad0b8a57f449e8041127e11bc00b934b069e243418882bc88df079c0b489ce804f17143a18b0b004e24f206ac0d508fa079c4e8846f16ca2f7a2dac5b503c2035424445b583ce466c4e845af864a079c530459595ca079c19b4569854e05140d344238816108a2a7d27f2496136c0b682f28a9b0b842a5c1d90965151e51191ba8017002c9ba4033801600ca0c6c00b031915160058a348a87002c4be4541801626ba29fc00b131d120e00584828a4f002c432450380161a5220bc00b082d0cbe005832e89f3002c29341938016064a27bc00b0d51138600589ea89a7002c66144cd8016277a265c00b13c513260058a008867002c219438980160e22262c00b1ec1116e005845a897f002c42a44b78016241225ac00b13050dbe005836e8923002c24844b3801650fa257c00b1fb912ae0058cba8953002c9df44a1801630ea24cc00b181d125e00593928913002c9c74487801649ca23fc00b122911f6005918a88f3002c44344758016415a230c00b18111116005896c8883002c7c5443d80163b9221ac00b1c6d10ae0058e30883f002c3dc441580163332204c00b1aad101e005843c880b002c2a7440380161e7a1ffc00b2a190ff600588f2800f002c00343f980163ed21fbc00b20450fbe005889087c7002c4d043df801626721eec00b121d0f5e005895c870b002c1c2437d80160df21c1c00b07050e0600583808723002c640437f801631fa1bcc00b196d0d9e0058cb086ab002c62a434d80162cfa1a3c00b18f10cf60058ad08673002c62b4337801632f2196c00b18590c960058b408647002c63d4317801632fa181c00b19690bf60058ac285f3002c63842f78016325217ac00b156d0bce0058ace85d7002c56a42e180162b5a162c00b09690b060058c30855f002c61142a9801630aa152c00b185d0a6e0058a988533002c52e428b80162cba143c00b166d0a0e0058b1684cf002c5a2426580162c82131c00b18b909860058c3284bf002c64e425d8b120a6c169425b90ea09f4012424d8016492c38593c5287d092e134880684870a3c16e42358016483a096c00b025908060058385059d074e0058ac703ce325a0cac5e30ec905c600f80d081cf002c20140d1801617aa058c6b1094e547c48840a1888a034204ec00b013a007c68e409d8016007c99f40658aca13cc382884d10a6472428184d912f5007e0058b0b01aa039c56a80b11532019456885650b9e1a9c00f94390fca2b3c55b96192aaa16a4630862b05be372c37d907a80cb002c06a80e701620284a13801f0ade01dc0b88acf0a1e15c4032832d1bae1df43bc809c82e3002c06a80e7003e15bc0588ee516162b54347946f0da22b4c44685c510de470c3b08ab68163002c06a80e709be2b4425880b1003e581c07a8ab703aa074c3f285c124a502c600580d501ce137c5688535219a22948e18ab70b52002c06a80e716162b5426f8ad10a6a433445291c3156e))))) (q (q (q (ReplayFast.packedGroup 6 0x30640d841358346069c09a804a8413068c0cc41c99c820b2c79741b584d20df20d1c2090346024c81d41a38346024c1048f6d12460724000803b009606d4722821f274a0774114837111fa221424d42298076024c8dd804b1c8a087c0a18e8d0aea4e9400081b5082e03bc16d878b060e1af4824421f802e0e0408b83111d190826100804a8393012c0e4820184da19c20e4c0011f520ae472241a3809609543d6803b11fa0674a4c403b807621f20a6c2690709027e1b886708077024c6b380010346370402582cb1b0e1eb46cb80931b7a00ec136864906fa0e1410f82e3061e0c4408a80511b7635d46bd805d011e06e40e387a70165024e049804b013e0e140a680930096027c09ac01707020c446f440938096027c10083810a62005c0e48311012604d408f8e8a839307241008531013e005c2e381351461080604f92708147047c246409f8096027c027814921b200d4051864709de029629789408147451c0918632813f028c04f804b0ece1cf405280550c9e0e7c44c84ea814b069c42882010c8e066204fc0010d221a4c04f804b0aee14dc28980a5006a069a052c00111aa213c1b888070411028e00086930d22192c114809f0146069c12581f107820044052839f0a6d092e36085770655028e00086910d2608a404f804b11ea201c13683cd0496099c0518577228d099e4cb87bc8147213c0518851100e0dc42bb889912d21df4214424b900e053402542298096092c58581a70c96012c10083130d7a15d44b44201834e00040cc820104130cac36081f084030e7c3388c19002207d61b8829e83e339241658f368393092c02541c39dbe079c24c41c189ee064e0ec826483030d7c00b404b8302005c60b804b032601340c0883e832706044ec818f80ee005a0c0c0010302253c07184470326012a0c0c1810aee063a0c9c927054d063e000804b0b964e040c78fe48303012c0c082a70aee04f40008693013230644c4829f23de03820c0c9270095027e5298408809706040c98a4f05ba000402593a50aea379c20b86930206027c0038715071217a40d6890283270af4213804a8303054c02541298e2a1d9a025c017009604cc094801680970d7c6d5402d84b600b417184b4805b096c0a4890711be14b428c800111ee18cc09190c5005a012c2aa8dc11a7e3db48248f331db606049d6863d0fc61f5c10483ad076a407421090ee831f0ab47d4406980d241220c2c133025304a4717415587a6063a0a6c269034d049e20a85a4820705346b0801681c7038c36386c11fd1038e0718fe281df270415440e38d86410a070c0070711024e6df81271ae902366e0811f1d1901a63618fe480b73f842478ff880af06a43e840478aca0cf201ad0d90f7900c60188385100e00d40a481452376011c02b850120d60adc7dd81230d8241b202bc031100e0e1401a8145029246ec09d949f20ee41ec74b82b70e9e3f049ef80ef061e47c451581c7097a429c133404780620e1401a8145029228f49ef81230dbd00d60188807070a395c01a8e27008e35b436a861f029620ac3268e5f0c5a146c7318e5700ae0f446fd405782ce16342d181dc808f00c4722804712aa23bc6fd8e63077e2c3427b404787a206746fd403580621dfc722403185aa0b3c7138e5f0cf200c48838e5700ae37ac02d836d006a35b4023814b0442396c30c851b0c2238640708878806b0b3c16a8e2700ae37ac0498031220e395c26781f11cbe391402c803500d238f420882890fe61fd4006882302ae37eca698e630e9e0ecc22c406985aa015c6f5805900b604541678e27012600c472f86791c8a0e1c046847100d23864a49822105f621e4731861d0fee0efc3da8e3b01ca0f940e38e4e811b016c1b682d500ae37ac01882cf1c4e040c0d08e1905fe26fc727406980a237ec0098e45077e398c9c890ef07ca203444a405b859e0b5471380571bd6397c01886791c8a005c0718e19011a0bec02e88790fe61e6c02d8d6d02aa004c0288dfb077e0ec47318e3d00f24e441ed822880b700c41ff40578062441c16a805700b601a46b6405b83260b54018910700ae0e0c18f8e61059e389c72f867901c6386472b84cf0c7606143fc8be50da619543f9879b05c602340aa805b002608bc1d4838b1c79064e16a8031220e015c1c1831f1cc20b3c7138e5f0cf2038c70c8e57099e18ec0c287f917ca1b4c32a87f30f360c6c171842500d235b40aa805b002608bc1ed83a680af050c09f8e5b148635b2018c2d51cbe064c70c80e3006237ac0a183311cb61b04730403185aa064c70c80e306da0eb41678e2703e2397c7228093038238f420882890fe61fd4404882308b21d3c73194d31bf6055c439839307b618549d9823b1ada015c018800c83830b540c98e1901c60db410b83ad1cbe39141678e271dfe398c3a781c31c9e103c0e08300838739148aa83f50c4a198411d8e610036457c1d587f50816070a0c9c2cf05aa389c72283cb075a02341b68217059e0b547138e5f0cf207d40e48879050a4dcc6f58e611c9e050c1e28e6506661df407980f7058a0b9c89380d0811b040c10b82cf05aa389c72f867903ea0d3c6b682010326072443c82891bd6023402f898d29b5064e16a82cf0326389a100c2d502060b3c7138e5f1c8a10f40c2410385aa397c72282cf1c4e441c22d8383030a) (ReplayFast.packedGroup 6 0x12c06480e11f8241dc15b903e81c3035402684010192012c0a4816f002e28f408f88e481ab032402580931452069c0b7818c8193012c04980690192069c13681a281933dfc01b88de80d328a47bf8a3080cf078c1c4405187ee079c95e404b8096019c0288c1b27020dc40a482b080a3019c0a6806700a2024c100862d20ed0146033804b06e2201c188830f03f20d040b7800d0aee19c45858923000e00c406a82cd2c0e47c4129905d0882014458640678096019c0348371019101a604980670656012c18880170916046408f806907de0662034c55d0019019e04c87150ece019c049804b0f6e005c370800d062254a439488a5111e566c1648e73023e3632033c0990f6e012c186809306e2052401286712b31012e070806701260e04025814901da01a42c281c281db012c867861b070223549c0804d1281012e1be83810126012c0a5826b0655012e1be838101c2024c006826901da0cac0a18717091606ac0e5804b038e12f41848299135206f429440ed82fe1e12070c0930246214434083130e7a06c41c0817f06561e140a5800c80cf03841c0857501c20e0403380ed06fa024c0c5c2690655044e46a82190aae156435585b9036103b646a813b02922892033c0e10702044c0a480670a1e50b49b7406781c20e040898149118a04ec498892f00ce05fc026802b191624e4076873b0e6e13d435c4067822603841be838102920514006818b0126019a0c5c09304da28b2089c0e106fa09dc01481b501c3024c0708371022615d40c5867103df07c481f418b8aea03e4189855a822703841b88025022600440498145029201340f7830d031656620f7c113009a03840a4809314610386070811303de0c44a949271070a005c0cc826b0426003405084f91ada047c6f541efa4e20e140f7826d034d07be938838504d200a2089c0e10126044c0f7838524e228a40d3816f04da06320f8ce5b056a3f020f7c3710126068c0538149146219c401841a3812628a40d3816f0ce20636511800c822703840fc8313061e0c44089818d0bba178c28a87f112721d9c0d1814083930f3446941a386e2062c77f8198831b07e41888313061e044c430814081c315c428780e1006e06341b88807239d063628780e1029a00da049c0930ade005a070c31306221562049c0930ad61594052942701c1029633583668127157c2a4818d034604a442781c903320514062800d0126192c05241c98abe15240d181290302193429d8627151e23b41d090cf079a0d2a0d1c18d0abe00dc1348037100e0ac430f8546831b157c2a4818b006e09b47bf82aa831719c460c81f483031ef437b88f482631354098876d1c89046e08d8a0d142505be0a5826b0709049e093844f0a8505660c58181012205640f384d302de0b0435281d90952509c989935109561af41818317226654420b7c18102b2079c0b784ab284e11e20c0c159003e06020c5c01702b2079c243416f82b2079c0b7837f02b2079cb03847882df134c0ac816f23e206060ec84a882df079c2a08db682b30bac0f081eb0952005ca1384ab02b22a84b03801f23e22afc26993f11b6d056617581eb002e0784254942709560b8c0ac84d311e233120acc2eb03c2007c254413586d223fa072c0e90019037e14882a68197377ca0a8f5481670a9c0308290814729640f3828a80c3172c15e80a313b20a9c04c896b12ce02cc15e82a70146276447c8967013225ac13f8917032e0b648ef90d913ee159403080070b5d02ceaaa938c81470a9c15e80990146013c06980730a620f0c0598647014902ce15382bd04b6184c24940a380e6003406584bf016606040c680a28167032c06f93fb057e01cc00684bf01660d741a49267098a1b940ec82c123e200ca059c0cb01be4fec039800d013e12fc15382bd0132028c4bf80b30a020a7c13f84a70aee04f41748f1705da3a1ca1781c71031037e15382bd0132037c07282ed2835039606f80e500e6003404f85010aee09fa072c2a7057a02644a8941a81bf172c58480cb80e600344fa82a7057a026438a94e70196039404f85010b9609fc06f86f50de242842a88c190cba0a7c1e4899b028204f42bb857518690396930876681bf0a9c15e80990251032e0b780b39832172a051c09101bd027ea2882c328a20aec7a24093811e0b243c7408f9bb2140483540698e3241fa025c4bd038e0a0a019c4a908aa0a62016c06900010036025800d012600b47bf91bb029200ca01dc1e7156900b6025800d005a048c01d8a310292023a01dc04b001a00b409185c701260004280803a811f012c006802d0246171c00b83fd014500ee79782b31f4900b60068093011e46ec016804b001a024c04791bb029200ec1868380811f54a40254059953a079c196403b8076003402582e500b2052429f863280b3000415986c11f4d00ee79b86330096003401d8a3104ee100a01dc6c10001003601d8093034600040e4800d0a020caa006c093034600040e481a7007635a40258209013e032c08a81430916016427f800d04ee0df2006c08f05963424682851d0c76133c171830d061e0c4c7808f2d03e207bc0e386770caa03943d987b10f3620d400690df0f5208bc43b818b071a1c4405981590f31032e0d380170702045c188848a813f339410480010126068c0d3804b026a4e9404f84170196)) (q (ReplayFast.packedGroup 6 0x76e2f89242839b0c9c0e6402f83f200ba0e5c1fd001907263a584ca838f0ebc7f141bf8572257a0dec71b050100ce02580328373012c20b41b58db2181a0d8c62f0685036eaba80da83571d2c50141a3809623fa0c7c3d51379063602588d081cb012c07240e9809603a20c3c6b3288d060602588e682ff012c25f4173868e079c55c416f85ee079c562403b80760be20aad3a1050d05361c881e71581050612f81e7159904c61ef81e7125101d603a83d6825f0f8c0f3892c825355d4217412188960032085c4f52b710386146842c808b16847aa400982b2079c00382830066114c45c8264800f042c022800701c204da003c00905c6001c08581e706de102c16281590886024481b40e18012001c20582e302160b140f3836f009604bc489857501c240b40ec856b07110386085804b00120b8c00381e706de244c2ba81d9037e149c0de90d90966107c0f4870b0ad614842c84009829a2c2c0ac80070456042c0904007821600240f38007025247ec070828682530764003810b03ce0a1c259812904ca04c4385814102160114a7c85ae82834a0c40c413183ce042c1718475002e1a9438583e1053904a608581410216012c02285af1226002c40c838927ca12ca005c73d0b3e1bdc9fd94ed21c9001e08581e7025e04c40a68007050e15d40ac810b00120b8c0f390d90252002ca378818829b042c022813783b216ba098c131000f001c0974131825e042c02285af0aea079c132815921b2198c40c412f82160502094c5712a5a03442d985b70df2431a085c0450012042c09487db03a504a602281e70216481400f8336823742d40b694248223164426c81e512f6005a085d4270215022e0f382630876097a022c0450ac61a9c279925d10a647248d881e90b8a5482032c70b09e630543909246808b14f40f38065008a022c0ed84a08117005c08d808b00ca044400b411b811615dc29e82e300ca1af40f38499009625ec01a811b0ce204962b29078808b0194045800905c6173c00b93130fb615dc4c88091006e012ca5a804480cb2c2c091801f00c9048e0ac869108aa0002032c08b16160564353853d05c6079c0328123050e110c2b285cf002e15dc38f8c612085048e004853d05c6547c0458c610aca173c00b8577018e1c7c0de8e5a80cb022c2e78065002d022e00481e70116056409191fb22c20bdc1c4818709f9048e09181d90711048e0f3837901160564004870b0246366c17b847b22ce1dc2091c00903ce05ac1aa843b0fb60bda045c74b0d4e14f417181e7024a048c35e83790122022c82a41258082048e08581e7003e002a051d0d9103100260518009024607a409288c702b104965858124824f51bc93e81590dc21d8a092c1d90dda12ca091c0a30012076440785af024353e40a040098012042a08fc481083101063a5804103d10026a1382e30012007c0f380a316b60b8c24c91ad16c6507c202925d066d00260f385772aaa44ec00f817103d216c42db83f71322012c4bd85ef1ad6002406384d924c649fc40982f08237012c1bb80c7057903b622a800c8147028c076810b83ca005a076c1e701da2c2c1c8942706460fdc94340ed83ce056405180ed284e0c8c10d810b068e04462bb80d08217079c10d81b7072103b6051815903ce005c07683470ada086c1c883f7021503b607680a30ae205c2076c01703ce173c19140a383b2028a070c1d905f903564a780008193079c0f08a5a814304cc0978d6c812b0ef483d404d80920134274405b83720eec9e4404d809a02840f9404d809a0124025805b00960ddc04a40a1809a012402584eb2412253431094ed2396160c39e80a1019215a44b7807d0132104a064c5732c2e486c1b482f1034d028602484eb0c36253480d80890ad20a8404ac2c721b1024e1f583e880b709d42b9404d8c9e49540aa84d680970134025805b057a267c025805b05ba0af402680930c9a1d9c90d871480b7016c04c804d012625aa01fc03f02e5016e02582a7009a024c3a5826f180610fc1e28807096e23f4263950f00b604842c681e907723f6c7c482b71fa90136026809500961f1c050806101260a9c04c90a9009e1d7c4fa838f28360322050c095009a012c3b282a701321c52026c04d012b024c025800d031e046a026c0a1009600340928093002e04cc050804b001a04940268093002e047c41f80948143024c60d409f9ffa36c42808ff68127024c025809f01aa02840a3822301d9028609182a6813f024c04c80d50096259c9c080d305da0034030804f013e028406a941b024d0356049804b017e035403081110126012c06a806101c2048e00689270e1104461e9812881c3012c06a80610126031405f82d9028e226c158849d04b20384076c70913b60002070c58900960184158821505b21c54094825d29ce07243788815030227dc54783990ca60594194813681ab024c05f80ed025203840a380d481c3012c04980c5017e03b409488d313ea0b64070858f0e2a15dc0a881f701e2096c46a81b10a66188c08840ed8126012c15387e911ea1d9c85393290866051c00640e18b12006c04980c5017e012c16c871501c223e44ba800d05ce10ca070c093017e04a406ac04b0126031446990d90193113485085ca8127024c02590b90261024e15e804b8126012c06a80c9006e237c51840c98126) (q (ReplayFast.packedGroup 6 0x4d240bc94ba81af352499c81a6810f021c0ac40b182b2002400381e70552087c347808788a6000203dc1d90391010e004807b00861d2c0f383550b4a0fe493e407b80861d2c00481e707f221040f4407596160562021c1590012010c585816a8087327c0f3800906aa32ac2d240238096048a00fc2d105aa00da004c1e5001100660718000802f00ec14682a68017030c0eb40098032079c00481f700160764192400b8012007c00b815903f200649f681e90b8a002c8b6803b136a152a00fc00903f2007a00bc00903f200640f380170235007e0f380190235005e00481f90372157c0fb801703fa1a3c00c81e7003e00940ec807b064a46dc0db9437107a12cc34c8805016226c401d401f8372087414040178032008a004c1e7000e006400f80170012040c0ac80ed018607f40a880f10086110c01d828d01a2018e25380da808743640ac80a70085005e004810302b2005c05390d90087145c0f440178012010c081815904ca110c01d80170cde021a00bc26502060564221803b051a002409c814500c60cd425380d0801300240dc81fd002e01cc0a780d70452002486c801903ce07a403a8561023707641a641038012079c2e880190a9a43640f481e721b2332c385854f0dc2429c01d8019117a50f41a64009a1b2006401180090096066c06381fd0f7a0af2004c6010b660064011805721b207a42f781e702b21b9403a85652206076426c8d31118e096401d828b00124d0a03ac019026d015e07c90c68047001c0f3801f83b20a0a00cc00703ce079415081030032031c0b8853b16162d4402b84d904c208c412a401983ca040c00c82ab0542007c00381e70046030c08d8075055212140b68197250208d401d85d1043a05620cbc1e7000e0aa415580f70c7e095208dc1fd01ea0b640d482ad02a1008e0f281030542008c02bc1fd01ea053a011c1e502060a84011814f05ba0af400b8217131606ca011c1e7000e0aa40f28103054207d401292e90555006600c8011004650c402b410383ca0a842af81f903ee073c0fe8103017a090a081c1e50542157c0fc81f7039e07f416c8103163e03d40f38993055e179c0f2855f03f207dc0e780f523de00ec00f85f3043a0564a73811a820707f406181970205073e00381e7055209540328b0b02b250e43478699000224dc143406584aa143400381e704c2070c0db806502b1046e0f491ef007607e40f3811b0b6e17f40ea81cf07ee179c0bb958d0a9d046e8f7803b03ee07e40f3817722da0ac408d93ed066d046e0d281e70b020a7c08d88c08563079c0b98b6706f10abe1b3929d06f10ab6015807d00d90aae86c81e88543012c15081b984ca06e400042a183f205c214fc33717b20c8a148c03b03020562144c4a511a105de698815882230a3401d401f803e0794133401f8222079c003801f054a34c4020c7db0075007e00f858b008204460f3800700ea05648b08d9b04c200ec39a870b02220a942cf81770e4e532444e845f16c634640f28255051203dc4a4411183ce001c130870b00961c9c44f90b5023604441544289834a079c0fc81f704a6309412a4287888600ea142d3a703f90a06337803a84ff22e401d426b830200ea132c04b08aa056212ac00700b1073619387670dde0cec2d68685039a0b12129c2f3000e03ba114c1fd01f2053a10fc4f7000e068210dd51f0075086604c93a683a710dc01d4189884a00ea0b7c429081a00ea0a0c1f721b1032613482dc807703240a0803b2386094c452818903a6433410c414184aa050438582530312074c0b7856b043e19c4393907d114a0244866821a83a7062412a81410192229c0e9850f01d6034210fc25304aa0504385821f2556086a10fc25303120954048904507f6101a10dc0c90a1213640c4819b043305bc3e190d91415066e02582188313095410d81408193032403d80248193094c039822303ea067412980c9141601cc111815525be05ba0aac1f90451032612a80c9043e001c215825517f60502064c073044603240b7807703fa031c0818154819309540a0870b03360bf412980c904ce436401d81f703120992133c0f523ad066e12a81410e1607940cd90d903ee09967b381d284bf025c9d340df81be083488b425d82fe000212cc6910431095612a85c504a643648b681f903ee05640b781d32a2e50e410f869902aa03d40ea84b1100509560aa8a0b04b217440b8415582aa076412a425984a607e4093816e84ab078417e425383d6079417e424b80c60202118c4f30aca3242115c1f923f1040e07a81028453031c00b422382fe003210fca9703ce0aba10dd29d03ee074a075c04b018e14da02bc0eb00ad0866063853a83ab12c407a81d4822b1c6c256837b04621b6c3c34083822a020a104c1150af1020608a8080821b04540864089822a0222100c1150705043e08a810e82a704541c2401782a6005a0a7c14f002d05460a88016818f031c00b41fd86da005a062c0c5002d07e62bb801683ef15d400b413d827a005a0a1c143002d05260a48016827704ec00b414b8296005a0a2c145002d051e0a3801680ff01fc00b40f981f2005a07ac0f5002d07d61bb801680fb01f400b41f186e2005a09cc139002d03c6078801681e703cc00b40f781ee005a075c0eb002d02f605e80168187030c00b40bf817e005a09fc13f002d) (ReplayFast.packedGroup 6 0x22940e8833c8087001c025820f0dc2008c004801d09b2192c6c4804309261a6403284ed0dde247410182e10ebe08c4391833d0e6a041401d40658012008c1b28bba8087192c756827b004600242b780770135008e00480eb249e012c06381f303ea055460182bc801307e400380650dc213dc00480250086001c2b88b0b06c6012c40d8595067a01ec0668110801300242b887650e72177c032804326a2008a004c065009600240fa86e106820da403dcb0b0ae2070cab0829c8013001c032807b057a13dc00480850aa6012c10780c701821b842af801d0ae217f439488a5219a021c32280e7000e0d14049827d00e646dc0f5833c81270fcc6274087800e0194004807b057a012c10780c10ae202142e9941b089a17f427b8553003a1c0433486d701ce0d142e18c4f282609f2042c06500f60af4025820f0a5a1d7caea95c30bd101ee0fc80651806010c02582d3059e09c405092f680cb001c03287670e56429c01d8763001207e42b8867109ee0094045807906c610c46e083ff010d019600387670e56429c01d87630012012c0fc857109ee022c1b28431019a16542e78aa306d2024c7f58fd5076e3c52021c0070012012c01b8065010a493c05b8043042201ec276925905aa13dc049c7670e561d8c2b8808b06ca09c4043408b800e0b845a5833c808700dc042924f0ece1cec853803b0ec6002402591070a72031c2b88042810f3f9480583b31fb102160f98007006e19340328009003a01ec6c49321089a07fc58585710cd21adc27b80850b0e25d4016815d04de4e64043813307623f62043cd7f02663b22032c5c5006e01942cd85310192441a042c0c9006d019601b80d7292601942ce8531019101ee02580c703ea0b72032c0d72b8605e40ad80372926160c0648009003a449c01d80370c9a2c2c0d88975036a0dd4057904c8087001c27b8037016e012c01282212bb2441c1b186190a721adc16a802d086212bc61b8f9480474adc0ca929500961c04226864526f614e485e82d1115d008600e8161068a4e42004c007003a07e42b88009103a429c3b385ed0ed20ea4a8785fd002613dc010925909da1ef4323802280430ea40b0801300360e9441385ed008618640104043800e13dc025801d0f1a0dd438e85c30cbe008c16a808300ee4e62011cd9520963bd41dd8f52801307e4585801d0012160c2e286f3004602ac87784e52836006c0b181610a5606c4a1481b506ea020c7af4023800e00242e285830dc215c40fc8b0b0096008ca0d815f079e1f6c0218085051a106c35e81c3017612440878e948087352405a4023809615c4585855f09b214c429592690842223404282dd220e0d041b481c30d9d002636d80090c961c02004cdad0096021400485110e760a5405c4009800e021436d85711616012c22682730d6e00243818539247a17f42ee8023051a106c0e1885d0922417a011d5d321de006c010c4fb01250026025852d05a2286445784210ebe281c87740078012021c0f4800700762c2c0bb4009800e00ec0d28087004200240f3816b080e022c21d85f90e6a16942bd85ef00462164435850b00ca0024010812d01d5008e0f38009010e001c01d802102d610ec2d2840728e6164437084d9249e010c2994007810e002400381e700f6056458590a70dc207a42f78023043e2dd41304023810e01ec0ac81e90bde429c3708b0b019e008c0f3828902da093203dc0cf0046002400380db035601ec0d040db8012021c0be874b019e008c46686ff03d249e410f40cf810e008c004800703ce05f4067846516161bfc0f4815924f2068449e81c0819f021c004800703ce033c152821f19260982067c021010e008c004828d019e05648538dad0109033e0f38009010e05ac22985a50e962d74264407b851201ea043c02121b201960f281f8808700842b881f9001205ac01d808b187a1512010c1e70086037400483550042237401d40218086079c12980210302046a021c0090042001c0f380650342010c01d81810325010e043800900ca03740f38263008617cc07040878086171406d9339001201940f380070342037413185f3003a00849d3808717961cf439d873929de00ec06781a50b02061c19c40db80120194096800900ca001c0d080dd03ce098c02185f301b600ec070c1a50b0243640fb833881bb2c2c01040db80421cf402185c50046002400e81fd051a0b5c6a490f328361f340bc815f1389019606d81e50042010c2e28023001243648b6855f03ee05ac032843b03fa068c01d40db83ca008402185c50046002400e933922da05ac21d803b0e7a53b486c855f03ee036c27580650036506c1469095138902c647081a721e6506a043c0430b8a160c99c825e8043021c0ac868f0042010c0118009000e079c0008453080e068419c839d188a129c26440878012079c1aa84e102d60564043803b03ce00246a58354810f079c12980090086008c253839c804311140ac8043004600240f380b100420d540d5808708ca137ca938461068e1b9c06e803b094e22840de88d0804302c42228159008617140118009003a079c34780870002101c14680d701b6006c01081af00c6098c07680e309d6506c9fd88e102be4e9c070819f01f2178c08540e381c627a2076c0430b8a035c01181a7050a0a9a071c6e1242d036e02185c50012)))) (q (q (ReplayFast.packedGroup 6 0x19c2b8801480cf007458584e90b8a019c0f580930d4a0282033c29d19a2223202dc011003a2c2c00d81f903ee07d40a4814b045613ac35e81c3004a069c9ff86190c36192c11f90a72899004600e8b0b0682006c0278053002207e40fb81f503fa050c01286bd038619c4095904921063a7c7308f511de61a3402d40118036013c0d38049003a2c2c1a080110ae2004c00ac1c3053a22248d681eb00cd004e186830f06d20c4c012867127fe0c2c2aa84bd01f9004600d804f034e014c00e8011061a0c3c1888369004a01e400984e70b3e07ca009c0530092013c00d8647061635fc6bc8d6d060a3672008c01b009e069c008801d0026186c32590a70545004e10082090036013c0d380530092004c00a8011003a2c2c1a0855f09b2139c2c1859f2a1e1b8437792691186223414e869900ee1d7c03585ad09ea09dc11b80e680d7042c2c1803b054603741d4862323fe01ac33480a1039a10c40464077a61a4a541784035857a0a9c0278218803b05642af84d9006a020c00e81f900ee1d3c04b802500f2434204bc03502b21364041801d0a6207e42b8801b034e01dc3a8874f0682157c1b484d924d2440c429888d0d9e1a640e18067086e00ec14982952a3e025c05c81e30b5e138c017409789e6173c944870f019101de1a0855f0da2224c42180770a11019e0498567017500760418341006a05642af801b09b20074027805300ce07dc0fa81fd02860094095868f0be21b444458847100a147c920850d0dc202eca87844909ce343431b812280cf00740278083068200d40ac855f003613640338025040201e428491c9111a1b4434781a7015e0a340e94067803a013c04180350abe006c04b81a70c961b841b480110682056426c92691186212444688b50da20a74920874d0d3202bc07784f1086e101401d8295005e019a04bc01d00a6543c26c81eb0209007600e81eb003613ac04b81a7006a056400e843700760a4c22484e90b06192c31b862123f2020c0fb81430b9215f4091874f0d1e41841c441239cbe3d3c0918e9c803b020c0ac80af0d1e00740fb81fd0176024c3539436803b0564057868f23f20074041413583be022a00ec01d00ee376204bc4eb0c9613a42e28dd102ce160c041803502b2157c26c80a702924e9c04b8135015e1a3c291884923921f0403b85aa826b17140ac843700761d0c0488602810700d40ac855f0036174c0ad86470c960af415380a7009e026427493a70b0607dc0a38de704b6430c0418437097a00ec20e89b881071714057868f06d65484424403582b2006c09a80350ba6020a0adc4eb009e0af201ac13502b200d42b88083830602ba01ac083026a006c1048531034e056c1b4803482b702ec2e78092810704d40ac801b09b207e40fb80af010602ec27584f3009e0af445181fd0d4e024a09ac1590abe006c26c81eb03f207dc04184eb009e0af41a081f503fa0094095868f25e2544a095c0a501de1a9c50f40838036191c000868f014a01540fe82df01de1a9c8244055857a0a9c01681472186096a01ac311011237a200dc4d90c9e01540a7910702b601ec01a855f09d613b429881f90ae204d400d836504d238bc0c281191b563a0c02f8082803704d405d807709e6141441d91ad0ace077c049808b06d20b74095808300364eec903934882571144095413582b2042c2038449017601dc2798505107646b42b381350125057681f8fe50d8a41220adc00921e50556480803a829f0834099c0550c9e01ec099410582b2499c08284b8827336e42088da6826f401c7f2874f201504ce276938729aa3742096ca4702b100fe251803a800f001c01f4123800e4f22023c007008d0276003809c8237001c0df4115800e120a087c0070389042e00384f6820b001c2624103800e1242080c007273903f600384ae81db001c6e540e3800e1102070c00708690376003842a81b7001c8e640d7800e1172067c00707b9033600384568007001c00140c9800e2a5205dc007067902e60038ae0816f001c17a40b5800e2ba2057c00705e502ae0038aa28143001c170409b800e2a7a04ac00714a9024e003829a8117001c14c4087852e00ea042c085031100a6188802906d10216239840f081a3e8203dc5c509d900860ac80e90201007613a808880130024011801d008600845dd801d0046080413480070012007c29b924f0042008c27b807b089a16642b78f49207e0eec777407b800e002400f853b0a6e493c3258511004613dc510856f0cea0d6a010c67104ee19c413880070ce2012c1078023003a010c27b8009057a03042b788d71a4e071c7f18f1b0c8a1b6c01083bb0cd21c0432c85971d8d010e003836506a60a6a00ec04b003a0da433880070012007400f853709ee012c1b4924f0dc21ca444e8b630a76441c01b828d00760c4c8f9914708620cf468c8b0b05c1007e025801e803b001c01184f7001200740218767265201ec07e878d0c9e191c2b78f49012a035203dc00700121d9c3b1873b0e56429c01d802309ee021403d80d4810b46a400c807b8862022a021c1f3000e012c10786e1004613dc004801d00864ca4299850f0a22144c03d86450e5222745b1808504e200dc146803b003210c419e817b1a320b8408a832f2ba60d6a042cb0b235101ee299850f0dc2124c34c8065800e2eec3948365113a) (ReplayFast.packedGroup 6 0xe22057c00312890296001810080f3000c9524077800611fa033c0031ca9019600180e680bb000c06c405b8006034a024c00303b9011e00180a4807b000c057403b80064a8a019c06901c900a639a872d0521007e001804f09d213ac325950e80133fd42609038800b409c206905c8007011c00281710012000a00cd0171fda1d3c809400983d604d2002c0470006012c0048019003e00cc29b853b034e493c32586f1005215440028277040100a60238019003e14dc927851323e614ec0258033000615bc02d800f0092396c6e7811700f23a5c01280290219006601d80030096011c3b3800900324ca40a7805d092600dc06a83ad0e9615bc5dd907b130a41dc7a483650c72035a01dc03b008e0064249869900ba00f400480030dc21254359806480770174004804b008e144408480b28033017401e80090096006432b803b01be125201dc03d008e1d9c2fd878c803319c4023804b001222cc0338533249e030400c83ad0e96000c122856f141e00ec1b280d71e9a1b0c7a5403b808e283c00483ad00961d2c28c803b1ffe400478d86770fbe081a02ec04b008e002445983ad0e96000c021810700ba188c32b801900ee030421184591042439c08982450ade3ffc1028f1a822719c408340c1841a4e1a03bc04b008e01dc060800911ae1d9c0a7932880bb041c025804700ee030401e805d11ae19243c6405d820e01743344109829e14ca083c0470006010c5dd4047800615c40f580bb0a6a202c0ef90cd0142022c45285a9008d00ee7fc8f191ff6081431e811c801b003401d40ff8816097207ec373007503ee266803a81e704a401d40f1ac4a00ea075c399007503a64bb803a81c7102c07140e7909600ea072cb7900750386598803a81bb102c20340d98b9200ea068d5ff0075033eaba803a818f063401d40c5a3de00ea05fd1fb007502e61cd803a813b49ac01d409785ce00ea046cb5f007502263a1803a810706b401d407f883600ea034c3950075018e24f803a80bf112421b82810215017637a800880af291c8264047a38602da01cc69101f50036146800c80470af416e820d0105003603184a7266d000e0fc806900be003402b85190a7601fc044837d011a00e43a580eb0046493c02e83ad0dc2102c394889d16c6011c72d903f0006209422c40478aca016458585bb0b2900e602b805f00d201fc0068089011a0df4019851902b200e42b28171008d00e683b8e5b207e3d243458003089200e4105408d813a004c05d86bd024902260fa804b02b21a44000844b017615940c5407f80d2017c006867103ea09b413c804b065605642b28121017501c66d7803a80d300345a8405f801a015c16e805f00ed011e0f085ae8067006c29d4027852a00ea006c00d018e012c0ac8057004e1a4403f8ffe804f031c0258159018a009c48b82230242033c02380d10c021814287952f01e61ddc17390fc804f031c02581590d2200340138151020e01c486c938c801b009c063804b02b202fc06280570276051400682230242033c2be803300d2011c28792b280d3024c03488370176004c06c4069934601a2038d1df008d009e06380bf018a015c038813b028a003402581590242088c067857d0066024c1be869104d218cc3f781130176011c013407180ae031c03f80711fc901fe1ae8349012501c6063804b02b21a4402b844b01260d2480340578112025c046804b00e2057403f80570d6a024203fcfe50e3e0d7405d4071811a025c05c80250096056422580cf01d205fc02b80910e86129c1cc8071087203141098f0880e3129c3a1839900fe53c40788233042a0f4c0388bf680ff01f403f84388173012c0ac869106b2401a04bc08d03fa012c0ac86910002112c04b813b01f20c4402381ee812f07f402581f1004a015c04881590d220d040bf844b0f7e3c0c05d40578096056404685ff209a41f42d9844b0aca015c05d408d811219c40f890b900c209ec0724089818e07f403bc0770a750206030802080bf235429b405d809603ac00d94b5034d001603381fd06d20224002805d0022006c2b7806b09da191c012959900be020202ec08d000a019c1b481fd0022017419f82d10ce23a5c08c8e5a80bb019c1b4867100ce0c3c0028011011a019c1b482e320f23dec74b8fc10caa01748af87f30f3608bc1ed806c811b019c2b781fc800b019c0fe856f00ce02241b481fd04960044002806706d207ec0fe408980ce006c0278089061a069a044c08900ce0da4338408980ce0da40fe801100360094024856f2b31020e146840680cf0044033806b244201de00d82bc80d7004486c40678c8e124a01bc3190211007605780bb13e2028200ac4370305004e04986a70175004600d801d0022174c0268b0b006a0b6415e82a703ee030c115917d017a015402d825b214e235c8e590c30642264c4dc84bd01c2022a008c01d0abe006c26c8b0b002200540fe8369004a01e428490cd114a016c3b487670bfa177c03384e9006e15c40098081115a1c1c3934067802a0da400e801100b61da433887670e7217f4853803b249e00942af84d903fa01e428491c9111a0d0458586cf0d32006c6e88067009a08242758dc11b1a377431083bd021605d407f828f148a04e2033c36903fa00dc2b880890025016e325925f09d61bdc004401580220074585834100b6)) (q (ReplayFast.packedGroup 6 0x4007810b01ba1b9c84890110e52024444f8847216a20143a985d50026499c2c983bb1eb219241388357124203f40874013a7f6136400d81bb0579003e00783ad02b200f434780010be20034003926701da0414394889f216a20142c980850ea60334397882121ce20244e6948d1eb20f14815400f8076003600280210ce209c413b8060800b0564003800d09b2015c002802101ce00e408280912a1e171404483d1015e0662002c005001a05640038011002a007c0038159001a004400a805701aa124c09b86c701221df46cc905d097600f2002c00d02b204cc002802100c20df401c86330332021c0274005801a04cc0128159000e00440028493026e0d84087803d006e1a3c7be82471e9d0016006801102b2004c0fe8023000204cc012800700ae3d3c8428d510c820ef408580311bb209247be800f07ce0fb4002802c801f08eca62823d001e186403d4031827e0514091402d8022001c034809107b2022410d803f00a603a406780eb006601c407988e3272e430a011c02302b2001c34786c1007a034c02b802d2096451c05480a50efa40bc373846908c611b408580d701c202ca016c00702b20034099802d00ae1a3c01e8013004a1d3c22490890216016c01888b1277250041f8919100de432c9b64031827e051475080db1cc500b6799874f1ea5008e0ac80070029004e0998101002600d43478153002241da00ad03f074641ea006c007002a00340ac8015007a1a3c003858b01da136c8384015800e005401181590dca00b40f5816903ea412c805805f06a2034a016d46f02b100ae372816903d6035c981870f23c6059c4b8889d07b2005c8c283871a22034a011c015000e008c328815902d207ac01283610dca1ca402b904b201642144528091089210dc0fe868f111e042c03b80d3017221b402381f7044e41ec3609088802f07f400b4015800e008c0ac802b005a4fec024868f0002112408583d902b2012400a80fa805b001c9fd802303d605640b481f5054e001c02480150222026c1a881368057001c0ac802b089210dc08583c727f604b40488155142d00ae0ac800700021a3c9fd804880470564003802300560f4408586eb0892412a015c1eb02b2001c015802506c205a4372849b210a11dc21b868f059e00c408d8fc8805705a4106810b0892126a011c15902d2001c011820d02161124373904a804705640b4802506c204dc02b82cf01224fec024801501a2285a00fc1f5002715b4080400da7f6499a003c6e1000e0564394889f001a004c13882bd014e007c080856d0d1e076a00fc00d000e004c1388081057a1914061866901be1f9c4a59138802719c4003400daa52001e022800702b2008c00f810b004207d4061802b027a00440fb8055115e00b404880dd0892003401e801300bb50e405d4055a94e44e403386fe8057035422481170079007e011804502b20f4c003806d03ea1b84153801f028e096c0fb803b00aa430c03c8729143222bc9cc889f01222014042805d013a26e40ce8707097a4b14933401f87a6001c022815900460fec03681f50926232c16c80c3017a0f241ea86e1003e252c39487e700f2227c402808505021ae435d808900e601f4015809702ca03ac2db90ae80e7124c12d808f24021df4072939680db039c0308691007a05246cc4023808a001c01183d3057a06640fa402382b2011400386ff2272529c085802103ea0af400d80230892035401681f700cf506c35d832f0d6d008e0038045004207d415e864d24de006c12b92071806529c16e91390dfe056401e868f00020374011809300ce22bc8098f85011e408408340678b060114048806d0d76019c04e406d83ee3662022c0070dc201140ac81010d1e01b4010800100e6008c021900680e70404347856d0682558a036c1eb02b20404347856d07a60fec15e80b7068208b2022c0a70dc20564080856d0d1e076c8f2403b80d6252a003c6e102b20094394889f100a001c0f9806d07a60f2401d85c500f201141f6808500e60244a6c4085813e4cc2039c08d043601c401985fd218600dc94d404582b201142aa86ad0122027c01f403b800e00940ac806d03e60f4c03983c90dc21ca4452888f113e201404280910076155443a89530682027c10d86990d96030204fc733086e00f43478a108077001c012806d03e60f4c1e48073010a02441ea86e10e5222943f6803b044a0fc41f6809f0c16032c01b9503057a124c030800b0bce04f40c8823881970d0412781cb03f9027e2ef85e11a7e34cc0b78d46810b41346ac80cb008a0fc4042860a80e70fcc38d80910089001e3708007021200ee0128363013d001e601818f03e601b41d683c907b601cc3708159004a1ca444f88a5100a1fb42e2803b000e02442fe8113022f1a3c6cc40079dee3d548269029210e41bc41981570d161a3c00387d5007a322488c4113807a0d84128822512a6043696180b28213300c08482bd02961802084c1470c01027e0ac81010e521a3c2b691b4810b0c3418a8084811f027c83e86c7011d041e1778e9c820307ac01e405b8ef60242027c04f00b502d604d86a5016903be04a95970965039e025816902b1007613580d28007000c00e4035800600d206fc00309d502c600180b081b3000c202404d8006013206bc00302e5034e00180ee8183000c29340b38006) (q (ReplayFast.packedGroup 5 0x16542fb801709e602ac133826b01c601440a687270482517c90887e5113a2294009857f0d3e1a6c8c290cd10fe45d428387eb2759000e00680010016003c0038015008209ac064800300b1001e0049590800b07dc0024003800e2f540014017800e215c00140159622000a009c4dd000d00262338002800b000c0f580050006001c2b58015002605640088151009a002426d800b01450056008801301ee03e404a80050006001c2b5835102b22c44802878b0965004e00280070006039c0fa802503fa056400885d1001615ac4f080ee80230784001400d83d6000e00680030142004488580008023000c050800d002202fc00040118006028403a8007002251bc9334011800e004c34c8003014217148b6815900220172009c003014216140004011800e1a3c07f85f121b2157c0fb801100864fec36886e111162014042400d800e02dc00180a10e1e003409392670b06171490c81590d1e019407f80130c020044a7d4013800e17c48c78084801b000400380030142022c3b1878b0dc2077c302935103ee499c1cb80ba80071dac006800302062fec049400f8ad6001a006c00d000e02dc38980030ed6045404581df2712003a006c0070006022c006870b03be26d4007d43d01760504933400d8002001c031804b018e044413f870b02164b8493385c521b24d2c00880b1212a506a001c003001a002c50e80930b4e2d9c05b400b81ee002c2f281f72b121802006c007000626d405d40038106010405b8003001602ec006809301ea0312006c4812712001a005c1f701ee2f1c3004003800e010405b876b001a029c056800b04d603c4088815900060d0416e400d800e010405b8713001609ac01480f102b202ec34785f1134d002e08f8092800f00f4086800502b22c2c06c870b0e4e22745b194192b820072002c74b00030004a94800480030034003800100d64fea000c00f03d600340028159000e01e4000868f00921b94394889f100a3694009801701a60d447f58449021619c41fd802a8003003c0f5800d000a05640038001086e004c1538017001602448829091211e1b9405a400b801a0564000843703d6005c003800b00360062005c159000210dc153800d03d6005c002800b0a4a006c25e8ff0801700340ac8001086e07ac00b80050892042c0058eb1000e005431b801b20223fe48078f1f0dc61b9426781ed139a026c3ea86a10d3a185a00dc35101a651bc04d401582b2000421b821b011211240858007001a0a9c01382bd013207ac00b82d9005e1e2403f83d902ce00541a880c92606026a00ad0110dca285a009d0b90009003e006800502b2001c01e868f0be2) (ReplayFast.packedGroup 1 0x2800300021c2c393886f182a00442d74005801a0012000c00100062c2c00884b280070004006800f00162c2c001812f0262)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35103 : (runProg 6 (evenMask 217) (s35103,get4 s35103 0) p35103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 29] [40] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6513 := (m.poolC false [24, 51] [40] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6617 := (m.poolC false [30, 54] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h36 h56 h60 h64 h76 h78 h92 h94 h110 h112 h118 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u36 Z2250 36) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u36 Z2645 36) 56) 60)
  have good : Claims4 f s35103 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,Z7675,(R u1 Z3 1)⟩,⟨Z898,Z4806,Z898,Z898⟩,⟨(R (R u92 Z1461 92) u124 124),Z5492,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z6933,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R Z188 u76 76),Z3810,(R (R Z7839 u64 64) u118 118),(R Z188 u76 76)⟩,⟨Z1044,(R Z5089 u78 78),Z1044,Z1044⟩,⟨Z1590,Z5671,Z1590,Z1590⟩,⟨(R u113 Z2720 113),(R Z7103 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z343,(R Z4136 u78 78),Z343,Z343⟩,⟨Z1163,Z5208,Z1163,Z1163⟩,⟨(R u36 Z1850 36),Z6302,(R u36 Z1850 36),(R u36 Z1850 36)⟩,⟨(R Z2996 u124 124),(R Z7402 u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4514,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1251 u120 120),Z5350,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6763 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z3258 u111 111),(R Z7559 u52 52),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3601,(R Z7703 u94 94),(R u65 Z28 65)⟩,⟨Z933,Z4836,Z933,Z933⟩,⟨Z1509,Z5531,Z1509,Z1509⟩,⟨(R u113 Z2510 113),Z6963,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1093,(R Z5113 u78 78),Z1093,Z1093⟩,⟨Z1610,Z5730,Z1610,Z1610⟩,⟨(R u56 Z2794 56),(R Z7165 u52 52),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z359,(R Z4167 u78 78),Z359,Z359⟩,⟨Z1185,Z5237,Z1185,Z1185⟩,⟨Z1965,Z6442,Z1965,Z1965⟩,⟨(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64),Z7432,(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64),(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64)⟩⟩,⟨⟨Z618,Z4587,Z618,Z618⟩,⟨Z1299,Z5376,Z1299,Z1299⟩,⟨Z2205,(R Z6809 u94 94),Z2205,Z2205⟩,⟨Z3328,(R Z7587 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,(R (R Z7783 u94 94) u118 118),(R u1 Z45 1)⟩,⟨Z986,Z4867,Z986,Z986⟩,⟨Z1528,Z5576,Z1528,Z1528⟩,⟨(R u49 Z2531 49),(R Z7002 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z283,Z3882,Z283,Z283⟩,⟨Z1109,(R Z5137 u78 78),Z1109,Z1109⟩,⟨(R u16 Z1639 16),Z5778,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u56 Z2843 56),Z7224,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z386,Z4248,Z386,Z386⟩,⟨Z1201,Z5270,Z1201,Z1201⟩,⟨Z2017,(R (R Z6586 u94 94) u118 118),Z2017,Z2017⟩,⟨(R u109 Z3145 109),(R Z7467 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z688,(R Z4755 u78 78),Z688,Z688⟩,⟨Z1327,Z5424,Z1327,Z1327⟩,⟨(R u107 Z2240 107),(R (R Z6851 u52 52) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3434,(R Z7618 u52 52),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,(R Z7810 u52 52),(R u65 Z116 65)⟩,⟨Z1022,(R Z5066 u78 78),Z1022,Z1022⟩,⟨Z1573,Z5630,Z1573,Z1573⟩,⟨(R u113 Z2614 113),(R Z7028 u52 52),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z318,Z4006,Z318,Z318⟩,⟨(R (R Z1147 u94 94) u118 118),(R Z5172 u78 78),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1756,Z6050,Z1756,Z1756⟩,⟨Z2946,(R Z7263 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),Z4392,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u56 Z1219 56),Z5317,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u36 Z2050 36),Z6713,(R u36 Z2050 36),(R u36 Z2050 36)⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7492 u94 94),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4782,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R Z1384 u28 28),Z5453,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2324 109),(R (R Z6880 u64 64) u118 118),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3498,(R Z7653 u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3557,(R Z7679 u52 52),(R u1 Z8 1)⟩,⟨Z907,Z4814,Z907,Z907⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u124 124),Z5508,(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R u92 (R Z1465 u76 76) 92) u124 124)⟩,⟨(R u49 Z2490 49),Z6938,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3826,(R Z7846 u52 52),(R (R Z192 u76 76) u100 100)⟩,⟨Z1067,(R Z5094 u78 78),Z1067,Z1067⟩,⟨Z1596,Z5687,Z1596,Z1596⟩,⟨(R u56 Z2736 56),(R Z7117 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z347,(R Z4146 u78 78),Z347,Z347⟩,⟨Z1168,Z5212,Z1168,Z1168⟩,⟨(R (R (R u36 Z1863 36) u44 44) u52 52),(R Z6315 u94 94),(R (R (R u36 Z1863 36) u44 44) u52 52),(R (R (R u36 Z1863 36) u44 44) u52 52)⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7412,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4550,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1255,Z5355,Z1255,Z1255⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6786,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3263 u111 111),Z7567,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3606,(R (R Z7726 u52 52) u64 64),(R u65 Z32 65)⟩,⟨Z957,Z4843,Z957,Z957⟩,⟨(R Z1515 u94 94),Z5540,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2514 113),(R Z6967 u118 118),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z261,Z3864,Z261,Z261⟩,⟨Z1097,(R Z5117 u78 78),Z1097,Z1097⟩,⟨Z1614,Z5737,Z1614,Z1614⟩,⟨Z2807,Z7194,Z2807,Z2807⟩⟩,⟨⟨(R u16 Z364 16),(R Z4185 u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1189,Z5245,Z1189,Z1189⟩,⟨Z1969,(R Z6474 u52 52),Z1969,Z1969⟩,⟨(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u64 64),Z7438,(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u64 64),(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4628,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1305,Z5391,Z1305,Z1305⟩,⟨(R u43 Z2222 43),(R Z6814 u118 118),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3373,(R (R Z7600 u52 52) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3674,(R (R Z7788 u52 52) u94 94),(R u65 Z65 65)⟩,⟨Z992,Z4888,Z992,Z992⟩,⟨Z1532,Z5596,Z1532,Z1532⟩,⟨(R u113 Z2552 113),(R Z7006 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z292,(R Z3978 u78 78),Z292,Z292⟩,⟨Z1113,(R Z5142 u78 78),Z1113,Z1113⟩,⟨Z1660,Z5822,Z1660,Z1660⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),(R Z7233 u52 52),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩,⟨⟨Z395,Z4276,Z395,Z395⟩,⟨(R u56 Z1205 56),Z5285,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2025,Z6617,Z2025,Z2025⟩,⟨Z3153,(R Z7474 u52 52),Z3153,Z3153⟩⟩,⟨⟨Z750,(R Z4760 u78 78),Z750,Z750⟩,⟨(R u92 Z1337 92),Z5432,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 Z2298 45),(R Z6858 u52 52),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3454,(R Z7625 u52 52),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R Z7819 u118 118),(R u65 Z126 65)⟩,⟨(R u92 Z1026 92),(R Z5073 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1577,Z5637,Z1577,Z1577⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z7032 u118 118),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z325,Z4020,Z325,Z325⟩,⟨Z1151,(R Z5182 u78 78),Z1151,Z1151⟩,⟨(R Z1779 u100 100),(R Z6086 u118 118),(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R u60 Z2962 60),(R Z7273 u52 52),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z466,Z4426,Z466,Z466⟩,⟨Z1228,Z5325,Z1228,Z1228⟩,⟨(R u56 Z2059 56),Z6724,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R (R Z3210 u94 94) u110 110) u118 118),(R Z7511 u64 64),(R (R (R Z3210 u94 94) u110 110) u118 118),(R (R (R Z3210 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u16 Z791 16),Z4787,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u92 Z1389 92),Z5462,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z6892 u94 94),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3505,(R Z7657 u94 94),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R Z7683 u118 118),(R u65 Z20 65)⟩,⟨Z922,Z4824,Z922,Z922⟩,⟨Z1471,Z5515,Z1471,Z1471⟩,⟨(R u49 Z2496 49),(R Z6942 u118 118),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R (R Z7851 u64 64) u118 118),(R u1 Z200 1)⟩,⟨Z1072,(R Z5101 u78 78),Z1072,Z1072⟩,⟨Z1602,Z5697,Z1602,Z1602⟩,⟨(R u56 Z2749 56),(R Z7142 u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z351,(R Z4151 u78 78),Z351,Z351⟩,⟨Z1177,Z5220,Z1177,Z1177⟩,⟨(R u109 Z1924 109),Z6406,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u43 Z3015 43),(R Z7419 u118 118),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z554 107),Z4562,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1276,Z5363,Z1276,Z1276⟩,⟨(R Z2177 u44 44),(R Z6792 u64 64),(R Z2177 u44 44),(R Z2177 u44 44)⟩,⟨(R u112 Z3306 112),(R Z7573 u52 52),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R (R Z7772 u94 94) u118 118),(R u1 Z37 1)⟩,⟨Z967,Z4852,Z967,Z967⟩,⟨Z1520,Z5549,Z1520,Z1520⟩,⟨(R u113 Z2518 113),Z6975,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z268,Z3874,Z268,Z268⟩,⟨Z1101,(R Z5125 u78 78),Z1101,Z1101⟩,⟨Z1618,Z5761,Z1618,Z1618⟩,⟨Z2831,Z7200,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z368 16),Z4202,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1193,Z5252,Z1193,Z1193⟩,⟨Z1982,(R Z6513 u52 52),Z1982,Z1982⟩,⟨(R u45 Z3113 45),(R Z7455 u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u109 Z664 109),Z4668,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1313,Z5401,Z1313,Z1313⟩,⟨(R u107 Z2226 107),(R Z6824 u52 52),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3384,(R (R Z7604 u64 64) u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,(R (R Z7792 u94 94) u118 118),(R u65 Z69 65)⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z5057 u78 78),(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1537,Z5606,Z1537,Z1537⟩,⟨(R Z2574 u118 118),(R Z7012 u118 118),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R Z297 u78 78),Z3984,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1124,(R Z5150 u78 78),Z1124,Z1124⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5841,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),Z7240,(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z404 u80 80),Z4331,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u56 Z1210 56),Z5292,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2038,(R (R Z6674 u52 52) u118 118),Z2038,Z2038⟩,⟨Z3178,(R Z7480 u52 52),Z3178,Z3178⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4767 u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u92 Z1347 92),Z5437,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2306 45),(R Z6870 u118 118),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3460,(R (R Z7629 u64 64) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3735,(R Z7828 u118 118),Z139⟩,⟨(R u92 Z1030 92),(R Z5077 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1582,Z5653,Z1582,Z1582⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z7073 u94 94),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z332,Z4047,Z332,Z332⟩,⟨Z1155,Z5195,Z1155,Z1155⟩,⟨Z1784,Z6190,Z1784,Z1784⟩,⟨Z2979,Z7280,Z2979,Z2979⟩⟩,⟨⟨Z478,Z4444,Z478,Z478⟩,⟨Z1233,Z5330,Z1233,Z1233⟩,⟨(R u112 Z2077 112),(R Z6730 u64 64),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R Z3235 u64 64),(R Z7536 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4793,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1394 92),Z5467,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2337 45),Z6902,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3519,(R Z7663 u118 118),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R Z7697 u94 94),(R u65 Z24 65)⟩,⟨Z927,Z4828,Z927,Z927⟩,⟨Z1491,Z5524,Z1491,Z1491⟩,⟨(R u113 Z2506 113),(R Z6954 u52 52),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3848,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1083,(R Z5105 u78 78),Z1083,Z1083⟩,⟨Z1606,Z5711,Z1606,Z1606⟩,⟨Z2787,(R Z7159 u118 118),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z355 16),(R Z4162 u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1181,Z5229,Z1181,Z1181⟩,⟨Z1943,(R Z6429 u52 52),Z1943,Z1943⟩,⟨(R u107 Z3042 107),Z7427,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z559 u76 76),Z4582,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1286,Z5371,Z1286,Z1286⟩,⟨Z2201,Z6798,Z2201,Z2201⟩,⟨Z3321,(R Z7577 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R Z7776 u94 94),(R u1 Z41 1)⟩,⟨Z979,Z4860,Z979,Z979⟩,⟨Z1524,Z5566,Z1524,Z1524⟩,⟨(R u49 Z2527 49),(R Z6981 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z272,Z3878,Z272,Z272⟩,⟨Z1105,(R Z5130 u78 78),Z1105,Z1105⟩,⟨Z1625,Z5768,Z1625,Z1625⟩,⟨(R Z2835 u120 120),(R Z7214 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z380,Z4224,Z380,Z380⟩,⟨Z1197,Z5260,Z1197,Z1197⟩,⟨(R (R Z1994 u110 110) u118 118),(R Z6570 u94 94),(R (R Z1994 u110 110) u118 118),(R (R Z1994 u110 110) u118 118)⟩,⟨(R u109 Z3137 109),(R Z7459 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4751 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1317,Z5417,Z1317,Z1317⟩,⟨(R u107 Z2232 107),(R Z6834 u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3412,(R Z7611 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R Z7798 u52 52),(R u1 Z89 1)⟩,⟨Z1018,(R Z5061 u78 78),Z1018,Z1018⟩,⟨Z1541,Z5611,Z1541,Z1541⟩,⟨(R u113 Z2603 113),(R Z7018 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z308,Z3998,Z308,Z308⟩,⟨(R (R Z1143 u94 94) u118 118),(R Z5165 u78 78),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1731,Z5978,Z1731,Z1731⟩,⟨(R u113 Z2924 113),(R Z7259 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z429,Z4378,Z429,Z429⟩,⟨(R u56 Z1214 56),Z5312,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2046 u111 111),(R (R Z6686 u52 52) u64 64),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z3182 u64 64),(R Z7484 u118 118),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z4772,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R Z1358 u94 94),Z5444,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2311 45),(R (R Z6874 u52 52) u118 118),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3491,(R Z7638 u52 52),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3765,(R Z7834 u52 52),(R u36 Z160 36)⟩,⟨Z1034,(R Z5082 u78 78),Z1034,Z1034⟩,⟨Z1586,Z5664,Z1586,Z1586⟩,⟨(R u49 Z2688 49),(R Z7086 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z336,(R Z4126 u78 78),Z336,Z336⟩,⟨Z1159,Z5201,Z1159,Z1159⟩,⟨(R u107 Z1830 107),Z6226,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2992,(R Z7287 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4468,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1241,Z5339,Z1241,Z1241⟩,⟨(R (R Z2098 u100 100) u120 120),(R Z6743 u52 52),(R (R Z2098 u100 100) u120 120),(R (R Z2098 u100 100) u120 120)⟩,⟨Z3241,(R Z7545 u64 64),Z3241,Z3241⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4800,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1440 92),Z5482,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6908 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3525,(R Z7669 u118 118),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,Z7676,(R u1 Z4 1)⟩,⟨Z904,Z4811,Z904,Z904⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),Z5493,(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z6934,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3813,(R (R Z7843 u52 52) u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨Z1063,(R Z5090 u78 78),Z1063,Z1063⟩,⟨Z1591,Z5681,Z1591,Z1591⟩,⟨(R u113 Z2725 113),(R Z7109 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z344,(R Z4138 u78 78),Z344,Z344⟩,⟨Z1164,Z5209,Z1164,Z1164⟩,⟨(R (R (R u36 Z1858 36) u44 44) u52 52),Z6306,(R (R (R u36 Z1858 36) u44 44) u52 52),(R (R (R u36 Z1858 36) u44 44) u52 52)⟩,⟨Z2997,(R Z7406 u52 52),Z2997,Z2997⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4516,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1252 u120 120),Z5351,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6780,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3260 u111 111),(R (R Z7560 u52 52) u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3602,(R Z7708 u118 118),(R u65 Z29 65)⟩,⟨Z934,Z4837,Z934,Z934⟩,⟨Z1510,Z5532,Z1510,Z1510⟩,⟨(R u113 Z2511 113),Z6964,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1094,(R Z5114 u78 78),Z1094,Z1094⟩,⟨Z1611,Z5731,Z1611,Z1611⟩,⟨(R u56 Z2795 56),(R (R Z7169 u64 64) u118 118),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z360,(R Z4168 u78 78),Z360,Z360⟩,⟨Z1186,Z5239,Z1186,Z1186⟩,⟨Z1966,(R Z6446 u64 64),Z1966,Z1966⟩,⟨(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R Z7433 u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨(R u45 Z625 45),Z4588,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1301,Z5380,Z1301,Z1301⟩,⟨(R Z2206 u110 110),Z6810,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3335,(R Z7597 u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3658,(R Z7784 u94 94),(R u65 Z62 65)⟩,⟨Z988,Z4881,Z988,Z988⟩,⟨Z1529,Z5586,Z1529,Z1529⟩,⟨(R u49 Z2532 49),(R Z7003 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z285,Z3883,Z285,Z285⟩,⟨Z1110,(R Z5138 u78 78),Z1110,Z1110⟩,⟨(R (R Z1647 u28 28) u64 64),Z5788,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u56 Z2844 56),(R Z7226 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z389,Z4252,Z389,Z389⟩,⟨Z1202,Z5271,Z1202,Z1202⟩,⟨Z2018,(R Z6594 u94 94),Z2018,Z2018⟩,⟨(R u109 Z3147 109),Z7468,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z696,(R Z4756 u78 78),Z696,Z696⟩,⟨(R Z1330 u28 28),Z5425,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z6852 u94 94) u118 118),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3436,(R Z7619 u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R (R Z7814 u64 64) u118 118),(R u65 Z117 65)⟩,⟨(R u92 Z1023 92),(R Z5067 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1574,Z5631,Z1574,Z1574⟩,⟨(R u113 Z2616 113),(R Z7029 u52 52),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z320,Z4010,Z320,Z320⟩,⟨Z1148,(R Z5176 u78 78),Z1148,Z1148⟩,⟨Z1774,Z6054,Z1774,Z1774⟩,⟨(R u60 Z2947 60),(R (R Z7264 u64 64) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u65 Z449 65),Z4400,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u56 Z1220 56),Z5319,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2052 56),Z6716,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7503 u94 94),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u16 Z785 16),Z4783,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1385 u28 28),Z5454,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2325 109),(R Z6883 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3500,(R Z7654 u94 94),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3559,(R Z7680 u52 52),(R u1 Z9 1)⟩,⟨Z908,Z4815,Z908,Z908⟩,⟨Z1466,Z5510,Z1466,Z1466⟩,⟨(R u49 Z2491 49),Z6939,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3827,(R (R Z7847 u52 52) u64 64),(R (R Z193 u76 76) u100 100)⟩,⟨Z1068,(R Z5095 u78 78),Z1068,Z1068⟩,⟨Z1599,Z5691,Z1599,Z1599⟩,⟨(R u56 Z2745 56),(R Z7139 u94 94),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z348,(R Z4148 u78 78),Z348,Z348⟩,⟨Z1172,Z5214,Z1172,Z1172⟩,⟨Z1890,(R Z6334 u118 118),Z1890,Z1890⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7414 u94 94),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u43 Z528 43),Z4552,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1258,Z5356,Z1258,Z1258⟩,⟨Z2155,Z6787,Z2155,Z2155⟩,⟨(R u112 Z3293 112),(R Z7569 u94 94),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R Z7728 u118 118),(R u65 Z34 65)⟩,⟨Z958,Z4847,Z958,Z958⟩,⟨(R Z1516 u94 94),Z5543,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2515 113),Z6969,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z262,Z3866,Z262,Z262⟩,⟨Z1098,(R Z5119 u78 78),Z1098,Z1098⟩,⟨Z1615,Z5741,Z1615,Z1615⟩,⟨Z2827,Z7196,Z2827,Z2827⟩⟩,⟨⟨Z365,(R Z4186 u78 78),Z365,Z365⟩,⟨Z1190,Z5246,Z1190,Z1190⟩,⟨Z1970,(R Z6478 u118 118),Z1970,Z1970⟩,⟨Z3105,Z7442,Z3105,Z3105⟩⟩,⟨⟨(R u109 Z659 109),Z4644,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1306,Z5395,Z1306,Z1306⟩,⟨(R u43 Z2223 43),(R Z6820 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3375,(R (R Z7601 u94 94) u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R (R Z7789 u52 52) u94 94),(R u65 Z66 65)⟩,⟨Z995,Z4892,Z995,Z995⟩,⟨Z1534,Z5597,Z1534,Z1534⟩,⟨(R u113 Z2556 113),(R Z7007 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z3979 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1114,(R Z5146 u78 78),Z1114,Z1114⟩,⟨(R u92 Z1669 92),Z5826,(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),(R Z7234 u118 118),(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩⟩,⟨⟨Z398,Z4288,Z398,Z398⟩,⟨Z1207,Z5286,Z1207,Z1207⟩,⟨Z2026,(R Z6638 u118 118),Z2026,Z2026⟩,⟨Z3158,(R Z7475 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z761,(R Z4761 u78 78),Z761,Z761⟩,⟨Z1341,Z5433,Z1341,Z1341⟩,⟨(R u45 Z2299 45),Z6863,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3455,(R (R Z7626 u52 52) u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R (R Z7823 u52 52) u118 118),(R u65 Z127 65)⟩,⟨Z1027,(R Z5074 u78 78),Z1027,Z1027⟩,⟨Z1579,Z5641,Z1579,Z1579⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7033 u64 64) u118 118),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z328,Z4043,Z328,Z328⟩,⟨Z1152,(R Z5192 u78 78),Z1152,Z1152⟩,⟨(R Z1780 u100 100),Z6094,(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨Z2965,Z7275,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z471 12),Z4430,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1229,Z5326,Z1229,Z1229⟩,⟨(R u56 (R u36 Z2061 36) 56),Z6725,(R u56 (R u36 Z2061 36) 56),(R u56 (R u36 Z2061 36) 56)⟩,⟨Z3211,(R Z7531 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4788,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u92 Z1390 92),Z5463,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2334 45),(R Z6896 u52 52),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3506,(R Z7658 u94 94),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R (R Z7684 u64 64) u118 118),(R u65 Z21 65)⟩,⟨Z923,Z4825,Z923,Z923⟩,⟨Z1477,Z5519,Z1477,Z1477⟩,⟨(R u49 Z2499 49),Z6943,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3831,(R Z7852 u64 64),(R u1 Z206 1)⟩,⟨Z1076,(R Z5102 u78 78),Z1076,Z1076⟩,⟨Z1603,Z5707,Z1603,Z1603⟩,⟨(R u56 Z2750 56),(R (R Z7144 u64 64) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z352,(R Z4152 u78 78),Z352,Z352⟩,⟨Z1178,Z5221,Z1178,Z1178⟩,⟨(R u109 Z1925 109),(R Z6414 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u43 Z3018 43),(R Z7422 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z556 107),Z4564,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1279,Z5365,Z1279,Z1279⟩,⟨(R Z2178 u44 44),Z6793,(R Z2178 u44 44),(R Z2178 u44 44)⟩,⟨(R (R Z3312 u120 120) u124 124),(R Z7574 u118 118),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7773 u94 94),(R u1 Z38 1)⟩,⟨Z968,Z4853,Z968,Z968⟩,⟨Z1521,Z5550,Z1521,Z1521⟩,⟨(R u113 Z2519 113),(R Z6977 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z269,Z3875,Z269,Z269⟩,⟨Z1102,(R Z5126 u78 78),Z1102,Z1102⟩,⟨Z1620,Z5762,Z1620,Z1620⟩,⟨Z2832,(R Z7206 u94 94),Z2832,Z2832⟩⟩,⟨⟨(R u16 Z370 16),Z4212,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1194,Z5256,Z1194,Z1194⟩,⟨(R (R Z1990 u110 110) u118 118),(R Z6514 u52 52),(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,⟨(R u45 Z3115 45),(R (R Z7456 u52 52) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z665 u78 78),Z4688,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1314,Z5402,Z1314,Z1314⟩,⟨(R u107 Z2228 107),(R Z6825 u118 118),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3385,(R Z7607 u52 52),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,(R (R (R Z7793 u64 64) u94 94) u118 118),(R u65 Z70 65)⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z5058 u78 78),(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1538,Z5607,Z1538,Z1538⟩,⟨Z2575,Z7013,Z2575,Z2575⟩⟩,⟨⟨(R Z298 u78 78),Z3986,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1127,(R Z5151 u78 78),Z1127,Z1127⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5842,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2893,Z7242,Z2893,Z2893⟩⟩,⟨⟨(R Z405 u80 80),Z4340,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u56 Z1211 56),Z5296,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2041,(R Z6677 u52 52),Z2041,Z2041⟩,⟨(R Z3179 u64 64),(R Z7481 u52 52),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4768,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u92 Z1348 92),Z5441,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2307 45),Z6871,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3464,(R Z7631 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R (R Z7829 u64 64) u118 118),Z141⟩,⟨Z1031,(R Z5078 u78 78),Z1031,Z1031⟩,⟨Z1583,Z5657,Z1583,Z1583⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z7077 u52 52),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z333,Z4048,Z333,Z333⟩,⟨Z1156,Z5197,Z1156,Z1156⟩,⟨(R u43 (R u36 Z1789 36) 43),(R Z6197 u94 94),(R u43 (R u36 Z1789 36) 43),(R u43 (R u36 Z1789 36) 43)⟩,⟨Z2989,(R Z7284 u52 52),Z2989,Z2989⟩⟩,⟨⟨Z484,Z4462,Z484,Z484⟩,⟨Z1235,Z5333,Z1235,Z1235⟩,⟨Z2079,Z6736,Z2079,Z2079⟩,⟨(R Z3236 u64 64),(R (R Z7538 u64 64) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4797,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1395 92),Z5471,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2338 45),Z6903,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3521,Z7664,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R Z7699 u94 94),(R u65 Z25 65)⟩,⟨Z930,Z4830,Z930,Z930⟩,⟨Z1503,Z5525,Z1503,Z1503⟩,⟨(R u113 Z2507 113),Z6959,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1089,(R Z5107 u78 78),Z1089,Z1089⟩,⟨Z1607,Z5715,Z1607,Z1607⟩,⟨(R u56 Z2790 56),Z7160,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z356,(R Z4164 u78 78),Z356,Z356⟩,⟨Z1182,Z5233,Z1182,Z1182⟩,⟨Z1955,(R Z6430 u52 52),Z1955,Z1955⟩,⟨(R u107 Z3044 107),Z7428,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4584,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1287,Z5372,Z1287,Z1287⟩,⟨(R Z2202 u110 110),Z6800,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3322,(R Z7579 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3652,(R (R Z7777 u52 52) u94 94),(R u1 Z42 1)⟩,⟨Z983,Z4861,Z983,Z983⟩,⟨Z1525,Z5570,Z1525,Z1525⟩,⟨(R u49 Z2528 49),(R Z6983 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z273,Z3879,Z273,Z273⟩,⟨Z1106,(R Z5131 u78 78),Z1106,Z1106⟩,⟨Z1627,Z5772,Z1627,Z1627⟩,⟨(R Z2836 u120 120),Z7215,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z382,Z4228,Z382,Z382⟩,⟨Z1198,Z5262,Z1198,Z1198⟩,⟨(R (R Z1995 u110 110) u118 118),(R Z6574 u94 94),(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,⟨(R u109 Z3139 109),(R (R Z7460 u64 64) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4752 u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1324,Z5420,Z1324,Z1324⟩,⟨(R u107 Z2234 107),(R Z6848 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3417,(R Z7613 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R Z7803 u52 52),(R u1 Z91 1)⟩,⟨Z1019,(R Z5062 u78 78),Z1019,Z1019⟩,⟨Z1544,Z5615,Z1544,Z1544⟩,⟨(R u113 Z2604 113),(R Z7022 u52 52),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z309,Z3999,Z309,Z309⟩,⟨(R Z1144 u118 118),(R Z5166 u78 78),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u36 Z1742 36),(R Z6009 u52 52),(R u36 Z1742 36),(R u36 Z1742 36)⟩,⟨(R u113 Z2928 113),(R (R Z7260 u52 52) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4379,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1215,Z5313,Z1215,Z1215⟩,⟨(R Z2047 u111 111),(R (R Z6687 u52 52) u64 64),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3183,(R (R Z7485 u64 64) u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z779 16),Z4773,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1360,Z5446,Z1360,Z1360⟩,⟨(R u45 Z2312 45),(R Z6875 u52 52),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3493,(R Z7639 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3769,(R Z7835 u52 52),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u92 Z1035 92),(R Z5086 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1587,Z5665,Z1587,Z1587⟩,⟨(R u49 Z2694 49),Z7095,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z340,(R Z4128 u78 78),Z340,Z340⟩,⟨Z1160,Z5202,Z1160,Z1160⟩,⟨(R Z1833 u100 100),(R Z6229 u64 64),(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R Z2993 u124 124),(R (R Z7289 u64 64) u118 118),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4476,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1244,Z5341,Z1244,Z1244⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6755 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3242,(R Z7552 u52 52),Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4801,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1441 92),Z5486,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6912 u52 52),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3540,Z7670,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,(R Z7677 u64 64),(R u1 Z5 1)⟩,⟨Z905,Z4812,Z905,Z905⟩,⟨(R (R u92 (R Z1463 u76 76) 92) u124 124),Z5497,(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R u92 (R Z1463 u76 76) 92) u124 124)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z6935,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R Z190 u100 100),Z3817,(R (R Z7844 u52 52) u118 118),(R Z190 u100 100)⟩,⟨Z1064,(R Z5091 u78 78),Z1064,Z1064⟩,⟨Z1592,Z5685,Z1592,Z1592⟩,⟨(R u113 Z2726 113),Z7110,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z345,(R Z4142 u78 78),Z345,Z345⟩,⟨Z1165,Z5210,Z1165,Z1165⟩,⟨(R (R u36 Z1859 36) u44 44),(R Z6313 u94 94),(R (R u36 Z1859 36) u44 44),(R (R u36 Z1859 36) u44 44)⟩,⟨(R Z2998 u124 124),(R Z7410 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z512,Z4532,Z512,Z512⟩,⟨(R Z1253 u120 120),Z5352,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6781,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3261 u111 111),(R (R Z7563 u64 64) u118 118),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3603,(R Z7711 u64 64),(R u65 Z30 65)⟩,⟨Z936,Z4838,Z936,Z936⟩,⟨(R Z1513 u94 94),Z5534,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2512 113),Z6965,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3862,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1095,(R Z5115 u78 78),Z1095,Z1095⟩,⟨Z1612,Z5732,Z1612,Z1612⟩,⟨(R u56 Z2796 56),Z7191,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4182 u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1187,Z5240,Z1187,Z1187⟩,⟨Z1967,(R Z6458 u94 94),Z1967,Z1967⟩,⟨(R u60 (R (R (R Z3076 u28 28) u44 44) u52 52) 60),(R Z7435 u94 94),(R u60 (R (R (R Z3076 u28 28) u44 44) u52 52) 60),(R u60 (R (R (R Z3076 u28 28) u44 44) u52 52) 60)⟩⟩,⟨⟨(R u45 Z628 45),Z4624,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1302,Z5381,Z1302,Z1302⟩,⟨(R u43 Z2216 43),Z6812,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3337,(R Z7598 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,(R (R Z7786 u64 64) u94 94),(R u65 Z63 65)⟩,⟨Z989,Z4882,Z989,Z989⟩,⟨Z1530,Z5591,Z1530,Z1530⟩,⟨(R u113 Z2550 113),(R (R Z7004 u52 52) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z286,Z3884,Z286,Z286⟩,⟨Z1111,(R Z5140 u78 78),Z1111,Z1111⟩,⟨(R u92 Z1656 92),Z5817,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u56 Z2850 56),(R Z7229 u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z391,Z4270,Z391,Z391⟩,⟨Z1203,Z5275,Z1203,Z1203⟩,⟨Z2020,(R Z6609 u52 52),Z2020,Z2020⟩,⟨(R u109 Z3150 109),(R Z7470 u118 118),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z724,(R Z4757 u78 78),Z724,Z724⟩,⟨(R u92 Z1335 92),Z5429,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R (R Z6855 u64 64) u94 94),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3437,(R (R Z7623 u52 52) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R Z7816 u64 64),(R u65 Z118 65)⟩,⟨(R u92 Z1024 92),(R Z5071 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1575,Z5632,Z1575,Z1575⟩,⟨(R u113 Z2617 113),(R (R Z7030 u52 52) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z321,Z4011,Z321,Z321⟩,⟨Z1149,(R Z5177 u78 78),Z1149,Z1149⟩,⟨Z1775,(R Z6066 u94 94),Z1775,Z1775⟩,⟨(R u60 Z2958 60),Z7269,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z455,Z4416,Z455,Z455⟩,⟨(R u56 Z1221 56),Z5320,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 (R u36 Z2055 36) 56),Z6719,(R u56 (R u36 Z2055 36) 56),(R u56 (R u36 Z2055 36) 56)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u118 118),Z7504,(R (R (R Z3208 u94 94) u110 110) u118 118),(R (R (R Z3208 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4784,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u92 Z1387 92),Z5456,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2326 109),Z6886,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3501,(R (R Z7655 u52 52) u94 94),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R (R Z7681 u52 52) u64 64),(R u1 Z18 1)⟩,⟨Z920,Z4816,Z920,Z920⟩,⟨Z1467,Z5511,Z1467,Z1467⟩,⟨(R u49 Z2492 49),Z6940,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z194,Z3828,(R (R Z7848 u52 52) u64 64),Z194⟩,⟨Z1070,(R Z5096 u78 78),Z1070,Z1070⟩,⟨Z1600,Z5692,Z1600,Z1600⟩,⟨(R u56 Z2746 56),(R (R Z7140 u52 52) u94 94),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z349,(R Z4149 u78 78),Z349,Z349⟩,⟨Z1175,Z5215,Z1175,Z1175⟩,⟨(R u45 Z1892 45),Z6350,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7417,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u43 Z531 43),Z4558,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1270,Z5361,Z1270,Z1270⟩,⟨Z2175,(R Z6788 u52 52),Z2175,Z2175⟩,⟨Z3294,Z7570,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z35,Z3616,(R Z7770 u94 94),Z35⟩,⟨Z959,Z4848,Z959,Z959⟩,⟨(R Z1517 u94 94),Z5544,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2516 113),(R Z6970 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z263,Z3868,Z263,Z263⟩,⟨Z1099,(R Z5120 u78 78),Z1099,Z1099⟩,⟨Z1616,Z5742,Z1616,Z1616⟩,⟨Z2828,(R Z7197 u52 52),Z2828,Z2828⟩⟩,⟨⟨Z366,(R Z4187 u78 78),Z366,Z366⟩,⟨Z1191,Z5247,Z1191,Z1191⟩,⟨Z1973,(R Z6498 u94 94),Z1973,Z1973⟩,⟨(R u45 Z3108 45),(R Z7453 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 Z660 109),Z4648,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1307,Z5396,Z1307,Z1307⟩,⟨(R u43 Z2224 43),Z6821,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3378,(R Z7602 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R (R (R Z7790 u52 52) u64 64) u94 94),(R u65 Z67 65)⟩,⟨Z1001,Z4893,Z1001,Z1001⟩,⟨Z1535,Z5598,Z1535,Z1535⟩,⟨(R u113 Z2557 113),(R (R Z7008 u64 64) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z3980 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1115,(R Z5147 u78 78),Z1115,Z1115⟩,⟨(R (R Z1675 u80 80) u94 94),Z5827,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7236,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z400 u80 80),Z4329,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 Z1208 56),Z5290,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2032,Z6646,Z2032,Z2032⟩,⟨Z3167,Z7476,Z3167,Z3167⟩⟩,⟨⟨Z764,(R Z4762 u78 78),Z764,Z764⟩,⟨Z1342,Z5435,Z1342,Z1342⟩,⟨(R u45 Z2300 45),(R Z6864 u52 52),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3456,(R Z7627 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R Z7824 u52 52),(R u65 Z128 65)⟩,⟨Z1028,(R Z5075 u78 78),Z1028,Z1028⟩,⟨Z1580,Z5642,Z1580,Z1580⟩,⟨(R (R Z2677 u100 100) u120 120),Z7050,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z330,Z4044,Z330,Z330⟩,⟨Z1153,Z5193,Z1153,Z1153⟩,⟨(R Z1781 u100 100),Z6174,(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨Z2971,(R Z7277 u64 64),Z2971,Z2971⟩⟩,⟨⟨(R u12 Z472 12),Z4432,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1230,Z5327,Z1230,Z1230⟩,⟨(R u56 Z2065 56),(R Z6726 u52 52),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R Z3232 u64 64),(R (R Z7534 u52 52) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4789,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1391 92),Z5465,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2335 45),(R Z6897 u118 118),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3512,(R (R Z7659 u64 64) u94 94),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,(R Z7686 u64 64),(R u65 Z22 65)⟩,⟨Z924,Z4826,Z924,Z924⟩,⟨Z1489,Z5520,Z1489,Z1489⟩,⟨(R u49 Z2502 49),(R Z6945 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3842,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1077,(R Z5103 u78 78),Z1077,Z1077⟩,⟨Z1604,Z5709,Z1604,Z1604⟩,⟨Z2754,Z7149,Z2754,Z2754⟩⟩,⟨⟨Z353,(R Z4158 u78 78),Z353,Z353⟩,⟨Z1179,Z5222,Z1179,Z1179⟩,⟨(R u109 Z1931 109),Z6418,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u107 Z3037 107),(R Z7425 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4566,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1281,Z5366,Z1281,Z1281⟩,⟨(R Z2179 u44 44),Z6794,(R Z2179 u44 44),(R Z2179 u44 44)⟩,⟨Z3318,Z7575,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R Z7774 u94 94),(R u1 Z39 1)⟩,⟨Z970,Z4857,Z970,Z970⟩,⟨Z1522,Z5560,Z1522,Z1522⟩,⟨(R u113 Z2521 113),(R Z6978 u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z270,Z3876,Z270,Z270⟩,⟨Z1103,(R Z5127 u78 78),Z1103,Z1103⟩,⟨Z1622,Z5766,Z1622,Z1622⟩,⟨Z2833,(R Z7210 u52 52),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z371 16),Z4214,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1195,Z5257,Z1195,Z1195⟩,⟨(R Z1991 u110 110),(R Z6518 u118 118),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u45 Z3121 45),(R (R Z7457 u94 94) u118 118),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u16 Z673 16),Z4692,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1315,Z5406,Z1315,Z1315⟩,⟨(R u107 Z2229 107),(R Z6830 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3388,(R Z7608 u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R (R Z7795 u64 64) u94 94),(R u65 Z71 65)⟩,⟨Z1016,(R Z5059 u78 78),Z1016,Z1016⟩,⟨Z1539,Z5609,Z1539,Z1539⟩,⟨(R u49 Z2588 49),(R Z7015 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3988,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1133,(R Z5155 u78 78),Z1133,Z1133⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5852,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2902 49),Z7246,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z406,Z4364,Z406,Z406⟩,⟨Z1212,Z5301,Z1212,Z1212⟩,⟨(R Z2043 u111 111),(R Z6678 u52 52),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z3180 u64 64),(R (R Z7482 u52 52) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4769,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u92 Z1349 92),Z5442,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2309 45),Z6872,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3488,(R Z7634 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3756,(R Z7831 u64 64),(R u12 Z158 12)⟩,⟨(R u92 Z1032 92),(R Z5080 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1584,Z5661,Z1584,Z1584⟩,⟨Z2681,(R Z7078 u118 118),Z2681,Z2681⟩⟩,⟨⟨Z334,(R Z4122 u78 78),Z334,Z334⟩,⟨Z1157,Z5198,Z1157,Z1157⟩,⟨(R u107 Z1827 107),(R Z6198 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2990,(R Z7285 u52 52),Z2990,Z2990⟩⟩,⟨⟨Z495,Z4464,Z495,Z495⟩,⟨Z1238,Z5334,Z1238,Z1238⟩,⟨(R u112 Z2084 112),(R Z6739 u94 94),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z3238,(R Z7541 u52 52),Z3238,Z3238⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4798,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1397,Z5472,Z1397,Z1397⟩,⟨(R u45 Z2339 45),Z6904,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3522,Z7667,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R (R Z7700 u52 52) u94 94),(R u65 Z26 65)⟩,⟨Z931,Z4831,Z931,Z931⟩,⟨Z1506,Z5526,Z1506,Z1506⟩,⟨(R u113 Z2508 113),Z6960,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3858,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1090,(R Z5108 u78 78),Z1090,Z1090⟩,⟨Z1608,Z5716,Z1608,Z1608⟩,⟨(R u56 Z2791 56),(R (R Z7163 u52 52) u118 118),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z357,(R Z4165 u78 78),Z357,Z357⟩,⟨Z1183,Z5235,Z1183,Z1183⟩,⟨Z1962,(R Z6434 u118 118),Z1962,Z1962⟩,⟨(R u107 Z3045 107),(R Z7429 u52 52),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4585,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1292,Z5374,Z1292,Z1292⟩,⟨(R Z2203 u110 110),(R Z6801 u52 52),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3325,(R Z7583 u52 52),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3653,(R (R Z7778 u94 94) u118 118),(R u1 Z43 1)⟩,⟨Z984,Z4862,Z984,Z984⟩,⟨Z1526,Z5571,Z1526,Z1526⟩,⟨(R u49 Z2529 49),(R Z6987 u52 52),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z276,Z3880,Z276,Z276⟩,⟨Z1107,(R Z5132 u78 78),Z1107,Z1107⟩,⟨(R u16 Z1628 16),Z5773,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2837 u120 120),(R Z7218 u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z383,Z4232,Z383,Z383⟩,⟨Z1199,Z5266,Z1199,Z1199⟩,⟨Z1996,(R (R Z6581 u52 52) u94 94),Z1996,Z1996⟩,⟨(R u109 Z3141 109),(R Z7463 u52 52),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4753 u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1325,Z5421,Z1325,Z1325⟩,⟨(R u107 Z2238 107),(R Z6849 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3418,(R Z7614 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R (R Z7808 u52 52) u118 118),(R u1 Z100 1)⟩,⟨(R u92 Z1020 92),(R Z5063 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1545,Z5616,Z1545,Z1545⟩,⟨(R u113 Z2605 113),(R Z7023 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z310,Z4002,Z310,Z310⟩,⟨(R (R Z1145 u94 94) u118 118),(R Z5170 u78 78),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨(R u36 Z1743 36),Z6034,(R u36 Z1743 36),(R u36 Z1743 36)⟩,⟨(R u113 Z2937 113),(R (R Z7261 u94 94) u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4382,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 Z1216 56),Z5315,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2048 u111 111),(R Z6694 u118 118),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z3184 u64 64),(R Z7487 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u16 Z780 16),Z4774,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1371,Z5448,Z1371,Z1371⟩,⟨(R u109 Z2322 109),(R Z6876 u52 52),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3495,Z7640,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z173,Z3773,(R (R Z7836 u52 52) u64 64),Z173⟩,⟨Z1038,(R Z5087 u78 78),Z1038,Z1038⟩,⟨Z1588,Z5666,Z1588,Z1588⟩,⟨(R u113 Z2718 113),(R Z7098 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z341,(R Z4130 u78 78),Z341,Z341⟩,⟨Z1161,Z5206,Z1161,Z1161⟩,⟨(R u36 Z1838 36),(R Z6231 u64 64),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2994 u124 124),(R Z7291 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4488,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1249 u120 120),Z5342,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6758,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z3246,(R (R Z7557 u52 52) u118 118),Z3246,Z3246⟩⟩,⟨⟨Z883,Z4802,Z883,Z883⟩,⟨(R u92 Z1444 92),Z5487,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u112 Z2478 112),(R Z6913 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3545,(R Z7673 u52 52),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3555,(R (R Z7678 u52 52) u118 118),(R u1 Z7 1)⟩,⟨Z906,Z4813,Z906,Z906⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u124 124),Z5498,(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R Z6937 u94 94),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3823,(R (R (R Z7845 u52 52) u64 64) u118 118),(R (R Z191 u76 76) u100 100)⟩,⟨Z1065,(R Z5092 u78 78),Z1065,Z1065⟩,⟨Z1594,Z5686,Z1594,Z1594⟩,⟨(R Z2731 u118 118),(R Z7114 u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z346,(R Z4144 u78 78),Z346,Z346⟩,⟨Z1167,Z5211,Z1167,Z1167⟩,⟨(R (R (R u36 Z1862 36) u44 44) u52 52),(R Z6314 u94 94),(R (R (R u36 Z1862 36) u44 44) u52 52),(R (R (R u36 Z1862 36) u44 44) u52 52)⟩,⟨Z2999,Z7411,Z2999,Z2999⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4548,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1254,Z5353,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6784 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3262 u111 111),(R Z7565 u64 64),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3604,(R (R Z7723 u52 52) u118 118),(R u65 Z31 65)⟩,⟨Z941,Z4839,Z941,Z941⟩,⟨(R Z1514 u94 94),Z5536,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2513 113),(R Z6966 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,⟨Z1096,(R Z5116 u78 78),Z1096,Z1096⟩,⟨Z1613,Z5736,Z1613,Z1613⟩,⟨(R u56 Z2797 56),(R Z7193 u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4184 u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1188,Z5241,Z1188,Z1188⟩,⟨Z1968,Z6470,Z1968,Z1968⟩,⟨(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u64 64),Z7436,(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u64 64),(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4626,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1304,Z5390,Z1304,Z1304⟩,⟨(R u43 Z2217 43),(R Z6813 u52 52),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3372,(R Z7599 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R (R (R Z7787 u52 52) u94 94) u118 118),(R u65 Z64 65)⟩,⟨Z990,Z4883,Z990,Z990⟩,⟨Z1531,Z5592,Z1531,Z1531⟩,⟨(R u113 Z2551 113),(R (R Z7005 u94 94) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z289,Z3885,Z289,Z289⟩,⟨Z1112,(R Z5141 u78 78),Z1112,Z1112⟩,⟨(R u92 Z1658 92),Z5821,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u56 Z2856 56),Z7232,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z392,Z4274,Z392,Z392⟩,⟨Z1204,Z5276,Z1204,Z1204⟩,⟨Z2021,(R Z6610 u52 52),Z2021,Z2021⟩,⟨(R u109 Z3151 109),(R Z7473 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4758 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u92 Z1336 92),Z5430,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 Z2297 45),Z6857,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3452,(R Z7624 u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R Z7818 u52 52),(R u65 Z125 65)⟩,⟨Z1025,(R Z5072 u78 78),Z1025,Z1025⟩,⟨Z1576,Z5636,Z1576,Z1576⟩,⟨Z2626,(R Z7031 u118 118),Z2626,Z2626⟩⟩,⟨⟨Z323,Z4012,Z323,Z323⟩,⟨Z1150,(R Z5181 u78 78),Z1150,Z1150⟩,⟨(R Z1778 u100 100),Z6074,(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u60 Z2959 60),(R Z7271 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z459,Z4420,Z459,Z459⟩,⟨Z1222,Z5321,Z1222,Z1222⟩,⟨(R u36 Z2056 36),(R Z6722 u94 94),(R u36 Z2056 36),(R u36 Z2056 36)⟩,⟨(R (R (R Z3209 u94 94) u110 110) u118 118),(R Z7507 u52 52),(R (R (R Z3209 u94 94) u110 110) u118 118),(R (R (R Z3209 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4785,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u92 Z1388 92),Z5457,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2327 109),Z6889,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3503,(R (R Z7656 u94 94) u118 118),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z7682 u118 118),(R u65 Z19 65)⟩,⟨Z921,Z4820,Z921,Z921⟩,⟨Z1468,Z5514,Z1468,Z1468⟩,⟨(R u49 Z2495 49),(R Z6941 u52 52),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R (R Z7850 u64 64) u118 118),(R u1 Z195 1)⟩,⟨Z1071,(R Z5100 u78 78),Z1071,Z1071⟩,⟨Z1601,Z5696,Z1601,Z1601⟩,⟨(R u56 Z2748 56),(R (R Z7141 u94 94) u118 118),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z350,(R Z4150 u78 78),Z350,Z350⟩,⟨Z1176,Z5216,Z1176,Z1176⟩,⟨(R u109 Z1918 109),Z6402,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7418 u52 52),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u107 Z551 107),Z4560,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1275,Z5362,Z1275,Z1275⟩,⟨(R Z2176 u44 44),(R Z6789 u118 118),(R Z2176 u44 44),(R Z2176 u44 44)⟩,⟨(R u112 Z3300 112),Z7571,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R (R Z7771 u52 52) u94 94),(R u1 Z36 1)⟩,⟨Z962,Z4849,Z962,Z962⟩,⟨Z1518,Z5545,Z1518,Z1518⟩,⟨(R u113 Z2517 113),(R Z6973 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,Z3873,Z267,Z267⟩,⟨Z1100,(R Z5121 u78 78),Z1100,Z1100⟩,⟨Z1617,Z5752,Z1617,Z1617⟩,⟨Z2830,Z7199,Z2830,Z2830⟩⟩,⟨⟨(R u16 Z367 16),(R Z4188 u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1192,Z5248,Z1192,Z1192⟩,⟨Z1976,Z6506,Z1976,Z1976⟩,⟨(R u45 Z3111 45),(R Z7454 u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u109 Z663 109),Z4652,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1312,Z5397,Z1312,Z1312⟩,⟨(R (R u43 Z2225 43) u44 44),Z6823,(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,⟨Z3382,(R Z7603 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R (R Z7791 u94 94) u118 118),(R u65 Z68 65)⟩,⟨(R (R Z1011 u28 28) u52 52),Z4903,(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1536,Z5602,Z1536,Z1536⟩,⟨(R u113 Z2558 113),(R Z7011 u52 52),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z296,Z3983,Z296,Z296⟩,⟨Z1122,(R Z5149 u78 78),Z1122,Z1122⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5837,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),(R Z7239 u94 94),(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z403 u80 80),Z4330,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1209,Z5291,Z1209,Z1209⟩,⟨Z2035,(R Z6653 u52 52),Z2035,Z2035⟩,⟨Z3176,(R (R Z7479 u52 52) u118 118),Z3176,Z3176⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4766 u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1343,Z5436,Z1343,Z1343⟩,⟨(R u45 Z2301 45),(R Z6869 u52 52),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3458,(R Z7628 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R (R Z7826 u52 52) u64 64),(R u65 Z130 65)⟩,⟨(R u92 Z1029 92),(R Z5076 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1581,Z5652,Z1581,Z1581⟩,⟨(R (R Z2678 u100 100) u124 124),Z7069,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z331,Z4046,Z331,Z331⟩,⟨Z1154,Z5194,Z1154,Z1154⟩,⟨Z1782,Z6182,Z1782,Z1782⟩,⟨Z2978,(R Z7278 u52 52),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z475 12),Z4442,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1232,Z5329,Z1232,Z1232⟩,⟨(R u56 (R u36 Z2068 36) 56),(R Z6727 u118 118),(R u56 (R u36 Z2068 36) 56),(R u56 (R u36 Z2068 36) 56)⟩,⟨(R Z3234 u64 64),(R (R Z7535 u94 94) u118 118),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4792,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1393 92),Z5466,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2336 45),(R Z6900 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3517,(R Z7662 u52 52),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z7687 u64 64),(R u65 Z23 65)⟩,⟨Z926,Z4827,Z926,Z926⟩,⟨Z1490,Z5521,Z1490,Z1490⟩,⟨(R u49 Z2505 49),(R Z6950 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3847,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1082,(R Z5104 u78 78),Z1082,Z1082⟩,⟨Z1605,Z5710,Z1605,Z1605⟩,⟨Z2759,(R Z7158 u52 52),Z2759,Z2759⟩⟩,⟨⟨Z354,(R Z4160 u78 78),Z354,Z354⟩,⟨Z1180,Z5225,Z1180,Z1180⟩,⟨Z1939,Z6422,Z1939,Z1939⟩,⟨(R u107 Z3041 107),Z7426,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4568,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1283,Z5367,Z1283,Z1283⟩,⟨Z2197,(R Z6797 u94 94),Z2197,Z2197⟩,⟨Z3319,Z7576,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R (R Z7775 u64 64) u94 94),(R u1 Z40 1)⟩,⟨Z971,Z4858,Z971,Z971⟩,⟨Z1523,Z5565,Z1523,Z1523⟩,⟨Z2522,Z6980,Z2522,Z2522⟩⟩,⟨⟨Z271,Z3877,Z271,Z271⟩,⟨Z1104,(R Z5128 u78 78),Z1104,Z1104⟩,⟨Z1624,Z5767,Z1624,Z1624⟩,⟨(R Z2834 u120 120),Z7212,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 Z373 16),Z4216,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1196,Z5258,Z1196,Z1196⟩,⟨(R (R Z1993 u110 110) u118 118),Z6526,(R (R Z1993 u110 110) u118 118),(R (R Z1993 u110 110) u118 118)⟩,⟨(R u109 Z3134 109),(R Z7458 u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z679,Z4732,Z679,Z679⟩,⟨Z1316,Z5407,Z1316,Z1316⟩,⟨(R u107 Z2230 107),Z6833,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3403,Z7609,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z88,Z3686,(R (R Z7796 u64 64) u94 94),Z88⟩,⟨(R u92 Z1017 92),(R Z5060 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1540,Z5610,Z1540,Z1540⟩,⟨(R u113 Z2602 113),(R Z7017 u52 52),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3996,Z300,Z300⟩,⟨(R Z1142 u94 94),(R Z5156 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5862,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2921 113),(R Z7257 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4370,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1213,Z5302,Z1213,Z1213⟩,⟨(R Z2044 u111 111),(R (R Z6685 u52 52) u64 64),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R Z3181 u64 64),(R Z7483 u118 118),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z776 u111 111),Z4771,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1353,Z5443,Z1353,Z1353⟩,⟨(R u45 Z2310 45),(R Z6873 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3489,Z7637,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3763,(R (R Z7833 u52 52) u118 118),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u92 Z1033 92),(R Z5081 u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1585,Z5662,Z1585,Z1585⟩,⟨(R u49 Z2682 49),(R Z7081 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z335,(R Z4124 u78 78),Z335,Z335⟩,⟨Z1158,Z5200,Z1158,Z1158⟩,⟨(R u107 Z1828 107),(R Z6218 u118 118),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2991,(R (R Z7286 u52 52) u64 64),Z2991,Z2991⟩⟩,⟨⟨Z505,Z4466,Z505,Z505⟩,⟨Z1239,Z5338,Z1239,Z1239⟩,⟨(R u112 Z2090 112),Z6742,(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨Z3239,Z7543,Z3239,Z3239⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4799,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1412,Z5481,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6905,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3524,(R Z7668 u52 52),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3598,(R (R Z7701 u94 94) u118 118),(R u65 Z27 65)⟩,⟨Z932,Z4832,Z932,Z932⟩,⟨Z1507,Z5530,Z1507,Z1507⟩,⟨(R u113 Z2509 113),(R Z6962 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,(R Z5109 u78 78),Z1091,Z1091⟩,⟨Z1609,Z5726,Z1609,Z1609⟩,⟨(R u56 Z2793 56),(R Z7164 u52 52),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4166 u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1184,Z5236,Z1184,Z1184⟩,⟨Z1964,Z6438,Z1964,Z1964⟩,⟨(R Z3047 u124 124),(R Z7430 u118 118),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4586,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨Z1293,Z5375,Z1293,Z1293⟩,⟨(R Z2204 u110 110),Z6806,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3326,(R Z7584 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,(R (R Z7782 u52 52) u94 94),(R u1 Z44 1)⟩,⟨Z985,Z4866,Z985,Z985⟩,⟨Z1527,Z5575,Z1527,Z1527⟩,⟨(R u49 Z2530 49),(R Z7001 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z277,Z3881,Z277,Z277⟩,⟨Z1108,(R Z5136 u78 78),Z1108,Z1108⟩,⟨(R u16 Z1633 16),Z5777,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2838 u120 120),(R Z7223 u118 118),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z385,Z4246,Z385,Z385⟩,⟨Z1200,Z5269,Z1200,Z1200⟩,⟨Z2006,(R (R Z6582 u52 52) u94 94),Z2006,Z2006⟩,⟨(R u109 Z3143 109),(R Z7464 u118 118),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z687 16),(R Z4754 u78 78),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1326,Z5423,Z1326,Z1326⟩,⟨(R u107 Z2239 107),(R Z6850 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3433,(R Z7617 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,(R Z7809 u52 52),(R u65 Z115 65)⟩,⟨Z1021,(R Z5065 u78 78),Z1021,Z1021⟩,⟨Z1572,Z5626,Z1572,Z1572⟩,⟨(R u113 Z2613 113),(R (R Z7027 u52 52) u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z315,Z4003,Z315,Z315⟩,⟨(R (R Z1146 u94 94) u118 118),(R Z5171 u78 78),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨(R u36 Z1745 36),Z6042,(R u36 Z1745 36),(R u36 Z1745 36)⟩,⟨Z2942,(R Z7262 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),Z4384,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1217 56),Z5316,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2049,(R Z6705 u64 64),Z2049,Z2049⟩,⟨Z3185,Z7489,Z3185,Z3185⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4778,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R Z1383 u28 28),Z5452,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2323 109),(R (R Z6877 u52 52) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3496,(R Z7652 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z179,Z3774,(R Z7837 u118 118),Z179⟩,⟨Z1042,(R Z5088 u78 78),Z1042,Z1042⟩,⟨Z1589,Z5670,Z1589,Z1589⟩,⟨(R u113 Z2719 113),(R Z7102 u52 52),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z342,(R Z4134 u78 78),Z342,Z342⟩,⟨Z1162,Z5207,Z1162,Z1162⟩,⟨(R u36 Z1841 36),Z6298,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R Z2995 u124 124),(R Z7292 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4508,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1250 u120 120),Z5346,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6759 u52 52),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3252,(R Z7558 u52 52),Z3252,Z3252⟩⟩,⟨⟨Z894,Z4803,Z894,Z894⟩,⟨(R u92 Z1450 92),Z5488,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R Z6916 u64 64),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,⟨Z3546,(R Z7674 u118 118),Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35103 ok35103)
